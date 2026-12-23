//! Integer instructions, atomics included.

use enrang_lir::{AluOp, AtomicOp, DivOp, Inst, Loc, ShiftOp, SiteId, UnaryOp, VReg, Val};
use enrang_target::{Reg, Width};
use enrang_x86::{Cond, Mnemonic, Operand, Prefix};

use super::{Emitter, Res, mirrored};

fn mnemonic(op: AluOp) -> Mnemonic {
    match op {
        AluOp::Add => Mnemonic::Add,
        AluOp::Sub => Mnemonic::Sub,
        AluOp::And => Mnemonic::And,
        AluOp::Or => Mnemonic::Or,
        AluOp::Xor => Mnemonic::Xor,
        AluOp::Mul => Mnemonic::Imul,
    }
}

impl Emitter<'_> {
    pub fn int(&mut self, inst: &Inst) -> Res<()> {
        match *inst {
            Inst::Ext {
                dst,
                src,
                from,
                signed,
            } => {
                let (r, src) = (self.target(dst, &[])?, self.op(src, from)?);
                self.extend(r, src, from, signed)?;
                self.store_result(dst, r)
            }
            Inst::Alu { op, dst, a, b, w } => {
                // The low bits of a wider operation are the narrow one's.
                self.alu(op, dst, a, b, w.max(Width::D))
            }
            Inst::Unary { op, dst, a, w } => {
                let r = self.target(dst, &[])?;
                self.load(r, a.into(), w)?;
                let op = match op {
                    UnaryOp::Neg => Mnemonic::Neg,
                    UnaryOp::Not => Mnemonic::Not,
                };
                self.put(op, &[Operand::Reg(r, w.max(Width::D))])?;
                self.store_result(dst, r)
            }
            Inst::Checked {
                op,
                dst,
                a,
                b,
                w,
                signed,
                site,
            } => {
                let r = match (op, w, signed) {
                    (AluOp::Mul, Width::B | Width::W, _) => {
                        self.narrow_mul(a, b, w, signed, site)?
                    }
                    (AluOp::Mul, _, false) => {
                        self.load(Reg::Ax, a, w)?;
                        let by = self.reg_or_mem(b, w)?;
                        self.put(Mnemonic::Mul, &[by])?;
                        self.asm.jcc(Cond::O, self.sites[site.index()]);
                        Reg::Ax
                    }
                    _ => {
                        let r = self.target(dst, &[a, b])?;
                        self.two_operand(op, r, a, b, w)?;
                        let cc = if signed { Cond::O } else { Cond::B };
                        self.asm.jcc(cc, self.sites[site.index()]);
                        r
                    }
                };
                self.store_result(dst, r)
            }
            Inst::Div {
                op,
                dst,
                a,
                b,
                w,
                signed,
            } => self.div(op, dst, a, b, w, signed),
            Inst::Shift {
                op,
                dst,
                a,
                count,
                w,
            } => {
                let by = match count {
                    // A count past the width panicked before it gets here.
                    Val::Imm(n) => Operand::Imm(i64::from(n) & (w.bits() as i64 - 1)),
                    Val::V(_) => {
                        self.load(Reg::Cx, count, Width::D)?;
                        Operand::Reg(Reg::Cx, Width::B)
                    }
                };
                let r = self.target(dst, &[])?;
                self.load(r, a, w)?;
                let (op, w) = match op {
                    ShiftOp::Shl => (Mnemonic::Shl, w.max(Width::D)),
                    ShiftOp::Shr => (Mnemonic::Shr, w),
                    ShiftOp::Sar => (Mnemonic::Sar, w),
                };
                self.put(op, &[Operand::Reg(r, w), by])?;
                self.store_result(dst, r)
            }
            Inst::Guard { cc, a, b, w, site } => {
                let cc = self.compare(cc, a, b, w)?;
                self.asm.jcc(cc, self.sites[site.index()]);
                Ok(())
            }
            Inst::Set { cc, dst, a, b, w } => {
                let cc = self.compare(cc, a, b, w)?;
                let to = self.op(dst, Width::B)?;
                self.put(Mnemonic::Set(cc), &[to])
            }
            Inst::Atomic {
                op,
                dst,
                ref mem,
                val,
                expected,
                w,
            } => {
                let at = self.mem(mem, w)?;
                self.atomic(op, dst, at, val, expected, w)
            }
            Inst::Fence => {
                let top = self.word(Reg::Sp, 0, Width::D);
                self.put_with(Prefix::Lock, Mnemonic::Or, &[top, Operand::Imm(0)])
            }
            _ => Err("no instruction for it".to_owned()),
        }
    }

    /// A value as the operand of an instruction that takes no constant.
    fn reg_or_mem(&mut self, v: Val, w: Width) -> Res<Operand> {
        match v {
            Val::V(v) => self.op(v, w),
            Val::Imm(_) => {
                self.load(Reg::Cx, v, w)?;
                Ok(Operand::Reg(Reg::Cx, w))
            }
        }
    }

    fn alu(&mut self, op: AluOp, dst: VReg, a: Val, b: Val, w: Width) -> Res<()> {
        // `a` may give up its register to the result, and `b` only where the two can
        // change places.
        let own = |e: &Self, v: Val| match v {
            Val::V(v) => Ok::<_, String>(e.loc(v)? == e.loc(dst)?),
            Val::Imm(_) => Ok(false),
        };
        let (a, b) = match op.commutes() && (matches!(a, Val::Imm(_)) || own(self, b)?) {
            true => (b, a),
            false => (a, b),
        };
        // `add [rbp - 8], 5`, for a value that is in the frame before and after.
        if let (true, Loc::Spill(_), true) = (own(self, a)?, self.loc(dst)?, op != AluOp::Mul) {
            let by = match b {
                Val::Imm(_) => self.val(b, w)?,
                Val::V(_) => Operand::Reg(self.in_reg(Reg::Ax, b, w)?, w),
            };
            let to = self.op(dst, w)?;
            return self.put(mnemonic(op), &[to, by]);
        }
        let kept = [b];
        let r = self.target(dst, if own(self, a)? { &[] } else { &kept })?;
        // A sum in a third register.
        if let (AluOp::Add, Val::V(x)) = (op, a)
            && let Loc::G(x) = self.loc(x)?
            && x != r
        {
            let other = match b {
                Val::Imm(i) => Some((None, i)),
                Val::V(y) => match self.loc(y)? {
                    Loc::G(y) => Some((Some((y, 1)), 0)),
                    _ => None,
                },
            };
            if let Some((index, disp)) = other {
                let mut at = enrang_x86::Mem::base(super::MODE, x, disp);
                at.index = index;
                self.put(Mnemonic::Lea, &[Operand::Reg(r, w), Operand::Mem(at)])?;
                return self.store_result(dst, r);
            }
        }
        self.two_operand(op, r, a, b, w)?;
        self.store_result(dst, r)
    }

    /// `r = a op b`, where `b` is not in `r`.
    fn two_operand(&mut self, op: AluOp, r: Reg, a: Val, b: Val, w: Width) -> Res<()> {
        let to = Operand::Reg(r, w);
        if let (AluOp::Mul, Val::Imm(n)) = (op, b) {
            let from = match a {
                Val::V(v) => self.op(v, w)?,
                Val::Imm(_) => {
                    self.load(r, a, w)?;
                    to
                }
            };
            return self.put(Mnemonic::Imul, &[to, from, Operand::Imm(i64::from(n))]);
        }
        self.load(r, a, w)?;
        let by = self.val(b, w)?;
        self.put(mnemonic(op), &[to, by])
    }

    /// 8- and 16-bit products, whole in 32 bits.
    fn narrow_mul(&mut self, a: Val, b: Val, w: Width, signed: bool, site: SiteId) -> Res<Reg> {
        for (r, v) in [(Reg::Ax, a), (Reg::Cx, b)] {
            let v = match v {
                Val::V(v) => self.op(v, w)?,
                Val::Imm(_) => {
                    self.load(r, v, w)?;
                    Operand::Reg(r, w)
                }
            };
            self.extend(r, v, w, signed)?;
        }
        let half = |r| Operand::Reg(r, Width::D);
        self.put(Mnemonic::Imul, &[half(Reg::Ax), half(Reg::Cx)])?;
        let site = self.sites[site.index()];
        if signed {
            let low = Operand::Reg(Reg::Ax, w);
            self.put(Mnemonic::Movsx, &[half(Reg::Cx), low])?;
            self.put(Mnemonic::Cmp, &[half(Reg::Cx), half(Reg::Ax)])?;
            self.asm.jcc(Cond::Ne, site);
        } else {
            let most = Operand::Imm((1 << w.bits()) - 1);
            self.put(Mnemonic::Cmp, &[half(Reg::Ax), most])?;
            self.asm.jcc(Cond::A, site);
        }
        Ok(Reg::Ax)
    }

    /// 8- and 16-bit divisions are done at 32 bits, so none has its remainder in `ah`.
    fn div(&mut self, op: DivOp, dst: VReg, a: Val, b: Val, w: Width, signed: bool) -> Res<()> {
        let narrow = w < Width::D;
        let by = self.reg_or_mem(b, w)?;
        let by = if narrow {
            self.extend(Reg::Cx, by, w, signed)?;
            Operand::Reg(Reg::Cx, Width::D)
        } else {
            by
        };
        match a {
            Val::V(v) if narrow => {
                let from = self.op(v, w)?;
                self.extend(Reg::Ax, from, w, signed)?;
            }
            Val::Imm(i) if narrow && !signed => {
                self.load_imm(Reg::Ax, i64::from(i) & ((1 << w.bits()) - 1))?;
            }
            _ => self.load(Reg::Ax, a, w)?,
        }
        if signed {
            let widen = if w == Width::Q {
                Mnemonic::Cqo
            } else {
                Mnemonic::Cdq
            };
            self.put(widen, &[])?;
            self.put(Mnemonic::Idiv, &[by])?;
        } else {
            self.load_imm(Reg::Dx, 0)?;
            self.put(Mnemonic::Div, &[by])?;
        }
        let out = match op {
            DivOp::Quot => Reg::Ax,
            DivOp::Rem => Reg::Dx,
        };
        self.store_result(dst, out)
    }

    /// Sets the flags; the condition to test them for, which is another one when the
    /// operands had to change places.
    pub fn compare(&mut self, cc: Cond, a: Val, b: Val, w: Width) -> Res<Cond> {
        if let (Val::Imm(_), Val::V(_)) = (a, b) {
            return self.compare(mirrored(cc), b, a, w);
        }
        let left = match a {
            Val::V(v) => self.op(v, w)?,
            Val::Imm(_) => {
                self.load(Reg::Ax, a, w)?;
                Operand::Reg(Reg::Ax, w)
            }
        };
        // Against zero, `test` leaves the same flags.
        if let (Operand::Reg(..), Val::Imm(0)) = (left, b) {
            self.put(Mnemonic::Test, &[left, left])?;
            return Ok(cc);
        }
        let mut right = self.val(b, w)?;
        if let (Operand::Mem(_), Operand::Mem(_)) = (left, right) {
            self.load(Reg::Ax, b, w)?;
            right = Operand::Reg(Reg::Ax, w);
        }
        self.put(Mnemonic::Cmp, &[left, right])?;
        Ok(cc)
    }

    fn atomic(
        &mut self,
        op: AtomicOp,
        dst: Option<VReg>,
        at: Operand,
        val: Val,
        expected: Option<VReg>,
        w: Width,
    ) -> Res<()> {
        let ax = Operand::Reg(Reg::Ax, w);
        let plain = match op {
            AtomicOp::Add => Some(Mnemonic::Add),
            AtomicOp::Sub => Some(Mnemonic::Sub),
            AtomicOp::And => Some(Mnemonic::And),
            AtomicOp::Or => Some(Mnemonic::Or),
            AtomicOp::Xor => Some(Mnemonic::Xor),
            _ => None,
        };
        if let Some(op) = plain {
            let by = match val {
                Val::Imm(_) => self.val(val, w)?,
                Val::V(_) => Operand::Reg(self.in_reg(Reg::Ax, val, w)?, w),
            };
            return self.put_with(Prefix::Lock, op, &[at, by]);
        }
        let flag = match op {
            AtomicOp::Inc | AtomicOp::Dec => {
                let inc = op == AtomicOp::Inc;
                let op = if inc { Mnemonic::Inc } else { Mnemonic::Dec };
                self.put_with(Prefix::Lock, op, &[at])?;
                Some(Cond::E)
            }
            AtomicOp::SetBit | AtomicOp::ClearBit => {
                self.load(Reg::Ax, val, Width::D)?;
                let set = op == AtomicOp::SetBit;
                let op = if set { Mnemonic::Bts } else { Mnemonic::Btr };
                self.put_with(Prefix::Lock, op, &[at, ax])?;
                Some(Cond::B)
            }
            AtomicOp::CmpXchg => {
                self.load(Reg::Cx, val, w)?;
                let want = expected.ok_or("a `cmpxchg` with nothing expected")?;
                self.load(Reg::Ax, want.into(), w)?;
                let new = Operand::Reg(Reg::Cx, w);
                self.put_with(Prefix::Lock, Mnemonic::Cmpxchg, &[at, new])?;
                None
            }
            AtomicOp::FetchAdd => {
                self.load(Reg::Ax, val, w)?;
                self.put_with(Prefix::Lock, Mnemonic::Xadd, &[at, ax])?;
                None
            }
            // An exchange with memory is locked by itself.
            _ => {
                self.load(Reg::Ax, val, w)?;
                self.put(Mnemonic::Xchg, &[at, ax])?;
                None
            }
        };
        match (dst, flag) {
            (None, _) => Ok(()),
            (Some(dst), Some(cc)) => {
                let to = self.op(dst, Width::B)?;
                self.put(Mnemonic::Set(cc), &[to])
            }
            (Some(dst), None) => self.store_result(dst, Reg::Ax),
        }
    }
}
