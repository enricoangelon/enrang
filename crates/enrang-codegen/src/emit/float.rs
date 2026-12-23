//! Scalar SSE2.

use enrang_lir::{BlockId, FpCond, FpOp, FpWidth, Inst, Loc, SiteId, VReg, Val};
use enrang_target::{Reg, Width, Xmm};
use enrang_x86::{Cond, Mnemonic, Operand};

use super::moves::{From, To};
use super::{Emitter, Res};

const ONE: Operand = Operand::Xmm(Xmm::Xmm15);
const TWO: Operand = Operand::Xmm(Xmm::Xmm14);

fn general(w: FpWidth) -> Width {
    match w {
        FpWidth::S => Width::D,
        FpWidth::D => Width::Q,
    }
}

fn pick(w: FpWidth, s: Mnemonic, d: Mnemonic) -> Mnemonic {
    match w {
        FpWidth::S => s,
        FpWidth::D => d,
    }
}

impl Emitter<'_> {
    /// The register to compute `dst` in: its own, unless `kept` is there.
    fn x_target(&self, dst: VReg, kept: Option<VReg>) -> Res<Xmm> {
        Ok(match self.loc(dst)? {
            Loc::X(x) if kept.is_none_or(|k| self.a.locs[k.index()] != Some(Loc::X(x))) => x,
            _ => Xmm::Xmm15,
        })
    }

    fn x_store(&mut self, dst: VReg, x: Xmm) -> Res<()> {
        let to = self.to(self.loc(dst)?);
        self.moves(vec![(to, From::X(x))])
    }

    fn x_load(&mut self, x: Xmm, v: VReg) -> Res<()> {
        let from = self.from(Val::V(v))?;
        self.moves(vec![(To::X(x), from)])
    }

    pub fn float(&mut self, inst: &Inst) -> Res<()> {
        match *inst {
            Inst::MovBits { dst, src, w } => {
                let bits = general(w);
                match (self.loc(dst)?, self.loc(src)?) {
                    // To or from the frame it is a move like any other.
                    (Loc::Spill(_), _) | (_, Loc::Spill(_)) => {
                        let (to, from) = (self.to(self.loc(dst)?), self.from(Val::V(src))?);
                        self.moves(vec![(to, from)])
                    }
                    _ => {
                        let op = pick(w, Mnemonic::Movd, Mnemonic::Movq);
                        let (to, from) = (self.op(dst, bits)?, self.op(src, bits)?);
                        self.put(op, &[to, from])
                    }
                }
            }
            Inst::Fp { op, dst, a, b, w } => {
                let x = self.x_target(dst, Some(b))?;
                self.x_load(x, a)?;
                let op = match op {
                    FpOp::Add => pick(w, Mnemonic::Addss, Mnemonic::Addsd),
                    FpOp::Sub => pick(w, Mnemonic::Subss, Mnemonic::Subsd),
                    FpOp::Mul => pick(w, Mnemonic::Mulss, Mnemonic::Mulsd),
                    FpOp::Div => pick(w, Mnemonic::Divss, Mnemonic::Divsd),
                };
                let by = self.op(b, general(w))?;
                self.put(op, &[Operand::Xmm(x), by])?;
                self.x_store(dst, x)
            }
            Inst::Sqrt { dst, a, w } => {
                let (x, from) = (self.x_target(dst, None)?, self.op(a, general(w))?);
                let op = pick(w, Mnemonic::Sqrtss, Mnemonic::Sqrtsd);
                self.put(op, &[Operand::Xmm(x), from])?;
                self.x_store(dst, x)
            }
            Inst::FpConv { dst, src, from } => {
                let (x, src) = (self.x_target(dst, None)?, self.op(src, general(from))?);
                let op = pick(from, Mnemonic::Cvtss2sd, Mnemonic::Cvtsd2ss);
                self.put(op, &[Operand::Xmm(x), src])?;
                self.x_store(dst, x)
            }
            Inst::IntToFp {
                dst,
                src,
                signed,
                w,
            } => {
                let x = self.x_target(dst, None)?;
                self.int_to_fp(x, src, signed, w)?;
                self.x_store(dst, x)
            }
            Inst::FpToInt {
                dst,
                src,
                from,
                to,
                signed,
                site,
            } => {
                self.fp_to_int(src, from, to, signed, site)?;
                self.store_result(dst, Reg::Ax)
            }
            Inst::FpSet { cc, dst, a, b, w } => {
                let (al, cl) = (
                    Operand::Reg(Reg::Ax, Width::B),
                    Operand::Reg(Reg::Cx, Width::B),
                );
                let test = self.fp_compare(cc, a, b, w)?;
                // `==` is false of two values in no order, where the flags say equal.
                let (first, both) = match cc {
                    FpCond::Eq => (Cond::Np, Some(Mnemonic::And)),
                    FpCond::Ne => (Cond::P, Some(Mnemonic::Or)),
                    _ => (test, None),
                };
                self.put(Mnemonic::Set(first), &[al])?;
                if let Some(both) = both {
                    self.put(Mnemonic::Set(test), &[cl])?;
                    self.put(both, &[al, cl])?;
                }
                self.store_result(dst, Reg::Ax)
            }
            Inst::FpBranch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => {
                let test = self.fp_compare(cc, a, b, w)?;
                let label = |b: BlockId| self.blocks[b.index()];
                match cc {
                    FpCond::Eq => self.asm.jcc(Cond::P, label(else_)),
                    FpCond::Ne => self.asm.jcc(Cond::P, label(then_)),
                    _ => {}
                }
                self.branch(test, then_, else_);
                Ok(())
            }
            _ => Err("no instruction for it".to_owned()),
        }
    }

    /// Sets the flags so that the condition returned holds as `cc` does, but for the
    /// parity flag of `==` and `!=`. The larger side goes first: only "above" and
    /// "above or equal" are false of a NaN.
    fn fp_compare(&mut self, cc: FpCond, a: VReg, b: VReg, w: FpWidth) -> Res<Cond> {
        let (a, b, test) = match cc {
            FpCond::Eq => (a, b, Cond::E),
            FpCond::Ne => (a, b, Cond::Ne),
            FpCond::Gt => (a, b, Cond::A),
            FpCond::Ge => (a, b, Cond::Ae),
            FpCond::Lt => (b, a, Cond::A),
            FpCond::Le => (b, a, Cond::Ae),
        };
        let left = match self.loc(a)? {
            Loc::X(x) => Operand::Xmm(x),
            _ => {
                self.x_load(Xmm::Xmm15, a)?;
                ONE
            }
        };
        let right = self.op(b, general(w))?;
        let op = pick(w, Mnemonic::Ucomiss, Mnemonic::Ucomisd);
        self.put(op, &[left, right])?;
        Ok(test)
    }

    fn int_to_fp(&mut self, x: Xmm, src: VReg, signed: bool, w: FpWidth) -> Res<()> {
        let (x, op) = (
            Operand::Xmm(x),
            pick(w, Mnemonic::Cvtsi2ss, Mnemonic::Cvtsi2sd),
        );
        if signed {
            let src = self.op(src, Width::Q)?;
            return self.put(op, &[x, src]);
        }
        let q = |r| Operand::Reg(r, Width::Q);
        let (ax, cx) = (q(Reg::Ax), q(Reg::Cx));
        self.load(Reg::Ax, src.into(), Width::Q)?;
        let [large, done] = [self.asm.label(), self.asm.label()];
        self.put(Mnemonic::Test, &[ax, ax])?;
        self.asm.jcc(Cond::S, large);
        self.put(op, &[x, ax])?;
        self.asm.jmp(done);
        // Half of it, the bit that goes kept in the last one, so that it still rounds
        // the same way.
        self.asm.bind(large);
        self.put(Mnemonic::Mov, &[cx, ax])?;
        self.put(Mnemonic::Shr, &[cx, Operand::Imm(1)])?;
        let half = Operand::Reg(Reg::Ax, Width::D);
        self.put(Mnemonic::And, &[half, Operand::Imm(1)])?;
        self.put(Mnemonic::Or, &[cx, ax])?;
        self.put(op, &[x, cx])?;
        let add = pick(w, Mnemonic::Addss, Mnemonic::Addsd);
        self.put(add, &[x, x])?;
        self.asm.bind(done);
        Ok(())
    }

    /// The constant in `xmm14`.
    fn constant(&mut self, v: f64) -> Res<()> {
        self.load_imm(Reg::Ax, v.to_bits() as i64)?;
        self.put(Mnemonic::Movq, &[TWO, Operand::Reg(Reg::Ax, Width::Q)])
    }

    /// Leaves the whole part in `rax`. Every `f32` is an `f64`, and so is each bound:
    /// the smallest number too large, and the largest too small or the smallest that
    /// fits.
    fn fp_to_int(
        &mut self,
        src: VReg,
        from: FpWidth,
        to: Width,
        signed: bool,
        site: SiteId,
    ) -> Res<()> {
        let site = self.sites[site.index()];
        match from {
            FpWidth::S => {
                let src = self.op(src, Width::D)?;
                self.put(Mnemonic::Cvtss2sd, &[ONE, src])?;
            }
            FpWidth::D => self.x_load(Xmm::Xmm15, src)?,
        }
        let bits = to.bits() as i32 - i32::from(signed);
        let above = 2f64.powi(bits);
        let (below, fits) = match (signed, to) {
            (true, Width::Q) => (-above, true),
            (true, _) => (-above - 1.0, false),
            (false, _) => (-1.0, false),
        };
        // A NaN fails the first of these.
        self.constant(below)?;
        self.put(Mnemonic::Ucomisd, &[ONE, TWO])?;
        self.asm.jcc(if fits { Cond::B } else { Cond::Be }, site);
        self.constant(above)?;
        self.put(Mnemonic::Ucomisd, &[TWO, ONE])?;
        self.asm.jcc(Cond::Be, site);
        let wide = Operand::Reg(Reg::Ax, Width::Q);
        if to != Width::Q || signed {
            return self.put(Mnemonic::Cvttsd2si, &[wide, ONE]);
        }
        // Past 2^63 the instruction gives nothing, so it converts the rest above it.
        self.constant(2f64.powi(63))?;
        let [large, done] = [self.asm.label(), self.asm.label()];
        self.put(Mnemonic::Ucomisd, &[ONE, TWO])?;
        self.asm.jcc(Cond::Ae, large);
        self.put(Mnemonic::Cvttsd2si, &[wide, ONE])?;
        self.asm.jmp(done);
        self.asm.bind(large);
        self.put(Mnemonic::Subsd, &[ONE, TWO])?;
        self.put(Mnemonic::Cvttsd2si, &[wide, ONE])?;
        self.put(Mnemonic::Btc, &[wide, Operand::Imm(63)])?;
        self.asm.bind(done);
        Ok(())
    }
}
