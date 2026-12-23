//! Intrinsics (ARCHITECTURE 7.11) and `asm`.

use enrang_hir::{AluOp as MemOp, IntrinsicKind, LangItem};
use enrang_lir::{AluOp, Arg, Asm, AtomicOp, Base, DivOp, FpCond, Inst, Mem, Phys, VReg, Val};
use enrang_mir::{AsmStmt, Operand, Place};
use enrang_mono::{ShapeId, ShapeKind};
use enrang_target::Width;

use super::values::Src;
use super::{Cx, Num, PTR, Res};

const BOOL: Num = Num::Int(Width::B, false);

/// The arguments of an intrinsic, by position.
struct Args<'a>(&'a [Operand]);

impl<'a> Args<'a> {
    fn get(&self, i: usize) -> Res<&'a Operand> {
        self.0
            .get(i)
            .ok_or_else(|| "an intrinsic with too few arguments".to_owned())
    }
}

impl Cx<'_, '_> {
    /// Stores an intrinsic's result, if the program keeps it.
    fn result(&mut self, dest: Option<Place>, src: Src) -> Res<()> {
        match dest {
            Some(dest) if self.shape(self.shape_at(dest)?).size > 0 => self.set(dest, src),
            _ => Ok(()),
        }
    }

    /// The scalar inside an atomic, which is a class of one field.
    fn cell(&self, op: &Operand) -> Res<Num> {
        let mut shape = self.pointee(op)?;
        while let ShapeKind::Record { .. } = self.shape(shape).kind
            && let [only] = &self.shape(shape).fields[..]
            && only.offset == 0
        {
            shape = only.shape;
        }
        self.num(shape)
            .ok_or_else(|| "an atomic of no scalar".to_owned())
    }

    /// The bytes that a pointer argument points at.
    fn behind(&mut self, op: &Operand) -> Res<Mem> {
        Ok(Mem::at(Base::V(self.reg(op)?.0), 0))
    }

    /// What is at a pointer, as a value of its type.
    fn read(&mut self, mem: Mem, id: ShapeId) -> Src {
        match self.num(id) {
            Some(num) => Src::Scalar(self.load(mem, num).into(), num),
            None if self.shape(id).size == 0 => Src::Unit,
            None => Src::Mem(mem),
        }
    }

    pub(super) fn intrinsic(
        &mut self,
        kind: &IntrinsicKind,
        args: &[Operand],
        dest: Option<Place>,
    ) -> Res<()> {
        let a = Args(args);
        let out = match kind {
            IntrinsicKind::AllocArray(elem) => {
                let dest = dest.ok_or("an array with nowhere to go")?;
                return self.alloc_array(self.shape_of(*elem)?, args, dest);
            }
            IntrinsicKind::MemRead | IntrinsicKind::VolatileRead | IntrinsicKind::ReadUnaligned => {
                let id = self.pointee(a.get(0)?)?;
                let mem = self.behind(a.get(0)?)?;
                self.read(mem, id)
            }
            IntrinsicKind::MemWrite
            | IntrinsicKind::VolatileWrite
            | IntrinsicKind::WriteUnaligned => {
                let id = self.pointee(a.get(0)?)?;
                let mem = self.behind(a.get(0)?)?;
                let src = self.src(a.get(1)?, id)?;
                self.put(mem, src, self.shape(id).size);
                Src::Unit
            }
            IntrinsicKind::PtrAdd => {
                let size = self.shape(self.pointee(a.get(0)?)?).size;
                let (p, _) = self.reg(a.get(0)?)?;
                let (n, num) = self.reg(a.get(1)?)?;
                let n = self.widen(n, num);
                let index = match size {
                    0 => return self.result(dest, Src::Scalar(p.into(), PTR)),
                    1 | 2 | 4 | 8 => (n, size as u8),
                    _ => (self.times(n, size), 1),
                };
                let mem = Mem {
                    index: Some(index),
                    ..Mem::at(Base::V(p), 0)
                };
                Src::Scalar(self.address(mem).into(), PTR)
            }
            IntrinsicKind::MemCopy | IntrinsicKind::MemCopyOverlap => {
                let size = self.shape(self.pointee(a.get(0)?)?).size;
                let ((dst, _), (src, _)) = (self.reg(a.get(0)?)?, self.reg(a.get(1)?)?);
                let (n, _) = self.scalar(a.get(2)?)?;
                let overlap = *kind == IntrinsicKind::MemCopyOverlap;
                match n {
                    _ if size == 0 => {}
                    Val::Imm(n) if !overlap => {
                        let at = |v| Mem::at(Base::V(v), 0);
                        self.copy(at(dst), at(src), n as u64 * size);
                    }
                    _ => {
                        let n = self.in_reg(n);
                        let bytes = self.times(n, size);
                        self.emit(Inst::CopyDyn {
                            dst,
                            src,
                            bytes,
                            overlap,
                        });
                    }
                }
                Src::Unit
            }
            IntrinsicKind::MemSet => {
                let (dst, _) = self.reg(a.get(0)?)?;
                let (byte, _) = self.scalar(a.get(1)?)?;
                let (bytes, _) = self.reg(a.get(2)?)?;
                self.emit(Inst::FillDyn { dst, byte, bytes });
                Src::Unit
            }
            IntrinsicKind::AtomicLoad => {
                let num = self.cell(a.get(0)?)?;
                let mem = self.behind(a.get(0)?)?;
                Src::Scalar(self.load(mem, num).into(), num)
            }
            IntrinsicKind::AtomicStore => {
                let num = self.cell(a.get(0)?)?;
                let mem = self.behind(a.get(0)?)?;
                let (v, _) = self.scalar(a.get(1)?)?;
                self.store(mem, v, num);
                Src::Unit
            }
            IntrinsicKind::AtomicExchange => self.atomic(AtomicOp::Xchg, a, None, true)?,
            IntrinsicKind::AtomicFetchAdd => self.atomic(AtomicOp::FetchAdd, a, None, true)?,
            IntrinsicKind::AtomicAlu(op) => {
                let op = match op {
                    MemOp::Add => AtomicOp::Add,
                    MemOp::Sub => AtomicOp::Sub,
                    MemOp::And => AtomicOp::And,
                    MemOp::Or => AtomicOp::Or,
                    MemOp::Xor => AtomicOp::Xor,
                };
                self.atomic(op, a, None, false)?
            }
            IntrinsicKind::AtomicIncDecTest(inc) => {
                let op = if *inc { AtomicOp::Inc } else { AtomicOp::Dec };
                self.atomic(op, a, Some(Val::Imm(0)), true)?
            }
            IntrinsicKind::AtomicBitTest(set) => {
                let w = self.cell(a.get(0)?)?.width();
                let (bit, num) = self.scalar(a.get(1)?)?;
                // A bit past the width would be one of the next word's.
                let last = Val::Imm(w.bits() as i32 - 1);
                let bit = self.alu(AluOp::And, bit, last, num.width());
                let bit = self.widen(bit, num);
                let op = match set {
                    true => AtomicOp::SetBit,
                    false => AtomicOp::ClearBit,
                };
                self.atomic(op, a, Some(bit.into()), true)?
            }
            IntrinsicKind::AtomicCompareExchange => {
                let num = self.cell(a.get(0)?)?;
                let mem = self.behind(a.get(0)?)?;
                let ((want, _), (new, _)) = (self.reg(a.get(1)?)?, self.scalar(a.get(2)?)?);
                let old = self.g();
                self.emit(Inst::Atomic {
                    op: AtomicOp::CmpXchg,
                    dst: Some(old),
                    mem,
                    val: new,
                    expected: Some(want),
                    w: num.width(),
                });
                Src::Scalar(old.into(), num)
            }
            IntrinsicKind::AtomicFence => {
                self.emit(Inst::Fence);
                Src::Unit
            }
            IntrinsicKind::MulWideU32 => {
                let ((x, xn), (y, yn)) = (self.reg(a.get(0)?)?, self.reg(a.get(1)?)?);
                let (x, y) = (self.widen(x, xn), self.widen(y, yn));
                let v = self.alu(AluOp::Mul, x.into(), y.into(), Width::Q);
                let high = self.high(v);
                return self.pair(dest, v, high);
            }
            IntrinsicKind::DivWideU32 => {
                let ((hi, hn), (lo, ln)) = (self.reg(a.get(0)?)?, self.reg(a.get(1)?)?);
                let (d, dn) = self.reg(a.get(2)?)?;
                let (hi, lo, d) = (self.widen(hi, hn), self.widen(lo, ln), self.widen(d, dn));
                let hi = self.shift(enrang_lir::ShiftOp::Shl, hi.into(), Val::Imm(32), Width::Q);
                let n = self.alu(AluOp::Or, hi.into(), lo.into(), Width::Q);
                let mut parts = [n; 2];
                for (part, op) in parts.iter_mut().zip([DivOp::Quot, DivOp::Rem]) {
                    *part = self.g();
                    self.emit(Inst::Div {
                        op,
                        dst: *part,
                        a: n.into(),
                        b: d.into(),
                        w: Width::Q,
                        signed: false,
                    });
                }
                return self.pair(dest, parts[0], parts[1]);
            }
            IntrinsicKind::ToBitsCanon => self.to_bits(a.get(0)?)?,
            IntrinsicKind::FromBits => {
                let (bits, num) = self.scalar(a.get(0)?)?;
                let to = match num.width() {
                    Width::D => Num::Fp(enrang_lir::FpWidth::S),
                    _ => Num::Fp(enrang_lir::FpWidth::D),
                };
                Src::Scalar(self.as_num(bits, to), to)
            }
            IntrinsicKind::IntWrap => {
                let (v, num) = self.scalar(a.get(0)?)?;
                let to = dest.ok_or("a wrap with nowhere to go")?;
                let to = self.num(self.shape_at(to)?).ok_or("a wrap to no integer")?;
                let v = match to.width() > num.width() {
                    true => self.wide(v, num),
                    false => v,
                };
                Src::Scalar(v, to)
            }
            IntrinsicKind::SliceFromRaw(_) | IntrinsicKind::StrFromRaw => {
                let ((p, _), (n, _)) = (self.scalar(a.get(0)?)?, self.scalar(a.get(1)?)?);
                Src::Words([p, n, Val::Imm(0)], 2)
            }
            IntrinsicKind::CpuHas(feature) => {
                let sym = self.syms.helper(self.m, LangItem::CpuHas)?;
                let has = self.g();
                let number = Val::Imm(*feature as i32);
                self.call_sym(sym, vec![Arg::Val(number)], Some(has));
                Src::Scalar(has.into(), BOOL)
            }
            IntrinsicKind::IntAdd
            | IntrinsicKind::IntSub
            | IntrinsicKind::IntMul
            | IntrinsicKind::IntShl
            | IntrinsicKind::IntShr
            | IntrinsicKind::IntLess
            | IntrinsicKind::FloatCast
            | IntrinsicKind::SizeOf(_)
            | IntrinsicKind::AlignOf(_)
            | IntrinsicKind::OffsetOf(..) => {
                return Err(format!("`{}` left for code generation", kind.name()));
            }
        };
        self.result(dest, out)
    }

    /// An atomic operation on the cell of the first argument, with the second or
    /// `val`; the ones that test give a `bool`, the others the old value.
    fn atomic(&mut self, op: AtomicOp, a: Args, val: Option<Val>, result: bool) -> Res<Src> {
        let num = self.cell(a.get(0)?)?;
        let mem = self.behind(a.get(0)?)?;
        let tests = val.is_some();
        let val = match val {
            Some(v) => v,
            None => self.scalar(a.get(1)?)?.0,
        };
        let dst = result.then(|| self.g());
        self.emit(Inst::Atomic {
            op,
            dst,
            mem,
            val,
            expected: None,
            w: num.width(),
        });
        Ok(match dst {
            Some(v) => Src::Scalar(v.into(), if tests { BOOL } else { num }),
            None => Src::Unit,
        })
    }

    fn high(&mut self, v: VReg) -> VReg {
        self.shift(enrang_lir::ShiftOp::Shr, v.into(), Val::Imm(32), Width::Q)
    }

    /// `{ a, b }` of two `u32`s, in the order of their fields.
    fn pair(&mut self, dest: Option<Place>, a: VReg, b: VReg) -> Res<()> {
        let Some(dest) = dest else { return Ok(()) };
        let mem = self.place(dest)?.mem()?;
        let word = Num::Int(Width::D, false);
        self.store(mem, a.into(), word);
        self.store(mem.plus(4), b.into(), word);
        Ok(())
    }

    /// The bits of a float, of every NaN the same.
    fn to_bits(&mut self, op: &Operand) -> Res<Src> {
        let (v, num) = self.reg(op)?;
        let Num::Fp(w) = num else {
            return Err("the bits of no float".to_owned());
        };
        let bits = self.g();
        self.emit(Inst::MovBits {
            dst: bits,
            src: v,
            w,
        });
        let [nan, after] = [self.block(), self.block()];
        self.emit(Inst::FpBranch {
            cc: FpCond::Eq,
            a: v,
            b: v,
            w,
            then_: after,
            else_: nan,
        });
        self.start(nan);
        let quiet = match num.width() {
            Width::D => 0x7fc0_0000,
            _ => 0x7ff8_0000_0000_0000,
        };
        let quiet = self.imm(quiet, num.width());
        self.emit(Inst::Mov {
            dst: bits,
            src: quiet,
        });
        self.emit(Inst::Jmp(after));
        self.start(after);
        Ok(Src::Scalar(bits.into(), Num::Int(num.width(), false)))
    }

    /// `[a, b, c]` at `T[]`: room for the elements, then those and the descriptor.
    /// Nothing is allocated for no element, nor for one with no size, whose capacity
    /// is `usize.MAX`.
    fn alloc_array(&mut self, elem: ShapeId, args: &[Operand], dest: Place) -> Res<()> {
        let (size, align) = (self.shape(elem).size, self.shape(elem).align);
        let n = args.len() as u64;
        let data = if n > 0 && size > 0 {
            let alloc = self.m.rt_alloc.ok_or("no `__rt_alloc`")?;
            let sym = self.syms.sym(crate::symbols::Named::Inst(alloc));
            let (bytes, align) = (self.imm(size * n, Width::Q), self.imm(align, Width::Q));
            let block = self.g();
            let given = vec![Arg::Val(bytes), Arg::Val(align)];
            self.call_sym(sym, given, Some(block));
            for (i, op) in args.iter().enumerate() {
                let src = self.src(op, elem)?;
                let at = i32::try_from(i as u64 * size).map_err(|e| e.to_string())?;
                self.put(Mem::at(Base::V(block), at), src, size);
            }
            block.into()
        } else if size > 0 {
            Val::Imm(0)
        } else {
            self.imm(align, Width::Q)
        };
        let cap = if size == 0 { u64::MAX } else { n };
        let (n, cap) = (self.imm(n, Width::Q), self.imm(cap, Width::Q));
        self.set(dest, Src::Words([data, n, cap], 3))
    }

    pub(super) fn asm(&mut self, asm: &AsmStmt) -> Res<()> {
        let phys = |name: &str| {
            let none = || format!("`{name}` is no register");
            Phys::parse(name).ok_or_else(none)
        };
        let mut lowered = Asm {
            text: asm.template.text.as_str().to_owned(),
            ins: Vec::new(),
            outs: Vec::new(),
            clobbers: Vec::new(),
        };
        for (name, op) in &asm.ins {
            let (v, _) = self.reg(op)?;
            lowered.ins.push((phys(name.text.as_str())?, v));
        }
        let mut results = Vec::new();
        for (name, place) in &asm.outs {
            let reg = phys(name.text.as_str())?;
            let Some(place) = place else {
                lowered.clobbers.push(reg);
                continue;
            };
            let num = self.num(self.shape_at(*place)?);
            let num = num.ok_or("an `asm` result that is no scalar")?;
            let v = self.f.vreg(num.class());
            lowered.outs.push((reg, v));
            results.push((*place, v, num));
        }
        for name in &asm.clobbers {
            // Flags and memory always are.
            if let Some(reg) = Phys::parse(name.text.as_str()) {
                lowered.clobbers.push(reg);
            }
        }
        self.emit(Inst::Asm(Box::new(lowered)));
        for (place, v, num) in results {
            self.set_num(place, v, num)?;
        }
        Ok(())
    }
}
