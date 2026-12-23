//! What panics (ARCHITECTURE 7.8): each check goes to a site whose arguments are the
//! operands, as they were.

use enrang_hir::{LangItem, VariantIdx};
use enrang_lir::{AluOp, Cond, DivOp, FpWidth, Inst, ShiftOp, SiteArg, SiteId, VReg, Val};
use enrang_mir::{BinOp, CheckedOp, ClassHolder, ClassOp, Operand, Place};
use enrang_mono::{ShapeId, ShapeKind, TagRepr};
use enrang_target::Width;

use super::values::shift_op;
use super::{Cx, Num, PTR, Res};
use crate::symbols::Named;

/// The signs that `panic_overflow` knows by number.
#[derive(Copy, Clone)]
enum Sign {
    Add,
    Sub,
    Mul,
    Div,
}

fn int(v: Val, num: Num) -> SiteArg {
    match num {
        Num::Int(w, signed) => SiteArg::Int(v, w, signed),
        Num::Fp(_) => SiteArg::Int(v, num.width(), false),
    }
}

fn number(n: i32) -> SiteArg {
    SiteArg::Int(Val::Imm(n), Width::D, false)
}

impl Cx<'_, '_> {
    /// A site that calls a panic of the library.
    fn panic(&mut self, item: LangItem, args: Vec<SiteArg>) -> Res<SiteId> {
        let target = self.syms.helper(self.m, item)?;
        Ok(self.site(target, args))
    }

    fn text(&mut self, text: String) -> SiteArg {
        SiteArg::Addr(self.syms.sym(Named::Text(text)))
    }

    fn guard(&mut self, cc: Cond, a: Val, b: Val, w: Width, site: SiteId) {
        self.emit(Inst::Guard { cc, a, b, w, site });
    }

    pub(super) fn check_bounds(&mut self, index: &Operand, len: &Operand) -> Res<()> {
        let ((i, of), (n, word)) = (self.scalar(index)?, self.scalar(len)?);
        let i = self.wide(i, of);
        if let (Operand::Copy(p), Val::V(v)) = (index, i)
            && p.is_local()
        {
            self.checked.push((p.local, v));
        }
        let signed = matches!(of, Num::Int(_, true));
        let args = vec![int(i, word), number(signed.into()), int(n, word)];
        let site = self.panic(LangItem::PanicBounds, args)?;
        // A negative index is past every length when both are read unsigned.
        self.guard(Cond::Ae, i, n, Width::Q, site);
        Ok(())
    }

    pub(super) fn check_tag(&mut self, place: Place, variant: VariantIdx) -> Res<()> {
        let spot = self.place(place)?;
        let (tag, w) = self.tag(&spot)?;
        let ShapeKind::Sum { tag: repr, cases } = &self.shape(spot.shape).kind else {
            return Err("a tag of no enum".to_owned());
        };
        let want = match repr {
            TagRepr::Direct { .. } => cases[variant.0 as usize].tag,
            TagRepr::Niche => u64::from(variant.0),
        };
        let want = self.imm(want, w);
        if cases[0].name == "null" {
            let site = self.panic(LangItem::PanicNull, Vec::new())?;
            self.guard(Cond::Ne, tag.into(), want, w, site);
        } else {
            // Only a broken program has another case than its type says.
            let trap = self.trap();
            self.continue_if(Cond::E, tag.into(), want, w, trap);
        }
        Ok(())
    }

    pub(super) fn check_class(&mut self, p: Place, op: &ClassOp, via: ClassHolder) -> Res<()> {
        let spot = self.place(p)?;
        let held = self.load(spot.mem()?, PTR);
        let table = self.class_table(spot.shape)?;
        let what = match op {
            ClassOp::Unbox => "`unbox`".to_owned(),
            ClassOp::Assign => "assignment".to_owned(),
            ClassOp::CopyOut => "copy".to_owned(),
            ClassOp::MoveThis(name) => format!("`{name}`"),
            ClassOp::Replace => "`mem.replace`".to_owned(),
            ClassOp::Swap => "`mem.swap`".to_owned(),
            ClassOp::Clone => "`clone`".to_owned(),
        };
        let (what, class) = (
            self.text(what),
            self.text(self.shape(spot.shape).name.clone()),
        );
        let boxed = number(i32::from(via == ClassHolder::Box));
        let args = vec![int(held.into(), PTR), what, class, boxed];
        let site = self.panic(LangItem::PanicClass, args)?;
        self.guard(Cond::Ne, held.into(), table.into(), Width::Q, site);
        Ok(())
    }

    fn overflow(&mut self, sign: Sign, a: Val, b: Val, num: Num) -> Res<SiteId> {
        let signed = matches!(num, Num::Int(_, true));
        let args = vec![
            int(a, num),
            int(b, num),
            number(sign as i32),
            number(i32::from(signed)),
        ];
        self.panic(LangItem::PanicOverflow, args)
    }

    pub(super) fn checked(
        &mut self,
        dest: Place,
        op: CheckedOp,
        a: &Operand,
        b: &Operand,
    ) -> Res<()> {
        let ((a, num), (b, count)) = (self.scalar(a)?, self.scalar(b)?);
        let Num::Int(w, signed) = num else {
            return Err("a checked operation on a float".to_owned());
        };
        let (alu, sign) = match op {
            CheckedOp::Add => (AluOp::Add, Sign::Add),
            CheckedOp::Sub => (AluOp::Sub, Sign::Sub),
            CheckedOp::Mul => (AluOp::Mul, Sign::Mul),
            CheckedOp::Div | CheckedOp::Rem => {
                let op = match op {
                    CheckedOp::Div => DivOp::Quot,
                    _ => DivOp::Rem,
                };
                let v = self.divide(op, a, b, num)?;
                return self.set_num(dest, v, num);
            }
            CheckedOp::Shl | CheckedOp::Shr | CheckedOp::Ushr => {
                let signed_count = matches!(count, Num::Int(_, true));
                let args = vec![
                    int(b, count),
                    number(i32::from(signed_count)),
                    number(w.bits() as i32),
                ];
                let site = self.panic(LangItem::PanicShift, args)?;
                let bits = Val::Imm(w.bits() as i32);
                self.guard(Cond::Ae, b, bits, count.width(), site);
                let op = match op {
                    CheckedOp::Shl => ShiftOp::Shl,
                    CheckedOp::Shr => shift_op(BinOp::Shr, signed),
                    _ => ShiftOp::Shr,
                };
                let v = self.shift(op, a, b, w);
                return self.set_num(dest, v, num);
            }
        };
        let (site, dst) = (self.overflow(sign, a, b, num)?, self.g());
        self.emit(Inst::Checked {
            op: alu,
            dst,
            a,
            b,
            w,
            signed,
            site,
        });
        self.set_num(dest, dst, num)
    }

    /// The processor stops at a zero divisor and at a quotient that does not fit, so
    /// both are looked for before.
    fn divide(&mut self, op: DivOp, a: Val, b: Val, num: Num) -> Res<VReg> {
        let Num::Int(w, signed) = num else {
            return Err("a division of a float".to_owned());
        };
        if !matches!(b, Val::Imm(n) if n != 0) {
            let site = self.panic(LangItem::PanicZero, Vec::new())?;
            self.guard(Cond::E, b, Val::Imm(0), w, site);
        }
        if signed && !matches!(b, Val::Imm(n) if n != -1) {
            let least = self.imm(1 << (w.bits() - 1), w);
            let (x, y) = (
                self.compare(Cond::E, a, least, w),
                self.compare(Cond::E, b, Val::Imm(-1), w),
            );
            let both = self.alu(AluOp::And, x.into(), y.into(), Width::B);
            let site = self.overflow(Sign::Div, a, b, num)?;
            self.guard(Cond::Ne, both.into(), Val::Imm(0), Width::B, site);
        }
        let dst = self.g();
        self.emit(Inst::Div {
            op,
            dst,
            a,
            b,
            w,
            signed,
        });
        Ok(dst)
    }

    pub(super) fn checked_neg(&mut self, dest: Place, a: &Operand) -> Res<()> {
        let (a, num) = self.scalar(a)?;
        let Num::Int(w, signed) = num else {
            return Err("a checked operation on a float".to_owned());
        };
        let site = self.panic(LangItem::PanicNeg, vec![int(a, num)])?;
        let dst = self.g();
        self.emit(Inst::Checked {
            op: AluOp::Sub,
            dst,
            a: Val::Imm(0),
            b: a,
            w,
            signed,
            site,
        });
        self.set_num(dest, dst, num)
    }

    // -------------------------------------------------------------------------
    // Casts that refuse some values.

    fn cast_site(&mut self, v: Val, from: Num, to: ShapeId) -> Res<SiteId> {
        let name = self.text(self.shape(to).name.clone());
        match from {
            Num::Int(_, signed) => {
                let args = vec![int(v, from), number(i32::from(signed)), name];
                self.panic(LangItem::PanicCast, args)
            }
            Num::Fp(w) => {
                let item = match w {
                    FpWidth::S => LangItem::PanicCastF32,
                    FpWidth::D => LangItem::PanicCastF64,
                };
                let v = self.in_reg(v);
                self.panic(item, vec![SiteArg::Fp(v), name])
            }
        }
    }

    pub(super) fn int_to_int(&mut self, v: Val, from: Num, to: Num, id: ShapeId) -> Res<Val> {
        let (Num::Int(fw, fs), Num::Int(tw, ts)) = (from, to) else {
            return Err("a cast between integers of no integer".to_owned());
        };
        let wide = self.wide(v, from);
        // Whether the target has every value of the source.
        if fw == tw && fs == ts || fw < tw && (ts || !fs) {
            return Ok(wide);
        }
        let site = self.cast_site(v, from, id)?;
        if tw == Width::Q || (fw <= tw && fs) || (fw == tw && ts) {
            // Only the sign differs: what reads as negative on one side has no value
            // on the other.
            let w = if tw == Width::Q { Width::Q } else { fw };
            let v = if w == fw { v } else { wide };
            self.guard(Cond::L, v, Val::Imm(0), w, site);
            return Ok(wide);
        }
        if from == PTR && ts {
            let most = self.imm((1 << (tw.bits() - 1)) - 1, Width::Q);
            self.guard(Cond::A, wide, most, Width::Q, site);
            return Ok(wide);
        }
        // The low bits, read back as the target does, are the value or not.
        let low = self.in_reg(wide);
        let back = self.g();
        self.emit(Inst::Ext {
            dst: back,
            src: low,
            from: tw,
            signed: ts,
        });
        self.guard(Cond::Ne, wide, back.into(), Width::Q, site);
        Ok(wide)
    }

    pub(super) fn float_to_int(&mut self, v: Val, from: Num, to: Num, id: ShapeId) -> Res<Val> {
        let (Num::Fp(from_w), Num::Int(to, signed)) = (from, to) else {
            return Err("a cast from a float to no integer".to_owned());
        };
        let site = self.cast_site(v, from, id)?;
        let (src, dst) = (self.in_reg(v), self.g());
        self.emit(Inst::FpToInt {
            dst,
            src,
            from: from_w,
            to,
            signed,
            site,
        });
        Ok(dst.into())
    }

    /// The number of a case is its tag, in a type that holds those of all cases.
    pub(super) fn enum_to_int(&mut self, op: &Operand, id: ShapeId, to: Num) -> Res<Val> {
        let shape = self.operand_shape(op)?;
        let ShapeKind::Sum {
            tag: TagRepr::Direct { .. },
            cases,
        } = &self.shape(shape).kind
        else {
            return Err("a discriminant of no enum".to_owned());
        };
        let Num::Int(bits, signed) = to else {
            return Err("a discriminant in no integer".to_owned());
        };
        let (least, most) = match signed {
            true => (-(1i128 << (bits.bits() - 1)), 1 << (bits.bits() - 1)),
            false => (0, 1i128 << bits.bits()),
        };
        let numbers = || cases.iter().filter_map(|c| c.discr);
        let spot = self.place(op.place().ok_or("a constant enum")?)?;
        let (tag, w) = self.tag(&spot)?;
        let from = Num::Int(w, numbers().any(|n| n < 0));
        match numbers().all(|n| (least..most).contains(&n)) {
            true => Ok(self.wide(tag.into(), from)),
            false => self.int_to_int(tag.into(), from, to, id),
        }
    }
}
