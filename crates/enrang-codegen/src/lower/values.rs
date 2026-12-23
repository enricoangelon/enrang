//! Operands, rvalues and assignments.

use enrang_base::Idx;
use enrang_hir::{CastKind, ConstValue, ConvKind};
use enrang_lir::{
    AluOp, Base, Class, Cond, FpCond, FpOp, FpWidth, Inst, Mem, ShiftOp, UnaryOp, VReg, Val,
};
use enrang_mir::{
    AggregateKind, BinOp, ClosureFn, ConstKind, Constant, Operand, Place, Rvalue, StatementKind,
    UnOp,
};
use enrang_mono::{Field, ShapeId, ShapeKind, TableRef, TagRepr};
use enrang_target::Width;

use super::places::{At, Spot};
use super::{Cx, Num, PTR, Res};
use crate::symbols::Named;

/// A value to be stored.
#[derive(Copy, Clone, Debug)]
pub(super) enum Src {
    Scalar(Val, Num),
    /// Its bytes are there.
    Mem(Mem),
    /// Two or three words.
    Words([Val; 3], u8),
    Unit,
}

impl Cx<'_, '_> {
    /// The constant whose low bits are `bits`.
    pub(super) fn imm(&mut self, bits: u64, w: Width) -> Val {
        let shift = 64 - w.bits();
        let v = ((bits << shift) as i64) >> shift;
        match i32::try_from(v) {
            Ok(v) => Val::Imm(v),
            Err(_) => {
                let dst = self.g();
                self.emit(Inst::MovImm64 { dst, imm: v as u64 });
                Val::V(dst)
            }
        }
    }

    pub(super) fn in_reg(&mut self, v: Val) -> VReg {
        match v {
            Val::V(v) => v,
            Val::Imm(_) => {
                let dst = self.g();
                self.emit(Inst::Mov { dst, src: v });
                dst
            }
        }
    }

    /// An integer at 64 bits.
    pub(super) fn widen(&mut self, src: VReg, num: Num) -> VReg {
        let Num::Int(from, signed) = num else {
            return src;
        };
        if from == Width::Q {
            return src;
        }
        let dst = self.g();
        self.emit(Inst::Ext {
            dst,
            src,
            from,
            signed,
        });
        dst
    }

    /// As `widen`, of a value that may be a constant.
    pub(super) fn wide(&mut self, v: Val, num: Num) -> Val {
        match (v, num) {
            (Val::V(v), _) => Val::V(self.widen(v, num)),
            (Val::Imm(i), Num::Int(w, false)) if w != Width::Q => {
                self.imm(i as u64 & (u64::MAX >> (64 - w.bits())), Width::Q)
            }
            (Val::Imm(_), _) => v,
        }
    }

    pub(super) fn operand_shape(&self, op: &Operand) -> Res<ShapeId> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.shape_at(*p),
            Operand::Const(c) => self.shape_of(c.ty),
        }
    }

    /// An operand to be used at `want`'s shape.
    pub(super) fn src(&mut self, op: &Operand, want: ShapeId) -> Res<Src> {
        let p = match op {
            Operand::Const(c) => return self.constant(c, want),
            Operand::Copy(p) | Operand::Move(p) => *p,
        };
        let spot = self.place(p)?;
        let (have, want) = (self.shape(spot.shape), self.shape(want));
        if have.size == 0 {
            return Ok(Src::Unit);
        }
        if have.size != want.size {
            return Err(format!("`{}` where `{}` goes", have.name, want.name));
        }
        Ok(match (spot.at, self.num(spot.shape)) {
            (At::Reg(v, num), _) => Src::Scalar(v.into(), num),
            (At::Mem(mem), Some(num)) => Src::Scalar(self.load(mem, num).into(), num),
            (At::Mem(mem), None) => Src::Mem(mem),
            (At::Nowhere, _) => Src::Unit,
        })
    }

    pub(super) fn own(&mut self, op: &Operand) -> Res<(Src, ShapeId)> {
        let shape = self.operand_shape(op)?;
        Ok((self.src(op, shape)?, shape))
    }

    pub(super) fn scalar(&mut self, op: &Operand) -> Res<(Val, Num)> {
        match self.own(op)?.0 {
            Src::Scalar(v, num) => Ok((v, num)),
            _ => Err("arithmetic on a value that is no scalar".to_owned()),
        }
    }

    /// A pointer, a float or an integer, in a register.
    pub(super) fn reg(&mut self, op: &Operand) -> Res<(VReg, Num)> {
        let (v, num) = self.scalar(op)?;
        Ok((self.in_reg(v), num))
    }

    fn constant(&mut self, c: &Constant, want: ShapeId) -> Res<Src> {
        let value = match &c.kind {
            ConstKind::Value(v) => v,
            ConstKind::Inst(i) => {
                return Ok(Src::Scalar(self.address_of(Named::Inst(*i)).into(), PTR));
            }
            ConstKind::Static(s) => {
                return Ok(Src::Scalar(self.address_of(Named::Static(*s)).into(), PTR));
            }
            ConstKind::LiteralAddr(_) => return Err("a literal mono left in place".to_owned()),
        };
        let bits = match *value {
            ConstValue::Int(bits, _) => bits as u64,
            ConstValue::Float(bits, _) => bits,
            ConstValue::Bool(b) => u64::from(b),
            ConstValue::Void => return Ok(Src::Unit),
            ConstValue::Str(id) => {
                let bytes = *self.m.strings.get(&id).ok_or("a text with no static")?;
                let len = self.m.statics[bytes].bytes.len() as u64;
                let words = match self.shape(want).kind {
                    ShapeKind::Str => 3,
                    ShapeKind::StrPart { .. } | ShapeKind::StrEither => 2,
                    _ => return Err("a text where a whole `&string` goes".to_owned()),
                };
                let ptr = self.address_of(Named::Static(bytes));
                let len = self.imm(len, Width::Q);
                return Ok(Src::Words([ptr.into(), len, Val::Imm(0)], words));
            }
            ConstValue::FnAddr(_) | ConstValue::StaticAddr(_) | ConstValue::Overridden(_) => {
                return Err("a constant mono did not resolve".to_owned());
            }
        };
        let num = self.num(want).ok_or("a number that is no scalar")?;
        let v = self.imm(bits, num.width());
        Ok(Src::Scalar(self.as_num(v, num), num))
    }

    /// The bits of an integer register in one of the type's class.
    pub(super) fn as_num(&mut self, v: Val, num: Num) -> Val {
        let Num::Fp(w) = num else { return v };
        let (src, dst) = (self.in_reg(v), self.f.vreg(Class::X));
        self.emit(Inst::MovBits { dst, src, w });
        dst.into()
    }

    /// The pointee of an operand that is a pointer.
    pub(super) fn pointee(&self, op: &Operand) -> Res<ShapeId> {
        let shape = self.operand_shape(op)?;
        match self.shape(shape).kind {
            ShapeKind::Ptr { to, .. } => Ok(to),
            _ => Err(format!("`{}` points at nothing", self.shape(shape).name)),
        }
    }

    // -------------------------------------------------------------------------
    // Stores.

    /// Stores a value of `size` bytes.
    pub(super) fn put(&mut self, dst: Mem, src: Src, size: u64) {
        match src {
            Src::Scalar(v, num) => self.store(dst, v, num),
            Src::Mem(src) => self.copy(dst, src, size),
            Src::Words(words, n) => {
                for (i, &v) in words[..usize::from(n)].iter().enumerate() {
                    self.store(dst.plus(8 * i as i32), v, PTR);
                }
            }
            Src::Unit => {}
        }
    }

    pub(super) fn put_at(&mut self, spot: &Spot, src: Src) -> Res<()> {
        match (spot.at, src) {
            (At::Reg(dst, _), Src::Scalar(src, _)) => self.emit(Inst::Mov { dst, src }),
            (At::Mem(mem), _) => self.put(mem, src, self.shape(spot.shape).size),
            (_, Src::Unit) | (At::Nowhere, _) => {}
            _ => return Err("an aggregate in a register".to_owned()),
        }
        Ok(())
    }

    pub(super) fn set(&mut self, dest: Place, src: Src) -> Res<()> {
        let spot = self.place(dest)?;
        self.put_at(&spot, src)
    }

    pub(super) fn set_num(&mut self, dest: Place, v: impl Into<Val>, num: Num) -> Res<()> {
        self.set(dest, Src::Scalar(v.into(), num))
    }

    fn set_pair(&mut self, dest: Place, a: impl Into<Val>, b: impl Into<Val>) -> Res<()> {
        self.set(dest, Src::Words([a.into(), b.into(), Val::Imm(0)], 2))
    }

    fn assign_operand(&mut self, dest: Place, op: &Operand) -> Res<()> {
        let want = self.shape_at(dest)?;
        if self.shape(want).size == 0 {
            return Ok(());
        }
        let src = self.src(op, want)?;
        self.set(dest, src)
    }

    // -------------------------------------------------------------------------
    // Statements.

    pub(super) fn statement(&mut self, kind: &StatementKind) -> Res<()> {
        match kind {
            StatementKind::Nop | StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => {
                Ok(())
            }
            StatementKind::Assign { dest, value } => {
                self.assign(*dest, value)?;
                self.checked.retain(|(l, _)| *l != dest.local);
                Ok(())
            }
            StatementKind::FieldInit { field, value } => self.assign_operand(*field, value),
            StatementKind::CheckBounds { index, len } => self.check_bounds(index, len),
            StatementKind::CheckTag { place, variant } => self.check_tag(*place, *variant),
            StatementKind::CheckClass { place, op, via } => self.check_class(*place, op, *via),
            StatementKind::SetTable { place, class } => {
                let mem = self.place(*place)?.mem()?;
                let class = self.shape_of(*class)?;
                let table = self.class_table(class)?;
                self.store(mem, table.into(), PTR);
                Ok(())
            }
            StatementKind::DropGlue(p) => {
                let spot = self.place(*p)?;
                let shape = self.shape(spot.shape);
                // The text of a `console.log`, say, gives nothing back.
                if self.constants[p.local.index()] && shape.kind == ShapeKind::Str {
                    return Ok(());
                }
                let drop = shape.drop;
                let drop = drop.ok_or_else(|| format!("`{}` has no drop glue", shape.name))?;
                let at = self.address(spot.mem()?);
                self.call_inst(drop, &[at.into()]);
                Ok(())
            }
            StatementKind::Intrinsic { kind, args, dest } => self.intrinsic(kind, args, *dest),
            StatementKind::Asm(asm) => self.asm(asm),
            StatementKind::HostCall { .. } => Err("a host call outside the VM".to_owned()),
            StatementKind::Drop(..) => Err("a `drop` before elaboration".to_owned()),
        }
    }

    /// The address of the method table of the class `shape` is.
    pub(super) fn class_table(&mut self, shape: ShapeId) -> Res<VReg> {
        match &self.shape(shape).kind {
            ShapeKind::Record { class: Some(c) } => Ok(self.address_of(Named::Static(c.table))),
            _ => Err(format!("`{}` has no method table", self.shape(shape).name)),
        }
    }

    fn assign(&mut self, dest: Place, value: &Rvalue) -> Res<()> {
        match value {
            Rvalue::Use(op) | Rvalue::Convert(ConvKind::Upcast, op) => {
                self.assign_operand(dest, op)
            }
            Rvalue::ClosureReborrow(p) => self.assign_operand(dest, &Operand::Copy(*p)),
            Rvalue::Convert(ConvKind::StringForm, op) => self.string_form(dest, op),
            Rvalue::Convert(kind, op) => self.convert(*kind, op, dest),
            Rvalue::Aggregate(kind, ops) => self.aggregate(dest, kind, ops),
            Rvalue::Len(p) => {
                let shape = self.shape_at(*p)?;
                let len = match self.shape(shape).kind {
                    ShapeKind::Fixed { n, .. } => self.imm(n, Width::Q),
                    _ => self.word_of(*p, 1)?.into(),
                };
                self.set_num(dest, len, PTR)
            }
            Rvalue::Ref { place, .. } | Rvalue::AddrOf(place) => {
                let spot = self.place(*place)?;
                let second = spot.second.map(|m| self.load(m, PTR));
                let at = self.address(spot.mem()?);
                match second {
                    Some(second) => self.set_pair(dest, at, second),
                    None => self.set_num(dest, at, PTR),
                }
            }
            Rvalue::Binary(op, a, b) => self.binary(dest, *op, a, b),
            Rvalue::Checked(op, a, b) => self.checked(dest, *op, a, b),
            Rvalue::Unary(op, a) => {
                let (v, num) = self.scalar(a)?;
                let v = self.unary(*op, v, num)?;
                self.set_num(dest, v, num)
            }
            Rvalue::CheckedNeg(a) => self.checked_neg(dest, a),
            Rvalue::Cast(kind, op, ty) => {
                let to = self.shape_of(*ty)?;
                self.cast(dest, *kind, op, to)
            }
            Rvalue::Discriminant(p) => {
                let spot = self.place(*p)?;
                let (tag, w) = self.tag(&spot)?;
                let to = self.shape_at(dest)?;
                let num = self.num(to).ok_or("a tag in no integer")?;
                let v = match num.width() > w {
                    true => self.widen(tag, Num::Int(w, false)),
                    false => tag,
                };
                self.set_num(dest, v, num)
            }
            Rvalue::ClosureValue {
                func: ClosureFn::Inst(i),
                env,
            } => {
                let env = self.place(*env)?;
                let env = self.address(env.mem()?);
                let code = self.address_of(Named::Inst(*i));
                self.set_pair(dest, code, env)
            }
            Rvalue::ClosureValue { .. } | Rvalue::ArrowFn(_) => {
                Err("a function mono did not resolve".to_owned())
            }
        }
    }

    /// The tag of the enum at `spot`, zero for the `null` of a two-word reference.
    pub(super) fn tag(&mut self, spot: &Spot) -> Res<(VReg, Width)> {
        let ShapeKind::Sum { tag, .. } = &self.shape(spot.shape).kind else {
            return Err("a tag of no enum".to_owned());
        };
        let mem = spot.mem()?;
        Ok(match tag {
            TagRepr::Direct { width } => {
                let w = tag_width(*width);
                (self.load(mem, Num::Int(w, false)), w)
            }
            TagRepr::Niche => {
                let object = self.load(mem, PTR);
                let some = self.compare(Cond::Ne, object.into(), Val::Imm(0), Width::Q);
                (some, Width::B)
            }
        })
    }

    /// Whether a comparison holds, as a `bool`.
    pub(super) fn compare(&mut self, cc: Cond, a: Val, b: Val, w: Width) -> VReg {
        let dst = self.g();
        self.emit(Inst::Set { cc, dst, a, b, w });
        dst
    }

    pub(super) fn alu(&mut self, op: AluOp, a: Val, b: Val, w: Width) -> VReg {
        let dst = self.g();
        self.emit(Inst::Alu { op, dst, a, b, w });
        dst
    }

    fn binary(&mut self, dest: Place, op: BinOp, a: &Operand, b: &Operand) -> Res<()> {
        let ((a, num), (b, count)) = (self.scalar(a)?, self.scalar(b)?);
        let (w, signed) = match num {
            Num::Int(w, signed) => (w, signed),
            Num::Fp(w) => return self.float_binary(dest, op, (a, b), w),
        };
        if op.is_comparison() {
            let v = self.compare(condition(op, signed), a, b, w);
            return self.set_num(dest, v, Num::Int(Width::B, false));
        }
        let alu = match op {
            BinOp::Add => AluOp::Add,
            BinOp::Sub => AluOp::Sub,
            BinOp::Mul => AluOp::Mul,
            BinOp::BitAnd => AluOp::And,
            BinOp::BitOr => AluOp::Or,
            BinOp::BitXor => AluOp::Xor,
            BinOp::Shl | BinOp::Shr | BinOp::Ushr => {
                // The count goes around at the width, whatever its own type.
                let mask = Val::Imm(w.bits() as i32 - 1);
                let count = self.alu(AluOp::And, b, mask, count.width());
                let v = self.shift(shift_op(op, signed), a, count.into(), w);
                return self.set_num(dest, v, num);
            }
            _ => return Err("an operation that integers do not have".to_owned()),
        };
        let v = self.alu(alu, a, b, w);
        self.set_num(dest, v, num)
    }

    pub(super) fn shift(&mut self, op: ShiftOp, a: Val, count: Val, w: Width) -> VReg {
        let dst = self.g();
        self.emit(Inst::Shift {
            op,
            dst,
            a,
            count,
            w,
        });
        dst
    }

    fn float_binary(&mut self, dest: Place, op: BinOp, ab: (Val, Val), w: FpWidth) -> Res<()> {
        let (a, b) = (self.in_reg(ab.0), self.in_reg(ab.1));
        if op.is_comparison() {
            let cc = match op {
                BinOp::Eq => FpCond::Eq,
                BinOp::Ne => FpCond::Ne,
                BinOp::Lt => FpCond::Lt,
                BinOp::Le => FpCond::Le,
                BinOp::Gt => FpCond::Gt,
                _ => FpCond::Ge,
            };
            let dst = self.g();
            self.emit(Inst::FpSet { cc, dst, a, b, w });
            return self.set_num(dest, dst, Num::Int(Width::B, false));
        }
        let op = match op {
            BinOp::Add => FpOp::Add,
            BinOp::Sub => FpOp::Sub,
            BinOp::Mul => FpOp::Mul,
            BinOp::Div => FpOp::Div,
            BinOp::Rem => {
                let v = self.float_rem(a, b, w)?;
                return self.set_num(dest, v, Num::Fp(w));
            }
            _ => return Err("an operation that floats do not have".to_owned()),
        };
        let dst = self.f.vreg(Class::X);
        self.emit(Inst::Fp { op, dst, a, b, w });
        self.set_num(dest, dst, Num::Fp(w))
    }

    fn unary(&mut self, op: UnOp, a: Val, num: Num) -> Res<Val> {
        Ok(match (op, num) {
            (UnOp::Not, Num::Int(Width::B, false)) => {
                self.compare(Cond::E, a, Val::Imm(0), Width::B).into()
            }
            (UnOp::BitNot, Num::Int(w, _)) => {
                let (a, dst) = (self.in_reg(a), self.g());
                let op = UnaryOp::Not;
                self.emit(Inst::Unary { op, dst, a, w });
                dst.into()
            }
            // Only the sign changes, of a NaN and of a zero too.
            (UnOp::Neg, Num::Fp(w)) => {
                let (src, bits) = (self.in_reg(a), self.g());
                self.emit(Inst::MovBits { dst: bits, src, w });
                let sign = self.imm(1 << (num.width().bits() - 1), num.width());
                let bits = self.alu(AluOp::Xor, bits.into(), sign, num.width());
                self.as_num(bits.into(), num)
            }
            _ => return Err("an operation its type does not have".to_owned()),
        })
    }

    fn cast(&mut self, dest: Place, kind: CastKind, op: &Operand, to: ShapeId) -> Res<()> {
        let num = self.num(to).ok_or("a cast to a type that is no scalar")?;
        match kind {
            CastKind::EnumToInt => {
                let v = self.enum_to_int(op, to, num)?;
                return self.set_num(dest, v, num);
            }
            CastKind::RefToRaw => {
                if let Some(p) = op.place() {
                    // A two-word reference gives its address word.
                    let v = self.word_of(p, 0)?;
                    return self.set_num(dest, v, PTR);
                }
            }
            _ => {}
        }
        let (v, from) = self.scalar(op)?;
        let v = match kind {
            CastKind::IntToInt => self.int_to_int(v, from, num, to)?,
            CastKind::IntToFloat => {
                let Num::Fp(w) = num else {
                    return Err("a float cast to no float".to_owned());
                };
                let v = self.wide(v, from);
                let (src, dst) = (self.in_reg(v), self.f.vreg(Class::X));
                // What is narrower than 64 bits is not negative there.
                let signed = from != Num::Int(Width::Q, false);
                self.emit(Inst::IntToFp {
                    dst,
                    src,
                    signed,
                    w,
                });
                dst.into()
            }
            CastKind::FloatToInt => self.float_to_int(v, from, num, to)?,
            CastKind::FloatToFloat => match (from, num) {
                (Num::Fp(a), Num::Fp(b)) if a != b => {
                    let (src, dst) = (self.in_reg(v), self.f.vreg(Class::X));
                    self.emit(Inst::FpConv { dst, src, from: a });
                    dst.into()
                }
                _ => v,
            },
            CastKind::BoolToInt => self.wide(v, from),
            CastKind::RawToRaw
            | CastKind::RefToRaw
            | CastKind::RawToUsize
            | CastKind::UsizeToRaw => v,
            CastKind::EnumToInt => unreachable!("handled above"),
        };
        self.set_num(dest, v, num)
    }

    fn convert(&mut self, kind: ConvKind, op: &Operand, dest: Place) -> Res<()> {
        let from = self.pointee(op)?;
        let (object, _) = self.reg(op)?;
        match (kind, &self.shape(from).kind) {
            (ConvKind::FixedToSlice, ShapeKind::Fixed { n, .. }) => {
                let n = self.imm(*n, Width::Q);
                self.set_pair(dest, object, n)
            }
            (ConvKind::ArrayToSlice, ShapeKind::Array { .. }) => {
                let whole = Mem::at(Base::V(object), 0);
                let (data, len) = (self.load(whole, PTR), self.load(whole.plus(8), PTR));
                self.set_pair(dest, data, len)
            }
            (ConvKind::BoxToInterface | ConvKind::RefToInterface, _) => {
                let to = self.shape_at(dest)?;
                let ShapeKind::Ptr { to: iface, .. } = self.shape(to).kind else {
                    return Err("an interface value that is no reference".to_owned());
                };
                let table = match self.shape(from).ifaces.get(&iface) {
                    Some(TableRef::Static(t)) => self.address_of(Named::Static(*t)),
                    Some(TableRef::Indexed(n)) => {
                        let own = self.load(Mem::at(Base::V(object), 0), PTR);
                        self.load(Mem::at(Base::V(own), *n as i32 * 8), PTR)
                    }
                    None => return Err(format!("`{}` has no table", self.shape(from).name)),
                };
                self.set_pair(dest, object, table)
            }
            _ => Err(format!("a {kind:?} of `{}`", self.shape(from).name)),
        }
    }

    // -------------------------------------------------------------------------
    // Aggregates.

    fn aggregate(&mut self, dest: Place, kind: &AggregateKind, ops: &[Operand]) -> Res<()> {
        let id = self.shape_at(dest)?;
        let shape = self.shape(id);
        if shape.size == 0 {
            return Ok(());
        }
        let fields = |fields: &[Field]| -> Res<Vec<(u64, ShapeId)>> {
            if fields.len() != ops.len() {
                return Err(format!("{} parts for `{}`", ops.len(), shape.name));
            }
            Ok(fields.iter().map(|f| (f.offset, f.shape)).collect())
        };
        let mut head = None;
        let parts = match (kind, &shape.kind) {
            (AggregateKind::Fixed(_), ShapeKind::Fixed { elem, .. }) => {
                let size = self.shape(*elem).size;
                (0..ops.len() as u64).map(|i| (i * size, *elem)).collect()
            }
            (AggregateKind::Repeat(n), ShapeKind::Fixed { elem, .. }) => {
                return self.repeat(dest, ops, *elem, *n);
            }
            (_, ShapeKind::Record { class }) => {
                if class.is_some() {
                    head = Some((self.class_table(id)?.into(), PTR));
                }
                fields(&shape.fields)?
            }
            (_, ShapeKind::Sum { tag, cases }) => {
                let case = match kind {
                    AggregateKind::Null => 0,
                    AggregateKind::Present => 1,
                    AggregateKind::Adt {
                        variant: Some(v), ..
                    } => v.0 as usize,
                    _ => return Err(format!("no case of `{}`", shape.name)),
                };
                match tag {
                    TagRepr::Direct { width } => {
                        let w = tag_width(*width);
                        head = Some((self.imm(cases[case].tag, w), Num::Int(w, false)));
                    }
                    TagRepr::Niche if case == 0 => {
                        return self.set_pair(dest, Val::Imm(0), Val::Imm(0));
                    }
                    TagRepr::Niche => {}
                }
                fields(&cases[case].fields)?
            }
            _ => return Err(format!("no aggregate makes `{}`", shape.name)),
        };
        let mut srcs = Vec::new();
        for (op, &(offset, want)) in ops.iter().zip(&parts) {
            srcs.push((offset, self.src(op, want)?, self.shape(want).size));
        }
        let spot = self.place(dest)?;
        let mem = spot.mem()?;
        let copies = srcs.iter().any(|(_, src, _)| matches!(src, Src::Mem(_)));
        let direct = !copies || self.is_apart(dest, ops)?;
        let to = match direct {
            true => mem,
            false => self.temp(shape.size, shape.align),
        };
        if let Some((v, num)) = head {
            self.store(to, v, num);
        }
        for (offset, src, size) in srcs {
            self.put(to.plus(offset as i32), src, size);
        }
        if !direct {
            self.copy(mem, to, shape.size);
        }
        Ok(())
    }

    fn repeat(&mut self, dest: Place, ops: &[Operand], elem: ShapeId, n: u64) -> Res<()> {
        let mut src = self.src(ops.first().ok_or("an empty repeat")?, elem)?;
        let (size, align) = (self.shape(elem).size, self.shape(elem).align);
        if size == 0 || n == 0 {
            return Ok(());
        }
        let spot = self.place(dest)?;
        let to = spot.mem()?;
        if let Src::Mem(from) = src
            && !self.is_apart(dest, ops)?
        {
            let own = self.temp(size, align);
            self.copy(own, from, size);
            src = Src::Mem(own);
        }
        let total = size.checked_mul(n).and_then(|t| u32::try_from(t).ok());
        if let (Src::Scalar(Val::Imm(byte), num), Some(bytes)) = (src, total)
            && (size == 1 || byte == 0 || byte == -1)
            && matches!(num, Num::Int(..))
        {
            let byte = byte as u8;
            self.emit(Inst::Fill {
                dst: to,
                byte,
                bytes,
            });
            return Ok(());
        }
        if n <= 4 {
            for i in 0..n {
                self.put(to.plus((i * size) as i32), src, size);
            }
            return Ok(());
        }
        let first = self.address(to);
        let at = self.g();
        self.emit(Inst::Mov {
            dst: at,
            src: first.into(),
        });
        let bytes = self.imm(size * n, Width::Q);
        let end = self.alu(AluOp::Add, first.into(), bytes, Width::Q);
        let [turn, after] = [self.block(), self.block()];
        self.emit(Inst::Jmp(turn));
        self.start(turn);
        self.put(Mem::at(Base::V(at), 0), src, size);
        let step = self.imm(size, Width::Q);
        let next = self.alu(AluOp::Add, at.into(), step, Width::Q);
        self.emit(Inst::Mov {
            dst: at,
            src: next.into(),
        });
        self.emit(Inst::Branch {
            cc: Cond::Ne,
            a: at.into(),
            b: end.into(),
            w: Width::Q,
            then_: turn,
            else_: after,
        });
        self.start(after);
        Ok(())
    }

    // -------------------------------------------------------------------------
    // The forms of a `&string`.

    /// A value with each `&string` in its other form.
    fn string_form(&mut self, dest: Place, op: &Operand) -> Res<()> {
        let (src, from) = self.own(op)?;
        let spot = self.place(dest)?;
        if let At::Reg(..) = spot.at {
            // Whatever its form was, the first word is the whole string's address.
            let whole = match src {
                Src::Mem(mem) => Src::Scalar(self.load(mem, PTR).into(), PTR),
                _ => src,
            };
            return self.put_at(&spot, whole);
        }
        let from_mem = match src {
            Src::Mem(mem) => mem,
            _ => {
                let own = self.temp(16, 8);
                self.put(own, src, 8);
                own
            }
        };
        let (mem, shape) = (spot.mem()?, self.shape(spot.shape));
        if self.is_apart(dest, std::slice::from_ref(op))? {
            return self.form_parts(from, spot.shape, from_mem, mem);
        }
        let to = self.temp(shape.size, shape.align);
        self.form_parts(from, spot.shape, from_mem, to)?;
        self.copy(mem, to, shape.size);
        Ok(())
    }

    fn form_parts(&mut self, a: ShapeId, b: ShapeId, from: Mem, to: Mem) -> Res<()> {
        let (sa, sb) = (self.shape(a), self.shape(b));
        if a == b {
            self.copy(to, from, sa.size);
            return Ok(());
        }
        // The length of what is whole, in a `&string` that may be a part.
        let whole = Val::Imm(-1);
        match (&sa.kind, &sb.kind) {
            (ShapeKind::Ptr { words: 1, .. }, ShapeKind::StrPart { .. }) => {
                let string = self.load(from, PTR);
                self.narrow(string, to);
            }
            (ShapeKind::Ptr { words: 1, .. }, ShapeKind::StrEither) => {
                let string = self.load(from, PTR);
                self.put(to, Src::Words([string.into(), whole, whole], 2), 16);
            }
            (ShapeKind::StrEither, ShapeKind::Ptr { words: 1, .. }) => {
                let string = self.load(from, PTR);
                self.store(to, string.into(), PTR);
            }
            (ShapeKind::StrPart { .. }, ShapeKind::StrEither) => self.copy(to, from, sa.size),
            (ShapeKind::StrEither, ShapeKind::StrPart { .. }) => {
                let (ptr, len) = (self.load(from, PTR), self.load(from.plus(8), PTR));
                let [part, after] = [self.block(), self.block()];
                self.continue_if(Cond::E, len.into(), whole, Width::Q, part);
                self.narrow(ptr, to);
                self.emit(Inst::Jmp(after));
                self.start(part);
                self.put(to, Src::Words([ptr.into(), len.into(), whole], 2), 16);
                self.emit(Inst::Jmp(after));
                self.start(after);
            }
            (
                ShapeKind::Sum {
                    tag: TagRepr::Direct { width },
                    cases: ca,
                },
                ShapeKind::Sum { cases: cb, .. },
            ) => {
                let w = tag_width(*width);
                let tag = self.load(from, Num::Int(w, false));
                self.store(to, tag.into(), Num::Int(w, false));
                for (x, y) in ca.iter().zip(cb).filter(|(x, _)| !x.fields.is_empty()) {
                    // What a case that is not there would have is not set.
                    let after = self.block();
                    let want = self.imm(x.tag, w);
                    self.continue_if(Cond::E, tag.into(), want, w, after);
                    self.form_fields(&x.fields, &y.fields, from, to)?;
                    self.emit(Inst::Jmp(after));
                    self.start(after);
                }
            }
            (ShapeKind::Record { .. }, ShapeKind::Record { .. }) => {
                self.form_fields(&sa.fields, &sb.fields, from, to)?;
            }
            _ => return Err(format!("`{}` and `{}` are no two forms", sa.name, sb.name)),
        }
        Ok(())
    }

    fn form_fields(&mut self, a: &[Field], b: &[Field], from: Mem, to: Mem) -> Res<()> {
        for (x, y) in a.iter().zip(b) {
            let (from, to) = (from.plus(x.offset as i32), to.plus(y.offset as i32));
            self.form_parts(x.shape, y.shape, from, to)?;
        }
        Ok(())
    }

    /// The address and length of the whole string at `string`.
    fn narrow(&mut self, string: VReg, to: Mem) {
        let at = Mem::at(Base::V(string), 0);
        let (ptr, len) = (self.load(at, PTR), self.load(at.plus(8), PTR));
        self.put(to, Src::Words([ptr.into(), len.into(), Val::Imm(0)], 2), 16);
    }
}

pub(super) fn tag_width(bytes: u8) -> Width {
    match bytes {
        1 => Width::B,
        2 => Width::W,
        4 => Width::D,
        _ => Width::Q,
    }
}

pub(super) fn shift_op(op: BinOp, signed: bool) -> ShiftOp {
    match op {
        BinOp::Shl => ShiftOp::Shl,
        BinOp::Shr if signed => ShiftOp::Sar,
        _ => ShiftOp::Shr,
    }
}

fn condition(op: BinOp, signed: bool) -> Cond {
    match (op, signed) {
        (BinOp::Eq, _) => Cond::E,
        (BinOp::Ne, _) => Cond::Ne,
        (BinOp::Lt, true) => Cond::L,
        (BinOp::Lt, false) => Cond::B,
        (BinOp::Le, true) => Cond::Le,
        (BinOp::Le, false) => Cond::Be,
        (BinOp::Gt, true) => Cond::G,
        (BinOp::Gt, false) => Cond::A,
        (_, true) => Cond::Ge,
        (_, false) => Cond::Ae,
    }
}
