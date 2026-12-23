//! Calls (ARCHITECTURE 7.6). A result that no register holds goes where a hidden
//! first argument points; an argument that none holds is passed by the address of a
//! copy the callee may write, or of the value itself when it is moved.

use enrang_base::Idx;
use enrang_hir::{ConstValue, LangItem};
use enrang_lir::{Arg, Base, Class, FpWidth, Inst, Mem, Sym, Target, VReg, Val};
use enrang_mir::{
    BlockId, Callee, ConstKind, InstanceId, Local, Operand, Place, StaticId, TerminatorKind,
};
use enrang_mono::{MonoBody, Reloc, ShapeId, ShapeKind, TableRef};

use super::values::Src;
use super::{Cx, PTR, Res};
use crate::symbols::Named;

impl<'m> Cx<'m, '_> {
    /// Calls a function whose arguments and result are scalars.
    pub(super) fn call_sym(&mut self, sym: Sym, args: Vec<Arg>, ret: Option<VReg>) {
        let loc = self.loc;
        self.emit(Inst::Call {
            target: Target::Sym(sym),
            args,
            ret,
            loc,
        });
    }

    pub(super) fn call_inst(&mut self, i: InstanceId, args: &[Val]) {
        if self.does_nothing(i) {
            return;
        }
        let sym = self.syms.sym(Named::Inst(i));
        self.call_sym(sym, args.iter().map(|&a| Arg::Val(a)).collect(), None);
    }

    /// Whether a function returns without a statement, like the one that fills the
    /// fields of a class that has none. No call to it is made.
    fn does_nothing(&self, i: InstanceId) -> bool {
        let b = &self.m.bodies[i];
        let first = &b.body.blocks[BlockId::ENTRY];
        let empty = first.stmts.is_empty() && first.term.kind == TerminatorKind::Return;
        empty && !b.asm.naked && !self.probed
    }

    /// `a % b`, which no instruction computes. The remainder of two `f32` is exact in
    /// `f64`, and is an `f32`.
    pub(super) fn float_rem(&mut self, a: VReg, b: VReg, w: FpWidth) -> Res<VReg> {
        let mut widen = |src| match w {
            FpWidth::D => src,
            FpWidth::S => {
                let dst = self.f.vreg(Class::X);
                self.emit(Inst::FpConv { dst, src, from: w });
                dst
            }
        };
        let (a, b) = (widen(a), widen(b));
        let sym = self.syms.helper(self.m, LangItem::Remf64)?;
        let out = self.f.vreg(Class::X);
        let args = vec![Arg::Val(a.into()), Arg::Val(b.into())];
        self.call_sym(sym, args, Some(out));
        if w == FpWidth::D {
            return Ok(out);
        }
        let dst = self.f.vreg(Class::X);
        self.emit(Inst::FpConv {
            dst,
            src: out,
            from: FpWidth::D,
        });
        Ok(dst)
    }

    pub(super) fn call(&mut self, callee: &Callee, args: &[Operand], dest: Place) -> Res<()> {
        let mut out = Vec::new();
        // The whole parameter list, where the call may leave some of it out.
        let mut params: Option<&'m MonoBody> = None;
        let mut args = args;
        let target = match callee {
            Callee::Inst(i) if self.does_nothing(*i) => return Ok(()),
            Callee::Inst(i) => {
                params = Some(&self.m.bodies[*i]);
                Target::Sym(self.syms.sym(Named::Inst(*i)))
            }
            Callee::FnPtr(Operand::Const(c)) if matches!(c.kind, ConstKind::Inst(_)) => {
                let ConstKind::Inst(i) = c.kind else {
                    unreachable!("just matched");
                };
                Target::Sym(self.syms.sym(Named::Inst(i)))
            }
            Callee::FnPtr(op) => Target::Ptr(self.reg(op)?.0),
            Callee::ClosureLocal(l) => {
                let at = Place::local(*l);
                let (code, env) = (self.word_of(at, 0)?, self.word_of(at, 1)?);
                out.push(Arg::Val(env.into()));
                Target::Ptr(code)
            }
            Callee::Virtual { method, table } => {
                let shape = self.operand_shape(table)?;
                let ShapeKind::Ptr { to, words, .. } = self.shape(shape).kind else {
                    return Err("a dynamic call on no reference".to_owned());
                };
                let p = table.place().ok_or("a constant receiver")?;
                let (table, slots) = match &self.shape(to).kind {
                    ShapeKind::Record { class: Some(c) } => (c.used, &c.slots),
                    ShapeKind::Iface { slots } => (self.some_table(to), slots),
                    _ => return Err("a dynamic call on no class".to_owned()),
                };
                let slot = *slots.get(&method.def).ok_or("a method with no slot")?;
                params = table.and_then(|t| self.method_at(t, slot));
                let table = match words {
                    1 => {
                        let object = self.word_of(p, 0)?;
                        self.load(Mem::at(Base::V(object), 0), PTR)
                    }
                    _ => {
                        // The receiver is the object's address alone.
                        let (this, rest) = args.split_first().ok_or("no receiver")?;
                        args = rest;
                        let this = this.place().ok_or("a constant receiver")?;
                        let object = self.word_of(this, 0)?;
                        out.push(Arg::Val(object.into()));
                        self.word_of(p, 1)?
                    }
                };
                Target::Mem(Mem::at(Base::V(table), slot as i32 * 8))
            }
            _ => return Err("a callee mono did not resolve".to_owned()),
        };
        self.arguments(callee, params, args, &mut out)?;
        self.finish_call(target, out, args, dest)
    }

    /// Evaluates the arguments into the parameters they fill. A call that leaves
    /// defaulted ones out passes those supplied, the hidden ones, then the number
    /// supplied.
    fn arguments(
        &mut self,
        callee: &Callee,
        params: Option<&'m MonoBody>,
        args: &[Operand],
        out: &mut Vec<Arg>,
    ) -> Res<()> {
        // What a receiver taken out of `args` filled.
        let before = match callee {
            Callee::Virtual { .. } => out.len(),
            _ => 0,
        };
        let given = args.len() + before;
        let total = params.map_or(given, |p| p.body.arg_count as usize);
        if given > total {
            return Err("a call with too many arguments".to_owned());
        }
        let missing = total - given;
        // How many come before those left out.
        let first = match (callee, missing) {
            (_, 0) => given,
            (Callee::Virtual { .. }, _) => given - 1,
            _ => {
                let Some(Operand::Const(c)) = args.last() else {
                    return Err("a call with too few arguments".to_owned());
                };
                let ConstKind::Value(ConstValue::Int(supplied, _)) = c.kind else {
                    return Err("a call with too few arguments".to_owned());
                };
                supplied as usize + usize::from(params.is_some_and(|p| p.takes_this))
            }
        };
        for (k, op) in args.iter().enumerate() {
            if k + before == first {
                let params = params.expect("a call that leaves some out knows its callee");
                for l in first + 1..=first + missing {
                    let id = params.locals[Local::new(l)];
                    self.left_out(id, out);
                }
            }
            if let (Callee::Inst(_), Some(p)) = (callee, params) {
                let l = if k < first { k + 1 } else { k + 1 + missing };
                let want = self.shape(p.locals[Local::new(l)]);
                let have = self.shape(self.operand_shape(op)?);
                if want.size != have.size {
                    return Err(format!("argument {k}, `{}` for `{}`", have.name, want.name));
                }
            }
            self.argument(op, out)?;
        }
        Ok(())
    }

    /// Gives a parameter that the callee fills in its register or its room.
    fn left_out(&mut self, id: ShapeId, out: &mut Vec<Arg>) {
        let shape = self.shape(id);
        match self.num(id) {
            Some(num) => out.push(Arg::None(num.class())),
            None if shape.size == 0 => {}
            None => {
                let room = self.temp(shape.size, shape.align);
                out.push(Arg::Val(self.address(room).into()));
            }
        }
    }

    fn argument(&mut self, op: &Operand, out: &mut Vec<Arg>) -> Res<()> {
        let id = self.operand_shape(op)?;
        let shape = self.shape(id);
        if let Operand::Move(p) = op
            && self.num(id).is_none()
            && shape.size > 0
            && self.in_local(*p)?
        {
            // Nothing reads it again, so the callee may have it as it is.
            let mem = self.place(*p)?.mem()?;
            out.push(Arg::Val(self.address(mem).into()));
            return Ok(());
        }
        match self.src(op, id)? {
            Src::Unit => {}
            Src::Scalar(v, _) => out.push(Arg::Val(v)),
            src => {
                let copy = self.temp(shape.size, shape.align);
                self.put(copy, src, shape.size);
                out.push(Arg::Val(self.address(copy).into()));
            }
        }
        Ok(())
    }

    fn finish_call(
        &mut self,
        target: Target,
        mut out: Vec<Arg>,
        args: &[Operand],
        dest: Place,
    ) -> Res<()> {
        let id = self.shape_at(dest)?;
        let shape = self.shape(id);
        let loc = self.loc;
        let call = |cx: &mut Self, args, ret| {
            cx.emit(Inst::Call {
                target,
                args,
                ret,
                loc,
            });
        };
        if let Some(num) = self.num(id) {
            let ret = self.f.vreg(num.class());
            call(self, out, Some(ret));
            return self.set_num(dest, ret, num);
        }
        if shape.size == 0 {
            call(self, out, None);
            return Ok(());
        }
        // The result is written over nothing that an argument lends or points at.
        let direct = self.is_apart(dest, args)?;
        let to = match direct {
            true => self.place(dest)?.mem()?,
            false => self.temp(shape.size, shape.align),
        };
        let at = self.address(to);
        out.insert(0, Arg::Val(at.into()));
        call(self, out, None);
        if !direct {
            let mem = self.place(dest)?.mem()?;
            self.copy(mem, to, shape.size);
        }
        Ok(())
    }

    /// A table for an interface: every one lists the same members in the same order.
    fn some_table(&self, iface: ShapeId) -> Option<StaticId> {
        self.m
            .shapes
            .iter()
            .find_map(|s| match (s.ifaces.get(&iface)?, &s.kind) {
                (TableRef::Static(t), _) => Some(*t),
                (TableRef::Indexed(n), ShapeKind::Record { class: Some(c) }) => {
                    match self.address_at(c.table, *n)? {
                        Reloc::Static(t) => Some(t),
                        Reloc::Inst(_) => None,
                    }
                }
                _ => None,
            })
    }

    /// The address that a word of a table holds.
    fn address_at(&self, table: StaticId, word: u32) -> Option<Reloc> {
        let relocs = &self.m.statics[table].relocs;
        relocs.iter().find(|r| r.0 == word * 8).map(|r| r.1)
    }

    fn method_at(&self, table: StaticId, word: u32) -> Option<&'m MonoBody> {
        match self.address_at(table, word)? {
            Reloc::Inst(i) => Some(&self.m.bodies[i]),
            Reloc::Static(_) => None,
        }
    }
}
