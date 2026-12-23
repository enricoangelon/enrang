//! A generic body made concrete (M4 plan b.3): what its types decide folded, each
//! call resolved, its arguments made what the callee takes, a `move` receiver
//! passed by an exclusive borrow of a temporary ([Y34]), and each compiler form
//! expanded in place.

use std::mem;

use enrang_base::{Idx, Span};
use enrang_hir::{
    CastKind, ConstValue, ConvKind, DefKind, FieldIdx, FnRef, IntrinsicKind, LangItem, Receiver,
    Ty, TyKind,
};
use enrang_mir::{
    BinOp, BlockId, Body, BodyOwner, BorrowOrigin, Callee, ConstKind, InstanceId, Local, Operand,
    Place, Proj, Rvalue, ShimKind, StatementKind, Terminator, TerminatorKind,
};
use enrang_target::OsLayer;

use crate::emit::Emit;
use crate::program::Instance;
use crate::resolve::Found;
use crate::subst::{statement_operands, terminator_operands};
use crate::worklist::{Mono, Res, internal, plain};

impl Mono<'_> {
    pub fn lower(&mut self, inst: &Instance, body: Body) -> Res<Body> {
        let n = body.blocks.len();
        let bool = self.tcx.common().bool;
        // A constructor's instance knows which of its fields a subclass set.
        let known = |op: &Operand| match op {
            Operand::Const(c) if let ConstKind::Value(ConstValue::Overridden(f)) = c.kind => {
                Operand::constant(ConstValue::Bool(inst.overrides.contains(&f)), bool)
            }
            op => op.clone(),
        };
        let mut e = Emit::within(self.tcx, body, BlockId::ENTRY);
        for i in 0..n {
            let id = BlockId::new(i);
            let nothing = Terminator::new(TerminatorKind::Unreachable, Span::DUMMY);
            let stmts = mem::take(&mut e.body.blocks[id].stmts);
            let term = mem::replace(&mut e.body.blocks[id].term, nothing);
            e.go(id);
            for st in stmts {
                (e.span, e.region) = (st.span, st.region);
                self.span = st.span;
                let mut kind = st.kind;
                let mut ops = Vec::new();
                statement_operands(&mut kind, &mut |op| ops.push(known(op)));
                let mut ops = self.constants(&mut e, ops)?.into_iter();
                statement_operands(&mut kind, &mut |op| *op = ops.next().expect("each one"));
                self.statement(&mut e, kind)?;
            }
            (e.span, e.region) = (term.span, term.region);
            self.span = term.span;
            let mut kind = term.kind;
            let mut ops = Vec::new();
            terminator_operands(&mut kind, &mut |op| ops.push(known(op)));
            let mut ops = self.constants(&mut e, ops)?.into_iter();
            terminator_operands(&mut kind, &mut |op| *op = ops.next().expect("each one"));
            self.terminator(&mut e, inst, kind)?;
        }
        Ok(e.body)
    }

    fn statement(&mut self, e: &mut Emit, st: StatementKind) -> Res<()> {
        let tcx = self.tcx;
        match st {
            StatementKind::Assign { dest, value } => {
                let value = match value {
                    // An upcast to `T` at `T := C` changes nothing.
                    Rvalue::Convert(_, op) if e.operand_ty(&op) == e.ty(dest) => Rvalue::Use(op),
                    // Payload-free enums compare by their tags.
                    Rvalue::Binary(op, a, b) if self.is_enum(e.operand_ty(&a)) => {
                        Rvalue::Binary(op, self.tag(e, a), self.tag(e, b))
                    }
                    value => value,
                };
                e.set(dest, value);
            }
            StatementKind::CheckClass { place, .. } if !self.is_open(e.ty(place)) => {}
            StatementKind::FieldInit { field, value } => e.put(field, value),
            StatementKind::DropGlue(p) if !tcx.needs_drop(e.ty(p)) => {}
            StatementKind::Nop => {}
            StatementKind::Intrinsic { kind, args, dest } => {
                if let Some(op) = int_op(kind)
                    && let (Some(dest), [a, b]) = (dest, &args[..])
                {
                    e.set(dest, Rvalue::Binary(op, a.clone(), b.clone()));
                    return Ok(());
                }
                if let (IntrinsicKind::FloatCast, Some(dest), [x]) = (kind, dest, &args[..]) {
                    let to = e.ty(dest);
                    e.set(dest, Rvalue::Cast(CastKind::FloatToFloat, x.clone(), to));
                    return Ok(());
                }
                let isize = tcx.common().isize;
                let folded = match kind {
                    IntrinsicKind::SizeOf(t) => {
                        let shape = self.plain_shape(t)?;
                        e.int(self.shapes.shapes[shape].size.into(), isize)
                    }
                    IntrinsicKind::AlignOf(t) => {
                        let shape = self.plain_shape(t)?;
                        e.int(self.shapes.shapes[shape].align.into(), isize)
                    }
                    IntrinsicKind::OffsetOf(t, f) => {
                        let shape = self.plain_shape(t)?;
                        let field = &self.shapes.shapes[shape].fields[f.index()];
                        e.int(field.offset.into(), isize)
                    }
                    // Beyond the level the processor is asked, and the VM is none.
                    IntrinsicKind::CpuHas(f)
                        if tcx.target().allowed.contains(f) || tcx.target().os == OsLayer::Vm =>
                    {
                        let has = tcx.target().allowed.contains(f);
                        Operand::constant(ConstValue::Bool(has), tcx.common().bool)
                    }
                    _ => {
                        if let IntrinsicKind::AllocArray(_) = kind {
                            self.rt_alloc()?;
                        }
                        e.push(StatementKind::Intrinsic { kind, args, dest });
                        return Ok(());
                    }
                };
                if let Some(dest) = dest {
                    // `usize` where the library asks for one.
                    let ty = e.ty(dest);
                    let folded = match folded {
                        Operand::Const(mut c) => {
                            if let ConstKind::Value(ConstValue::Int(_, t)) = &mut c.kind {
                                (*t, c.ty) = (ty, ty);
                            }
                            Operand::Const(c)
                        }
                        op => op,
                    };
                    e.put(dest, folded);
                }
            }
            StatementKind::Drop(..) => return internal("a `drop` that was not elaborated"),
            st => e.push(st),
        }
        Ok(())
    }

    fn is_enum(&self, ty: Ty) -> bool {
        matches!(self.tcx.kind(ty), TyKind::Adt(adt, _) if self.tcx.adt(adt).as_enum().is_some())
    }

    /// The tag of the enum value `op`.
    fn tag(&self, e: &mut Emit, op: Operand) -> Operand {
        let place = match op {
            Operand::Copy(p) | Operand::Move(p) => p,
            op => e.hold(e.operand_ty(&op), Rvalue::Use(op)).into(),
        };
        let tag = e.hold(self.tcx.common().u32, Rvalue::Discriminant(place));
        Operand::Copy(tag.into())
    }

    fn terminator(&mut self, e: &mut Emit, inst: &Instance, term: TerminatorKind) -> Res<()> {
        match term {
            TerminatorKind::Switch {
                value: Operand::Const(c),
                arms,
                otherwise,
            } if let ConstKind::Value(ConstValue::Bool(set)) = c.kind => {
                let bit = u128::from(set);
                let arm = arms.iter().find(|a| a.0 == bit).map(|a| a.1);
                match arm.or(otherwise) {
                    Some(b) => e.end(TerminatorKind::Goto(b)),
                    None => return internal("a switch with no arm for a constant"),
                }
                Ok(())
            }
            TerminatorKind::Call {
                callee,
                args,
                dest,
                next,
            } => self.call_term(e, inst, callee, args, dest, next),
            term => {
                e.end(term);
                Ok(())
            }
        }
    }

    // -----------------------------------------------------------------------------
    // Calls.

    fn call_term(
        &mut self,
        e: &mut Emit,
        inst: &Instance,
        callee: Callee,
        args: Vec<Operand>,
        dest: Place,
        next: Option<BlockId>,
    ) -> Res<()> {
        let recv = args.first().map(|a| e.operand_ty(a));
        let (callee, args) = match callee {
            Callee::Fn(f) if self.tcx.def(f.def).kind == DefKind::Ctor => {
                let overrides = self.overrides(e, inst, f, &args[0])?;
                let args = self.fit(e, f, args)?;
                let ctor = Instance {
                    owner: BodyOwner::Fn(f.def),
                    args: f.args,
                    overrides,
                    forms: None,
                };
                (Callee::Inst(self.instance(ctor)?), args)
            }
            Callee::Fn(f) => {
                let found = self.resolve(f, recv, false)?;
                let args = self.counted(e, f, &found, args);
                return self.run(e, found, args, dest, next);
            }
            Callee::Virtual { method, .. } => {
                let found = self.resolve(method, recv, true)?;
                let args = self.counted(e, method, &found, args);
                return self.run(e, found, args, dest, next);
            }
            Callee::NamedFill { class, left_out } => {
                let overrides = self.filled(class, &left_out)?;
                let fill = Instance {
                    overrides,
                    ..plain(self.tcx, BodyOwner::Shim(ShimKind::NamedFill(class)))
                };
                (Callee::Inst(self.instance(fill)?), args)
            }
            Callee::ImplicitCtor { class } => {
                let overrides = self.overrides_from(e, inst, class, &args[0])?;
                let ctor = Instance {
                    overrides,
                    ..plain(self.tcx, BodyOwner::Shim(ShimKind::ImplicitCtor { class }))
                };
                let to = self.tcx.mk_raw(class);
                let raw = self.coerce(e, args[0].clone(), to)?;
                let object = self.pointee(e, &raw)?;
                let this = e.borrow(object, true);
                (Callee::Inst(self.instance(ctor)?), vec![this])
            }
            Callee::Form(form) => return self.form(e, form, None, args, dest, next),
            Callee::FormParts { form, parts } => {
                return self.form(e, form, Some(parts), args, dest, next);
            }
            callee => (callee, args),
        };
        e.end(TerminatorKind::Call {
            callee,
            args,
            dest,
            next,
        });
        Ok(())
    }

    /// The arguments for `found`, which a call of `f` with `args` runs. The method of
    /// a class may give a default to a parameter that `f`, the base's or the
    /// interface's, gives none (S:840); such a call supplies every one.
    fn counted(&self, e: &Emit, f: FnRef, found: &Found, mut args: Vec<Operand>) -> Vec<Operand> {
        if let Found::Fn(g) | Found::Virtual(g) = found
            && self.has_defaults(*g)
            && !self.has_defaults(f)
        {
            args.push(self.all_supplied(e, *g));
        }
        args
    }

    /// Ends the block in a call of `found`, which goes on to `next`.
    fn run(
        &mut self,
        e: &mut Emit,
        found: Found,
        args: Vec<Operand>,
        dest: Place,
        next: Option<BlockId>,
    ) -> Res<()> {
        if let Found::Print(ty) = found {
            let place = self.pointee(e, &args[0])?;
            self.print(e, ty, place, &args[1], false)?;
            return self.to(e, next);
        }
        if let Found::Clone(ty) = found
            && self.is_copy(ty)
        {
            let place = self.pointee(e, &args[0])?;
            e.put(dest, Operand::Copy(place));
            return self.to(e, next);
        }
        let (callee, args, ret) = self.callee(e, found, args)?;
        let want = e.ty(dest);
        let same = self.tcx.same_ignoring_rows(ret, want);
        if next.is_none() || same || self.tcx.kind(ret) == TyKind::Never {
            e.end(TerminatorKind::Call {
                callee,
                args,
                dest,
                next,
            });
            return Ok(());
        }
        let made = e.call(callee, args, ret);
        let made = self.coerce(e, Operand::Move(made.into()), want)?;
        e.put(dest, made);
        self.to(e, next)
    }

    /// The callee that runs `found`, its arguments made what it takes, and what it
    /// returns.
    fn callee(
        &mut self,
        e: &mut Emit,
        found: Found,
        args: Vec<Operand>,
    ) -> Res<(Callee, Vec<Operand>, Ty)> {
        let kind = match found {
            Found::Fn(f) => {
                let args = self.fit(e, f, args)?;
                let ret = self.ret_ty(f);
                return Ok((Callee::Inst(self.func(f.def, f.args)?), args, ret));
            }
            Found::Virtual(method) => {
                let args = self.fit(e, method, args)?;
                let table = match &args[0] {
                    Operand::Move(p) | Operand::Copy(p) => Operand::Copy(*p),
                    Operand::Const(_) => return internal("a dynamic call on a constant"),
                };
                return Ok((Callee::Virtual { method, table }, args, self.ret_ty(method)));
            }
            Found::Clone(ty) => ShimKind::CloneGlue(ty),
            Found::Equal(ty) => ShimKind::EqGlue(ty),
            Found::Print(ty) => ShimKind::DisplayGlue(ty),
        };
        let id = self.shim(kind)?;
        let sig = self.sig(id);
        let mut fitted = Vec::new();
        for (op, &want) in args.into_iter().zip(&sig.params) {
            fitted.push(self.coerce(e, op, want)?);
        }
        Ok((Callee::Inst(id), fitted, sig.ret))
    }

    /// Calls `f`, resolved, and goes on after it; what it returned.
    pub fn call(&mut self, e: &mut Emit, f: FnRef, args: Vec<Operand>) -> Res<Local> {
        let recv = args.first().map(|a| e.operand_ty(a));
        let found = self.resolve(f, recv, false)?;
        let args = self.counted(e, f, &found, args);
        if let Found::Print(ty) = found {
            let place = self.pointee(e, &args[0])?;
            self.print(e, ty, place, &args[1], false)?;
            return Ok(e.temp(self.tcx.common().void));
        }
        let (callee, args, ret) = self.callee(e, found, args)?;
        if self.tcx.kind(ret) == TyKind::Never {
            e.call_never(callee, args);
            let after = e.block();
            e.go(after);
            return Ok(e.temp(ret));
        }
        Ok(e.call(callee, args, ret))
    }

    /// Calls the lang function `item`, or a method of a lang class.
    pub fn call_lang(
        &mut self,
        e: &mut Emit,
        item: LangItem,
        method: Option<&str>,
        targs: &[Ty],
        args: Vec<Operand>,
    ) -> Res<Local> {
        let def = match method {
            Some(name) => self.lang_method(item, name)?,
            None => self.lang(item)?,
        };
        let args_of = self.tcx.intern_list(targs);
        self.call(e, FnRef { def, args: args_of }, args)
    }

    /// The place a reference operand points at.
    pub fn pointee(&mut self, e: &mut Emit, op: &Operand) -> Res<Place> {
        let p = match op {
            Operand::Copy(p) | Operand::Move(p) => *p,
            Operand::Const(_) => {
                let ty = e.operand_ty(op);
                e.hold(ty, Rvalue::Use(op.clone())).into()
            }
        };
        Ok(e.deref(p))
    }

    fn ret_ty(&self, f: FnRef) -> Ty {
        self.fn_subst(f).ty(self.tcx, self.tcx.sig(f.def).ret)
    }

    /// `args` as `f` takes them: each at its parameter's type, a `move` receiver
    /// behind a reference.
    pub fn fit(&mut self, e: &mut Emit, f: FnRef, args: Vec<Operand>) -> Res<Vec<Operand>> {
        let tcx = self.tcx;
        let (params, _) = self.decl_tys(f.def);
        let subst = self.fn_subst(f);
        let recv = args.first().map(|a| e.operand_ty(a));
        let at = param_indices(&args, params.len(), tcx.takes_this(f.def));
        let Some(at) = at else {
            return internal(format!(
                "`{}` given {} arguments",
                self.def_name(f.def),
                args.len()
            ));
        };
        let mut out = Vec::new();
        for (op, k) in args.into_iter().zip(at) {
            let mut want = subst.ty(tcx, params[k]);
            let mut op = op;
            if k == 0 && tcx.takes_this(f.def) {
                // An interface's `Self`, a `Box<I>` one included, is the object;
                // `Box`'s own `move` methods take the box.
                let have = e.operand_ty(&op);
                let own = tcx.mk_ref(have) == want;
                if tcx.has_params(want) || self.is_dynamic_box(have) && !own {
                    want = recv.expect("a receiver");
                }
                let by_value = !matches!(tcx.kind(e.operand_ty(&op)), TyKind::Ref(_))
                    || e.operand_ty(&op) != want && tcx.mk_ref(e.operand_ty(&op)) == want;
                if self.receiver(f.def) == Some(Receiver::Move) && by_value {
                    let ty = e.operand_ty(&op);
                    let object = e.hold(ty, Rvalue::Use(op));
                    op = e.borrow(object, true);
                }
            }
            out.push(self.coerce(e, op, want)?);
        }
        Ok(out)
    }

    fn is_dynamic_box(&self, ty: Ty) -> bool {
        matches!(self.tcx.kind(ty), TyKind::Boxed(t) if self.tcx.is_interface_ty(t) || self.is_open(t))
    }

    /// `op` at type `want`: a reference to an object made one to its base, to an
    /// interface or to a view.
    pub fn coerce(&mut self, e: &mut Emit, op: Operand, want: Ty) -> Res<Operand> {
        let tcx = self.tcx;
        let have = e.operand_ty(&op);
        if tcx.same_ignoring_rows(have, want) || tcx.kind(have) == TyKind::Never {
            return Ok(op);
        }
        let conv = match (tcx.kind(have), tcx.kind(want)) {
            (TyKind::Ref(a), TyKind::Ref(b)) | (TyKind::Boxed(a), TyKind::Boxed(b)) => {
                let boxed = matches!(tcx.kind(have), TyKind::Boxed(_));
                match (tcx.kind(a), tcx.kind(b)) {
                    _ if tcx.is_interface_ty(b) => Some(match boxed {
                        true => ConvKind::BoxToInterface,
                        false => ConvKind::RefToInterface,
                    }),
                    (TyKind::Array(_), TyKind::Slice(_)) => Some(ConvKind::ArrayToSlice),
                    (TyKind::Fixed(..), TyKind::Slice(_)) => Some(ConvKind::FixedToSlice),
                    (TyKind::Adt(..), TyKind::Adt(..)) if self.chain(a).contains(&b) => {
                        Some(ConvKind::Upcast)
                    }
                    _ => None,
                }
            }
            (TyKind::Raw(_), TyKind::Raw(_)) => {
                let t = e.hold(want, Rvalue::Cast(CastKind::RawToRaw, op, want));
                return Ok(Operand::Move(t.into()));
            }
            _ => None,
        };
        match conv {
            Some(kind) => Ok(Operand::Move(
                e.hold(want, Rvalue::Convert(kind, op)).into(),
            )),
            None => internal(format!(
                "`{}` where `{}` goes",
                tcx.ty_path_string(have),
                tcx.ty_path_string(want)
            )),
        }
    }

    pub fn rt_alloc(&mut self) -> Res<InstanceId> {
        if let Some(id) = self.out.rt_alloc {
            return Ok(id);
        }
        let id = self.func(self.lang(LangItem::RtAlloc)?, self.tcx.empty_list())?;
        self.out.rt_alloc = Some(id);
        Ok(id)
    }

    // -----------------------------------------------------------------------------
    // Which fields a constructor leaves to a subclass (A:625).

    /// The fields of a named form's class that its fields fill themselves.
    fn filled(&self, class: Ty, left_out: &[FieldIdx]) -> Res<Vec<FieldIdx>> {
        let TyKind::Adt(adt, _) = self.tcx.kind(class) else {
            return internal("a named form of no class");
        };
        let fields = self.tcx.adt(adt).as_class().map_or(0, |c| c.fields.len());
        let all = (0..fields).map(FieldIdx::new);
        Ok(all.filter(|f| !left_out.contains(f)).collect())
    }

    fn overrides(&self, e: &Emit, inst: &Instance, f: FnRef, this: &Operand) -> Res<Vec<FieldIdx>> {
        let class = self.tcx.def(f.def).parent.and_then(|p| self.tcx.adt_of(p));
        let Some(class) = class else {
            return internal("a constructor of no class");
        };
        let ty = self.tcx.mk_adt(class, &self.tcx.list(f.args));
        self.overrides_from(e, inst, ty, this)
    }

    /// The fields that the classes between the object `this` names and `class`
    /// override, and, for a `super(...)`, what this constructor's own caller does.
    fn overrides_from(
        &self,
        e: &Emit,
        inst: &Instance,
        class: Ty,
        this: &Operand,
    ) -> Res<Vec<FieldIdx>> {
        let tcx = self.tcx;
        let Some((object, through)) = e.object_of(this) else {
            return internal("a constructor call on no object");
        };
        let mut out = match through {
            true => inst.overrides.clone(),
            false => Vec::new(),
        };
        for t in self.chain(object) {
            if t == class {
                break;
            }
            let TyKind::Adt(adt, _) = tcx.kind(t) else {
                break;
            };
            out.extend(&tcx.adt(adt).as_class().expect("a class").overrides);
        }
        out.sort();
        out.dedup();
        Ok(out)
    }
}

/// The parameter each of `args` fills, of `total`: a call that leaves defaulted ones
/// out gives those supplied, the hidden ones, then how many it supplied (A:937).
pub fn param_indices(args: &[Operand], total: usize, takes_this: bool) -> Option<Vec<usize>> {
    let n = args.len();
    if n == total {
        return Some((0..n).collect());
    }
    let Some(Operand::Const(c)) = args.last() else {
        return None;
    };
    let ConstKind::Value(ConstValue::Int(supplied, _)) = c.kind else {
        return None;
    };
    let given = supplied as usize + usize::from(takes_this);
    let missing = total.checked_sub(n)?;
    Some(
        (0..n)
            .map(|k| if k < given { k } else { k + missing })
            .collect(),
    )
}

impl Emit<'_> {
    pub fn operand_ty(&self, op: &Operand) -> Ty {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.ty(*p),
            Operand::Const(c) => c.ty,
        }
    }

    /// The type of the object a constructor's first argument names, and whether it
    /// is the one this constructor was given, as a `super(...)`'s is.
    fn object_of(&self, this: &Operand) -> Option<(Ty, bool)> {
        let mut p = this.place()?;
        loop {
            let made = (self.body.blocks.iter().rev())
                .flat_map(|b| b.stmts.iter().rev())
                .find_map(|st| match &st.kind {
                    StatementKind::Assign { dest, value } if *dest == p => Some(value),
                    _ => None,
                })?;
            match made {
                Rvalue::Use(op) | Rvalue::Convert(_, op) | Rvalue::Cast(_, op, _) => {
                    p = op.place()?;
                }
                Rvalue::Ref { place, .. } | Rvalue::AddrOf(place) => {
                    let given = place.local == Local(1)
                        && self.body.projs(*place).first() == Some(&Proj::Deref);
                    return Some((self.ty(*place), given));
                }
                _ => return None,
            }
        }
    }

    /// `&place`, a borrow of one statement.
    pub fn shared(&mut self, place: impl Into<Place>) -> Operand {
        self.borrow(place, false)
    }

    /// `&*r` of a reference operand, so it can be used again.
    pub fn again(&mut self, r: &Operand) -> Operand {
        match r {
            Operand::Copy(p) | Operand::Move(p) => {
                let (ty, place) = (self.ty(*p), self.deref(*p));
                let value = Rvalue::Ref {
                    place,
                    origin: BorrowOrigin::Reborrow,
                    excl: true,
                };
                Operand::Move(self.hold(ty, value).into())
            }
            Operand::Const(_) => r.clone(),
        }
    }
}

/// The MIR operation, which wraps, that an integer intrinsic names.
fn int_op(kind: IntrinsicKind) -> Option<BinOp> {
    Some(match kind {
        IntrinsicKind::IntAdd => BinOp::Add,
        IntrinsicKind::IntSub => BinOp::Sub,
        IntrinsicKind::IntMul => BinOp::Mul,
        IntrinsicKind::IntShl => BinOp::Shl,
        IntrinsicKind::IntShr => BinOp::Shr,
        IntrinsicKind::IntLess => BinOp::Lt,
        _ => return None,
    })
}
