//! The bodies the compiler writes (A:638; M4 plan b.5): dropping, cloning and
//! comparing a type's parts, the adapters between function values, and the start
//! of a program. Each is ordinary MIR, so the VM and native code run one logic.

use enrang_base::Idx;
use enrang_hir::{
    Abi, CastKind, ConstValue, Entry, FieldIdx, FnPtrSig, FnRef, LangItem, Ty, TyKind, VariantIdx,
};
use enrang_mir::{
    AggregateKind, BinOp, BlockId, Body, BodyOwner, Callee, Local, Operand, Place, Proj, Rvalue,
    ShimKind, StatementKind, TerminatorKind,
};

use crate::emit::Emit;
use crate::program::{Instance, SigForms, table};
use crate::worklist::{Mono, Res, Sig, internal, plain, reads_args};

impl Mono<'_> {
    pub fn shim_sig(&mut self, inst: &Instance, kind: ShimKind) -> Res<Sig> {
        let tcx = self.tcx;
        let c = tcx.common();
        let (void, bool) = (c.void, c.bool);
        let row = |ty: Ty| match tcx.kind(ty) {
            TyKind::FnPtr(_, s) | TyKind::Closure(s) => {
                let s = tcx.fn_sig(s);
                Ok((s.params.iter().map(|p| p.0).collect::<Vec<_>>(), s.ret))
            }
            _ => internal("a function value of no function type"),
        };
        let given = || match tcx.list(inst.args).split_last() {
            Some((&ret, params)) => Ok((params.to_vec(), ret)),
            None => internal("an adapter with no signature"),
        };
        let (params, ret) = match kind {
            ShimKind::DropGlue(t) => (vec![tcx.mk_raw(t)], void),
            ShimKind::NamedFill(t) => (vec![tcx.mk_raw(t)], void),
            ShimKind::ImplicitCtor { class } => (vec![tcx.mk_ref(class)], void),
            ShimKind::CloneGlue(t) => (vec![tcx.mk_ref(t)], t),
            ShimKind::EqGlue(t) => (vec![tcx.mk_ref(t); 2], bool),
            ShimKind::DisplayGlue(t) => (vec![tcx.mk_ref(t), self.formatter_ref()?], void),
            ShimKind::StringFormEnv { from, to } => {
                let (mut params, ret) = row(to)?;
                params.insert(0, tcx.mk_ref(tcx.mk_tuple(&[from])));
                (params, ret)
            }
            ShimKind::StringForm(_) | ShimKind::AbstractStub(_) => given()?,
            ShimKind::FnAsClosure(f) => {
                let (mut params, ret) = given()?;
                params.insert(0, tcx.mk_ref(tcx.mk_tuple(&self.hidden_tys(f))));
                (params, ret)
            }
            ShimKind::FnValueAsClosure(ty) => {
                let (mut params, ret) = row(ty)?;
                params.insert(0, tcx.mk_ref(tcx.mk_tuple(&[ty])));
                (params, ret)
            }
            ShimKind::ArrowAsFn(owner, k) => {
                let body = self.generic(BodyOwner::Arrow(owner, k))?;
                let subst = self.subst_of(inst);
                let ty = |l: Local| subst.ty(tcx, body.locals[l].ty);
                (
                    body.args().skip(1).map(ty).collect(),
                    subst.ty(tcx, body.ret_ty()),
                )
            }
            ShimKind::Start => (Vec::new(), c.i32),
            ShimKind::Test(_) => (vec![c.isize], c.i32),
        };
        let mut sig = Sig::plain(tcx, params, ret);
        if let Some(forms) = &inst.forms {
            sig.forms = SigForms {
                params: forms.params.clone(),
                ret: match kind {
                    ShimKind::DropGlue(_) => Vec::new(),
                    _ => forms.ret.clone(),
                },
            };
        }
        Ok(sig)
    }

    /// The types of the hidden arguments of `f`.
    fn hidden_tys(&self, f: FnRef) -> Vec<Ty> {
        let (params, _) = self.decl_tys(f.def);
        let n = self.hidden_count(f);
        let last = params.len() - usize::from(self.has_defaults(f));
        params[last - n..last].to_vec()
    }

    fn hidden_count(&self, f: FnRef) -> usize {
        self.program.hidden_args.get(&f.def).map_or(0, Vec::len)
    }

    pub fn has_defaults(&self, f: FnRef) -> bool {
        self.tcx.sig(f.def).params.iter().any(|p| p.has_default)
    }

    /// The argument that tells a function it was given `n` parameters (A:967).
    fn supplied(&self, e: &Emit, n: usize) -> Operand {
        e.int(n as i128, self.tcx.common().isize)
    }

    /// The same for a call that gives `f` every parameter.
    pub fn all_supplied(&self, e: &Emit, f: FnRef) -> Operand {
        self.supplied(e, self.tcx.sig(f.def).params.len())
    }

    pub fn shim_body(&mut self, inst: &Instance, sig: &Sig, kind: ShimKind) -> Res<Body> {
        let tcx = self.tcx;
        let mut e = Emit::shim(tcx, kind, &sig.params, sig.ret);
        let (one, two) = (Local(1), Local(2));
        let out = Local::RETURN;
        match kind {
            ShimKind::DropGlue(ty) => {
                let place = e.deref(one);
                self.drop_parts(&mut e, ty, place)?;
            }
            ShimKind::CloneGlue(ty) => {
                let place = e.deref(one);
                self.clone_parts(&mut e, ty, place)?;
            }
            ShimKind::EqGlue(ty) => {
                let (a, b) = (e.deref(one), e.deref(two));
                let differ = e.block();
                self.equal_parts(&mut e, ty, a, b, differ, false)?;
                let bool = tcx.common().bool;
                let is = |b| Operand::constant(ConstValue::Bool(b), bool);
                e.put(out, is(true));
                e.end(TerminatorKind::Return);
                e.go(differ);
                e.put(out, is(false));
            }
            ShimKind::DisplayGlue(ty) => {
                let (place, f) = (e.deref(one), Operand::Copy(two.into()));
                // A number or a text is so printed only behind an interface.
                match tcx.kind(ty) {
                    TyKind::Str | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool => {
                        self.print(&mut e, ty, place, &f, false)?;
                    }
                    _ => self.print_parts(&mut e, ty, place, &f, false)?,
                }
            }
            ShimKind::NamedFill(class) => {
                let place = e.deref(one);
                if self.has_table(class) {
                    e.push(StatementKind::SetTable { place, class });
                }
                let ctor = Instance {
                    overrides: inst.overrides.clone(),
                    ..plain(tcx, BodyOwner::Shim(ShimKind::ImplicitCtor { class }))
                };
                let ctor = Callee::Inst(self.instance(ctor)?);
                let this = e.borrow(place, true);
                e.call_into(ctor, vec![this], out);
            }
            ShimKind::StringForm(f) => {
                let args = (1..=sig.params.len()).map(|k| e.argument(k)).collect();
                self.adapter(&mut e, f, args, sig.ret)?;
            }
            ShimKind::FnAsClosure(f) => {
                let mut args: Vec<_> = (2..=sig.params.len()).map(|k| e.argument(k)).collect();
                let env = e.deref(one);
                for i in 0..self.hidden_count(f) {
                    let field = e.field(env, i);
                    let ty = e.ty(field);
                    args.push(e.held(ty, Operand::Copy(field)));
                }
                self.adapter(&mut e, f, args, sig.ret)?;
            }
            ShimKind::FnValueAsClosure(ty) => {
                let args = (2..=sig.params.len()).map(|k| e.argument(k)).collect();
                let env = e.deref(one);
                let field = e.field(env, 0);
                let f = e.held(ty, Operand::Copy(field));
                e.return_call(Callee::FnPtr(f), args);
            }
            ShimKind::ArrowAsFn(owner, k) => {
                let unit = tcx.mk_tuple(&[]);
                let env = e.hold(unit, Rvalue::Aggregate(AggregateKind::ClosureEnv, vec![]));
                let mut args = vec![e.shared(env)];
                args.extend((1..=sig.params.len()).map(|k| e.argument(k)));
                let mut forms = sig.forms.clone();
                forms.params.insert(0, Vec::new());
                let arrow = Instance {
                    owner: BodyOwner::Arrow(owner, k),
                    args: inst.args,
                    overrides: Vec::new(),
                    forms: Some(forms),
                };
                let arrow = Callee::Inst(self.instance(arrow)?);
                e.return_call(arrow, args);
            }
            ShimKind::AbstractStub(f) => {
                let name = e.text(&self.def_name(f.def));
                self.call_lang(&mut e, LangItem::AbstractCalled, None, &[], vec![name])?;
                e.end(TerminatorKind::Unreachable);
                return Ok(e.body);
            }
            ShimKind::Start => {
                self.start(&mut e)?;
            }
            ShimKind::Test(def) => self.run_test(&mut e, def)?,
            ShimKind::StringFormEnv { from, .. } => {
                let args = (2..=sig.params.len()).map(|k| e.argument(k)).collect();
                let env = e.deref(one);
                let field = e.field(env, 0);
                let held = e.hold(from, Rvalue::ClosureReborrow(field));
                e.return_call(Callee::ClosureLocal(held), args);
            }
            ShimKind::ImplicitCtor { .. } => {
                return internal(format!("{kind:?} is not made"));
            }
        }
        Ok(e.ret())
    }

    /// Calls `f` with `args`, all its parameters', and returns what it does. In the
    /// slot of a method with defaults the last is how many the caller supplied, and
    /// those it left out hold nothing: each number has a call of its own.
    fn adapter(&mut self, e: &mut Emit, f: FnRef, mut args: Vec<Operand>, ret: Ty) -> Res<()> {
        if !self.has_defaults(f) {
            return self.pass(e, f, args, ret);
        }
        if args.len() == self.decl_tys(f.def).0.len()
            && let Some(Operand::Copy(count) | Operand::Move(count)) = args.pop()
        {
            let params = &self.tcx.sig(f.def).params;
            let required = params.iter().take_while(|p| !p.has_default).count();
            let this = usize::from(self.tcx.takes_this(f.def));
            let (all, bool) = (params.len(), self.tcx.common().bool);
            for n in required..all {
                let is = e.binary(BinOp::Eq, Operand::Copy(count), self.supplied(e, n), bool);
                let other = e.when(is);
                let mut given = args.clone();
                given.drain(this + n..this + all);
                given.push(self.supplied(e, n));
                self.pass(e, f, given, ret)?;
                e.end(TerminatorKind::Return);
                e.go(other);
            }
        }
        args.push(self.all_supplied(e, f));
        self.pass(e, f, args, ret)
    }

    fn pass(&mut self, e: &mut Emit, f: FnRef, args: Vec<Operand>, ret: Ty) -> Res<()> {
        let made = self.call(e, f, args)?;
        if !matches!(self.tcx.kind(e.ty(made)), TyKind::Never) {
            let made = self.coerce(e, Operand::Move(made.into()), ret)?;
            e.put(Local::RETURN, made);
        }
        Ok(())
    }

    // -----------------------------------------------------------------------------
    // Dropping.

    fn drop_parts(&mut self, e: &mut Emit, ty: Ty, place: Place) -> Res<()> {
        let tcx = self.tcx;
        match tcx.kind(ty) {
            TyKind::Adt(adt, _) if tcx.adt(adt).is_class() => self.drop_class(e, ty, place)?,
            TyKind::Adt(adt, _) => {
                let def = tcx.adt(adt).as_enum().expect("an enum");
                let fields: Vec<usize> = def.variants.iter().map(|v| v.fields.len()).collect();
                e.cases(place, fields.len(), |e, v| {
                    for f in (0..fields[v]).rev() {
                        let p = e.payload(place, VariantIdx::new(v), f);
                        e.drop(p);
                    }
                    true
                });
            }
            TyKind::Nullable(_) => e.cases(place, 2, |e, v| {
                if v == VariantIdx::PRESENT.index() {
                    let p = e.payload(place, VariantIdx::PRESENT, 0);
                    e.drop(p);
                }
                true
            }),
            TyKind::Tuple(parts) => e.drop_fields(place, tcx.list(parts).len()),
            TyKind::Object(shape) => e.drop_fields(place, tcx.shape(shape).fields.len()),
            TyKind::Fixed(..) => e.drop_elements(place),
            TyKind::Array(elem) => {
                if tcx.needs_drop(elem) {
                    e.drop_elements(place);
                }
                let size = self.size_align(elem)?;
                self.free_buffer(e, LangItem::Array, place, size)?;
            }
            TyKind::Str => self.free_buffer(e, LangItem::Str, place, (1, 1))?,
            TyKind::Boxed(of) => self.drop_box(e, of, place)?,
            _ => {}
        }
        Ok(())
    }

    pub fn size_align(&mut self, ty: Ty) -> Res<(u64, u64)> {
        let shape = self.plain_shape(ty)?;
        let s = &self.shapes.shapes[shape];
        Ok((s.size, s.align))
    }

    /// Each class's part, the object's own first: its destructor, then its fields
    /// from the last (S:1034, D2). Before a base's destructor the object becomes
    /// one of the base's, so a method it calls is not one of a part already gone.
    fn drop_class(&mut self, e: &mut Emit, ty: Ty, place: Place) -> Res<()> {
        let tcx = self.tcx;
        for class in self.chain(ty) {
            let TyKind::Adt(adt, args) = tcx.kind(class) else {
                continue;
            };
            let def = tcx.adt(adt).as_class().expect("a class");
            if let Some(dtor) = def.dtor {
                if class != ty && self.has_table(class) {
                    e.push(StatementKind::SetTable { place, class });
                }
                let this = e.borrow(place, true);
                self.call(e, FnRef { def: dtor, args }, vec![this])?;
            }
            let own: Vec<FieldIdx> = def.own_fields().map(|(f, _)| f).collect();
            for f in own.into_iter().rev() {
                let p = e.field(place, f.index());
                e.drop(p);
            }
        }
        Ok(())
    }

    pub fn has_table(&self, class: Ty) -> bool {
        match self.tcx.kind(class) {
            TyKind::Adt(adt, _) => (self.tcx.adt(adt).as_class()).is_some_and(|c| c.hidden_table),
            _ => false,
        }
    }

    /// Frees the buffer of a `string` or `T[]` whose capacity is not 0.
    fn free_buffer(
        &mut self,
        e: &mut Emit,
        item: LangItem,
        place: Place,
        (size, align): (u64, u64),
    ) -> Res<()> {
        if size == 0 {
            return Ok(());
        }
        let c = self.tcx.common();
        let (usize, bool) = (c.usize, c.bool);
        let cap = e.field(place, self.lang_field(item, "cap")?);
        let cap = e.hold(usize, Rvalue::Use(Operand::Copy(cap)));
        let zero = e.int(0, usize);
        let some = e.binary(BinOp::Ne, Operand::Copy(cap.into()), zero, bool);
        let none = e.when(some);
        let step = e.int(size.into(), usize);
        let bytes = e.binary(BinOp::Mul, Operand::Copy(cap.into()), step, usize);
        let ptr = e.field(place, self.lang_field(item, "ptr")?);
        let align = e.int(align.into(), usize);
        self.free(e, Operand::Copy(ptr), Operand::Copy(bytes.into()), align)?;
        e.flow(none);
        Ok(())
    }

    /// Frees the block at the raw pointer `ptr`.
    fn free(&mut self, e: &mut Emit, ptr: Operand, size: Operand, align: Operand) -> Res<()> {
        let bytes = self.tcx.mk_raw(self.tcx.common().u8);
        let ptr = self.coerce(e, ptr, bytes)?;
        self.call_lang(e, LangItem::RtDealloc, None, &[], vec![ptr, size, align])?;
        Ok(())
    }

    /// The contents, then the block. An object that may be of a subclass, or behind
    /// an interface, says its size and its cleanup in its table, read before the
    /// cleanup runs (A:638).
    fn drop_box(&mut self, e: &mut Emit, of: Ty, place: Place) -> Res<()> {
        let tcx = self.tcx;
        let c = tcx.common();
        let (usize, u8, bool) = (c.usize, c.u8, c.bool);
        let is_iface = tcx.is_interface_ty(of);
        if !is_iface && !self.is_open(of) {
            let contents = e.deref(place);
            e.drop(contents);
            let (size, align) = self.size_align(of)?;
            if size > 0 {
                let ptr = e.field(place, 0);
                let (size, align) = (e.int(size.into(), usize), e.int(align.into(), usize));
                self.free(e, Operand::Copy(ptr), size, align)?;
            }
            return Ok(());
        }
        let bytes = tcx.mk_raw(u8);
        let words = e.address(place, tcx.mk_fixed(bytes, 2));
        let word = |e: &mut Emit, base: Local, n: u32, ty: Ty| {
            let p = e.proj(base, &[Proj::Deref, Proj::ConstIndex(n.into())]);
            e.hold(ty, Rvalue::Use(Operand::Copy(p)))
        };
        let object = word(e, words, 0, bytes);
        let head = match is_iface {
            true => word(e, words, 1, bytes),
            false => {
                let at = e.cast(
                    CastKind::RawToRaw,
                    object,
                    tcx.mk_raw(tcx.mk_fixed(bytes, 1)),
                );
                word(e, at, 0, bytes)
            }
        };
        let glue_ty = tcx.mk_fn_ptr(Abi::Enrang, FnPtrSig::new(&[bytes], c.void));
        let sizes = tcx.mk_raw(tcx.mk_fixed(usize, table::HEAD.into()));
        let sizes = e.cast(CastKind::RawToRaw, head, sizes);
        let codes = tcx.mk_raw(tcx.mk_fixed(glue_ty, table::HEAD.into()));
        let codes = e.cast(CastKind::RawToRaw, head, codes);
        let size = word(e, sizes, table::SIZE, usize);
        let align = word(e, sizes, table::ALIGN, usize);
        let glue = word(e, codes, table::DROP, glue_ty);
        let copy = |l: Local| Operand::Copy(l.into());
        e.call(Callee::FnPtr(copy(glue)), vec![copy(object)], c.void);
        let zero = e.int(0, usize);
        let some = e.binary(BinOp::Ne, copy(size), zero, bool);
        let none = e.when(some);
        self.free(e, copy(object), copy(size), copy(align))?;
        e.flow(none);
        Ok(())
    }

    // -----------------------------------------------------------------------------
    // Cloning, into `_0`.

    /// A clone of the value at `place`.
    fn cloned(&mut self, e: &mut Emit, place: Place) -> Res<Operand> {
        let ty = e.ty(place);
        if self.is_copy(ty) {
            return Ok(e.held(ty, Operand::Copy(place)));
        }
        let clone = self.lang(LangItem::Clone)?;
        let iface = self.tcx.adt_of(clone).expect("an interface");
        let def = self.tcx.adt(iface).own_methods()[0];
        let args = self.tcx.intern_list(&[ty]);
        let this = e.shared(place);
        Ok(Operand::Move(
            self.call(e, FnRef { def, args }, vec![this])?.into(),
        ))
    }

    fn clone_fields(&mut self, e: &mut Emit, place: Place, n: usize) -> Res<Vec<Operand>> {
        (0..n)
            .map(|f| {
                let p = e.field(place, f);
                self.cloned(e, p)
            })
            .collect()
    }

    fn clone_parts(&mut self, e: &mut Emit, ty: Ty, place: Place) -> Res<()> {
        let tcx = self.tcx;
        let out: Place = Local::RETURN.into();
        match tcx.kind(ty) {
            _ if self.is_copy(ty) => e.put(out, Operand::Copy(place)),
            TyKind::Tuple(parts) => {
                let ops = self.clone_fields(e, place, tcx.list(parts).len())?;
                e.set(out, Rvalue::Aggregate(AggregateKind::Tuple, ops));
            }
            TyKind::Object(shape) => {
                let ops = self.clone_fields(e, place, tcx.shape(shape).fields.len())?;
                e.set(out, Rvalue::Aggregate(AggregateKind::Object(shape), ops));
            }
            TyKind::Adt(adt, args) if tcx.adt(adt).is_class() => {
                let fields = tcx.adt(adt).as_class().expect("a class").fields.len();
                let ops = self.clone_fields(e, place, fields)?;
                let kind = AggregateKind::Adt {
                    adt,
                    variant: None,
                    args,
                };
                e.set(out, Rvalue::Aggregate(kind, ops));
            }
            TyKind::Adt(adt, args) => {
                let def = tcx.adt(adt).as_enum().expect("an enum");
                let fields: Vec<usize> = def.variants.iter().map(|v| v.fields.len()).collect();
                let mut failed = Ok(());
                e.cases(place, fields.len(), |e, v| {
                    let variant = VariantIdx::new(v);
                    let mut ops = Vec::new();
                    for f in 0..fields[v] {
                        let p = e.payload(place, variant, f);
                        match self.cloned(e, p) {
                            Ok(op) => ops.push(op),
                            Err(why) => failed = Err(why),
                        }
                    }
                    let kind = AggregateKind::Adt {
                        adt,
                        variant: Some(variant),
                        args,
                    };
                    e.set(out, Rvalue::Aggregate(kind, ops));
                    true
                });
                failed?;
            }
            TyKind::Fixed(..) => {
                let mut failed = Ok(());
                e.elements(place, false, |e, i| {
                    let (from, to) = (
                        e.proj(place, &[Proj::Index(i)]),
                        e.proj(out, &[Proj::Index(i)]),
                    );
                    match self.cloned(e, from) {
                        Ok(op) => e.put(to, op),
                        Err(why) => failed = Err(why),
                    }
                });
                failed?;
            }
            _ => return internal(format!("no clone of `{}`", tcx.ty_string(ty))),
        }
        Ok(())
    }

    // -----------------------------------------------------------------------------
    // Comparing: goes on where equal, to `differ` where not; `deep`, as a test does,
    // with no type's own say (S:1748).

    pub fn equal(
        &mut self,
        e: &mut Emit,
        a: Place,
        b: Place,
        differ: BlockId,
        deep: bool,
    ) -> Res<()> {
        let ty = e.ty(a);
        let bool = self.tcx.common().bool;
        let same = match self.tcx.kind(ty) {
            kind if deep
                && !matches!(
                    kind,
                    TyKind::Bool
                        | TyKind::Int(_)
                        | TyKind::Raw(_)
                        | TyKind::FnPtr(..)
                        | TyKind::Str
                        | TyKind::Void
                        | TyKind::Never
                ) =>
            {
                return self.equal_deep(e, a, b, differ);
            }
            TyKind::Bool
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Raw(_)
            | TyKind::FnPtr(..) => e.binary(BinOp::Eq, Operand::Copy(a), Operand::Copy(b), bool),
            TyKind::Void | TyKind::Never => return Ok(()),
            _ => {
                let eq = self.lang(LangItem::Eq)?;
                let iface = self.tcx.adt_of(eq).expect("an interface");
                let def = self.tcx.adt(iface).own_methods()[0];
                let args = self.tcx.intern_list(&[ty]);
                let (a, b) = (e.shared(a), e.shared(b));
                self.call(e, FnRef { def, args }, vec![a, b])?
            }
        };
        e.unless(same, differ);
        Ok(())
    }

    pub fn equal_parts(
        &mut self,
        e: &mut Emit,
        ty: Ty,
        a: Place,
        b: Place,
        differ: BlockId,
        deep: bool,
    ) -> Res<()> {
        let tcx = self.tcx;
        let bool = tcx.common().bool;
        let fields = match tcx.kind(ty) {
            TyKind::Tuple(parts) => tcx.list(parts).len(),
            TyKind::Object(shape) => tcx.shape(shape).fields.len(),
            TyKind::Adt(adt, _) if tcx.adt(adt).is_class() => {
                tcx.adt(adt).as_class().expect("a class").fields.len()
            }
            TyKind::Ref(_) | TyKind::Boxed(_) => {
                let (a, b) = (e.deref(a), e.deref(b));
                return self.equal(e, a, b, differ, deep);
            }
            TyKind::Fixed(..) | TyKind::Array(_) | TyKind::Slice(_) => {
                let isize = tcx.common().isize;
                let (x, y) = (e.hold(isize, Rvalue::Len(a)), e.hold(isize, Rvalue::Len(b)));
                let same = e.binary(
                    BinOp::Eq,
                    Operand::Copy(x.into()),
                    Operand::Copy(y.into()),
                    bool,
                );
                e.unless(same, differ);
                let mut done = Ok(());
                e.elements(a, false, |e, i| {
                    let x = e.proj(a, &[Proj::Index(i)]);
                    let y = e.proj(b, &[Proj::Index(i)]);
                    done = self.equal(e, x, y, differ, deep);
                });
                return done;
            }
            TyKind::Adt(..) | TyKind::Nullable(_) => {
                let counts: Vec<usize> = match tcx.kind(ty) {
                    TyKind::Adt(adt, _) => {
                        let def = tcx.adt(adt).as_enum().expect("an enum");
                        def.variants.iter().map(|v| v.fields.len()).collect()
                    }
                    _ => vec![0, 1],
                };
                let tag = tcx.common().u32;
                let (x, y) = (
                    e.hold(tag, Rvalue::Discriminant(a)),
                    e.hold(tag, Rvalue::Discriminant(b)),
                );
                let same = e.binary(
                    BinOp::Eq,
                    Operand::Copy(x.into()),
                    Operand::Copy(y.into()),
                    bool,
                );
                e.unless(same, differ);
                let mut done = Ok(());
                e.cases(a, counts.len(), |e, v| {
                    for f in 0..counts[v] {
                        let x = e.payload(a, VariantIdx::new(v), f);
                        let y = e.payload(b, VariantIdx::new(v), f);
                        if let Err(why) = self.equal(e, x, y, differ, deep) {
                            done = Err(why);
                        }
                    }
                    true
                });
                return done;
            }
            // Asked for only through an interface's table, `void` by `==` too.
            TyKind::Str | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Void => {
                return self.equal(e, a, b, differ, deep);
            }
            _ => return internal(format!("no equality of `{}`", tcx.ty_string(ty))),
        };
        for f in 0..fields {
            let (x, y) = (e.field(a, f), e.field(b, f));
            let (x, y) = (e.unpacked(x), e.unpacked(y));
            self.equal(e, x, y, differ, deep)?;
        }
        Ok(())
    }

    // -----------------------------------------------------------------------------
    // Where a program starts ([D33]).

    /// Runs the entry and maps what it returns to a status.
    fn start(&mut self, e: &mut Emit) -> Res<()> {
        let tcx = self.tcx;
        let status = tcx.common().i32;
        let owner = match self.statics.entry {
            Entry::Statements(m) => BodyOwner::Statements(m),
            Entry::Main(d) | Entry::EntryFn(d) => BodyOwner::Fn(d),
            Entry::None => return self.start_test(e),
        };
        let id = self.instance(plain(tcx, owner))?;
        let sig = self.sig(id);
        let mut args = Vec::new();
        // The statements own what they see as `args`.
        if let Entry::Statements(_) = self.statics.entry
            && reads_args(&*self.generic(owner)?)
        {
            let list = self.call_lang(e, LangItem::OsArgs, None, &[], vec![])?;
            args.push(Operand::Move(list.into()));
        }
        let made = e.call(Callee::Inst(id), args, sig.ret);
        let out = Local::RETURN;
        if sig.ret == status {
            e.put(out, Operand::Copy(made.into()));
        } else if let TyKind::Adt(..) = tcx.kind(sig.ret) {
            let mut done = Ok(());
            e.cases(made.into(), 2, |e, v| {
                let failed = v == VariantIdx::ERR.index();
                if failed {
                    let error = e.payload(made, VariantIdx::ERR, 0);
                    let args = vec![e.text("error: "), e.shared(error)];
                    done = self.log(e, 2, &[2], args);
                }
                let status = e.int(i128::from(failed), status);
                e.put(out, status);
                true
            });
            done?;
            e.drop(made.into());
        } else {
            let zero = e.int(0, status);
            e.put(out, zero);
        }
        Ok(())
    }
    /// A program of tests runs the one, and the case of it, that its runner names.
    fn start_test(&mut self, e: &mut Emit) -> Res<()> {
        let c = self.tcx.common();
        let (bool, isize) = (c.bool, c.isize);
        let [test, case] = {
            let mut pick = |which| {
                let which = e.int(which, isize);
                self.call_lang(e, LangItem::OsTestPick, None, &[], vec![which])
            };
            [pick(0)?, pick(1)?]
        };
        for i in 0..self.out.tests.len() {
            let is = e.int(i as i128, isize);
            let is = e.binary(BinOp::Eq, Operand::Copy(test.into()), is, bool);
            let other = e.when(is);
            let run = Callee::Inst(self.out.tests[i].run);
            e.return_call(run, vec![Operand::Copy(case.into())]);
            e.end(TerminatorKind::Return);
            e.go(other);
        }
        let none = e.int(1, c.i32);
        e.put(Local::RETURN, none);
        Ok(())
    }
}

impl Emit<'_> {
    /// Drops the value at `p`, if its type needs it.
    pub fn drop(&mut self, p: Place) {
        if self.tcx.needs_drop(self.ty(p)) {
            self.push(StatementKind::DropGlue(p));
        }
    }

    fn drop_fields(&mut self, place: Place, n: usize) {
        for f in (0..n).rev() {
            let p = self.field(place, f);
            self.drop(p);
        }
    }

    fn drop_elements(&mut self, place: Place) {
        self.elements(place, true, |e, i| {
            let p = e.proj(place, &[Proj::Index(i)]);
            e.drop(p);
        });
    }

    /// `value` in a temporary, to be moved into a call or an aggregate.
    pub fn held(&mut self, ty: Ty, value: Operand) -> Operand {
        Operand::Move(self.hold(ty, Rvalue::Use(value)).into())
    }

    /// Argument `k` of this shim, passed on.
    pub fn argument(&mut self, k: usize) -> Operand {
        let l = Local::new(k);
        let ty = self.ty(l);
        let copy = self.tcx.is_copy(ty, &enrang_hir::ParamEnv::empty());
        match copy {
            true => Operand::Copy(l.into()),
            false => Operand::Move(l.into()),
        }
    }

    /// Goes to `differ` unless `same`.
    pub fn unless(&mut self, same: Local, differ: BlockId) {
        let next = self.block();
        self.end(TerminatorKind::Switch {
            value: Operand::Copy(same.into()),
            arms: vec![(0, differ)],
            otherwise: Some(next),
        });
        self.go(next);
    }

    /// Returns what `callee` does.
    fn return_call(&mut self, callee: Callee, args: Vec<Operand>) {
        match self.tcx.kind(self.ty(Local::RETURN)) {
            TyKind::Never => {
                self.call_never(callee, args);
                let after = self.block();
                self.go(after);
            }
            _ => self.call_into(callee, args, Local::RETURN),
        }
    }
}
