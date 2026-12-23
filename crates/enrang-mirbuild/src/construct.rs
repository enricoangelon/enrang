//! Construction (A:939, SPEC 4.3; M3 plan c.10): `new` into its destination
//! (`SetTable`, the values, `&dest [auto-borrow]` last, the constructor), named
//! forms (`NamedFill`, D20), and a body's prologue: `MoveThis` (A:943), a
//! constructor's field initialisers and type defaults, behind `overridden(f)`, then
//! parameter defaults (A:937).

use enrang_hir::{self as hir, ConstValue, DefKind, ExprKind as K, Receiver, TyKind};
use enrang_mir::{
    BorrowOrigin, Callee, ClassHolder, ClassOp, ConvKind, Local, Operand, Place, Proj, Rvalue,
    StatementKind, TerminatorKind,
};

use crate::builder::Builder;

impl<'a> Builder<'a> {
    /// Lowers a `new` or named form into `dest`; false when `e` is neither.
    pub(crate) fn lower_new(&mut self, e: &hir::Expr, dest: Place) -> bool {
        let tcx = self.cx.tcx;
        let span = e.span;
        let class = e.ty;
        // `new Box<I>(v)` boxes `v` as what it is, then converts (C22).
        if let (K::New { ctor, values, .. }, TyKind::Boxed(held)) = (&e.kind, tcx.kind(class))
            && let [v] = values.as_slice()
            && tcx.is_interface_ty(held)
        {
            let (value, own) = self.adjusted_through(v, None);
            let op = self.use_val(value, own, v.span);
            let boxed: Place = self.new_temp(tcx.mk_box(own), span).into();
            let this = self.new_temp(tcx.mk_ref(self.place_ty(boxed)), span);
            let borrow = Rvalue::Ref {
                place: boxed,
                origin: BorrowOrigin::AutoBorrow,
                excl: false,
            };
            self.assign(this.into(), borrow, span);
            let callee = Callee::Fn(hir::FnRef {
                def: *ctor,
                args: tcx.intern_list(&[own]),
            });
            let d = self.new_temp(tcx.common().void, span);
            let ops = vec![Operand::Move(this.into()), op];
            self.call(callee, ops, d.into(), span);
            let made = Rvalue::Convert(ConvKind::BoxToInterface, Operand::Move(boxed));
            self.assign(dest, made, span);
            return true;
        }
        let fresh = dest.is_local()
            && self.place_ty(dest) == class
            && self.body.locals[dest.local].kind != enrang_mir::LocalKind::Arg;
        let target: Place = match fresh {
            true => dest,
            false => self.new_temp(class, span).into(),
        };
        let void = tcx.common().void;
        match &e.kind {
            K::New { ctor, args, values } => {
                let is_ctor = tcx.def(*ctor).kind == DefKind::Ctor;
                if self.hidden_table(class) {
                    let st = StatementKind::SetTable {
                        place: target,
                        class,
                    };
                    self.push(st, span);
                }
                let f = hir::FnRef {
                    def: *ctor,
                    args: *args,
                };
                let params = if is_ctor {
                    self.params_of(f)
                } else {
                    Vec::new()
                };
                let mut ops = self.operands(values.iter().zip(params.iter().map(|&t| Some(t))));
                if is_ctor && tcx.sig(*ctor).params.iter().any(|p| p.has_default) {
                    let isize = tcx.common().isize;
                    let n = ConstValue::Int(values.len() as u128, isize);
                    ops.push(Operand::constant(n, isize));
                }
                let this = match is_ctor {
                    true => {
                        let base = tcx.def(*ctor).parent.and_then(|p| tcx.adt_of(p));
                        let own = match tcx.kind(class) {
                            TyKind::Adt(adt, _) => base == Some(adt),
                            _ => true,
                        };
                        // An inherited constructor: the subclass's synthesised one
                        // first (A:939).
                        if !own {
                            self.synthesised_ctor(target, class, span);
                        }
                        let r = self.new_temp(tcx.mk_ref(class), span);
                        let rv = Rvalue::Ref {
                            place: target,
                            origin: BorrowOrigin::AutoBorrow,
                            excl: false,
                        };
                        self.assign(r.into(), rv, span);
                        let want = self.this_ty(f);
                        let op = Operand::Move(r.into());
                        match own {
                            true => op,
                            false => {
                                let u = self.new_temp(want, span);
                                let up = Rvalue::Convert(ConvKind::Upcast, op);
                                self.assign(u.into(), up, span);
                                Operand::Move(u.into())
                            }
                        }
                    }
                    false => {
                        let a = self.new_temp(tcx.mk_raw(class), span);
                        self.assign(a.into(), Rvalue::AddrOf(target), span);
                        Operand::Move(a.into())
                    }
                };
                let callee = match is_ctor {
                    true => Callee::Fn(f),
                    false => Callee::ImplicitCtor { class },
                };
                ops.insert(0, this);
                let d = self.new_temp(void, span);
                self.call(callee, ops, d.into(), span);
            }
            K::NewNamed {
                adt,
                args,
                fields,
                default_from,
            } => {
                let tys: Vec<_> = fields
                    .iter()
                    .map(|(f, _)| tcx.field_ty(*adt, None, *f, *args))
                    .collect();
                let mut ops = Vec::new();
                for (op, ty) in self
                    .operands(
                        fields
                            .iter()
                            .map(|(_, x)| x)
                            .zip(tys.iter().map(|&t| Some(t))),
                    )
                    .into_iter()
                    .zip(tys)
                {
                    ops.push(self.materialize(op, ty, span));
                }
                let a = self.new_temp(tcx.mk_raw(class), span);
                self.assign(a.into(), Rvalue::AddrOf(target), span);
                let callee = Callee::NamedFill {
                    class,
                    left_out: default_from.clone(),
                };
                let d = self.new_temp(void, span);
                self.call(callee, vec![Operand::Move(a.into())], d.into(), span);
                for ((f, _), op) in fields.iter().zip(ops) {
                    let place = self.body.project(target, Proj::Field(*f));
                    self.assign(place, Rvalue::Use(op), span);
                }
            }
            _ => return false,
        }
        // Built in place, the temporary gets its value when its construction
        // finishes, after its arguments' temporaries, so it ends before them (D2).
        self.created(target);
        if !fresh {
            self.assign(dest, Rvalue::Use(Operand::Move(target)), span);
        }
        true
    }

    /// Whether `class` has a hidden method-table pointer.
    fn hidden_table(&self, class: hir::Ty) -> bool {
        let tcx = self.cx.tcx;
        match tcx.kind(class) {
            TyKind::Adt(adt, _) => tcx.adt(adt).as_class().is_some_and(|c| c.hidden_table),
            _ => false,
        }
    }

    /// The prologue, before the written body (A:939, A:943, A:937).
    pub(crate) fn prologue(&mut self) {
        let tcx = self.cx.tcx;
        let hir::BodyOwner::Fn(def) = self.hir.owner else {
            return;
        };
        let data = tcx.def(def);
        let class = data.parent.and_then(|p| tcx.adt_of(p));
        let span = self.hir.span;
        let this = Place::local(Local(1));
        if tcx
            .sig_opt(def)
            .is_some_and(|s| s.receiver == Some(Receiver::Move))
            && let Some(name) = data.name()
        {
            let obj = self.body.project(this, Proj::Deref);
            if self.cx.tcx.may_be_subclass(self.place_ty(obj)) {
                let st = StatementKind::CheckClass {
                    place: obj,
                    op: ClassOp::MoveThis(name),
                    via: ClassHolder::Ref,
                };
                self.push(st, span);
            }
        }
        if data.kind == DefKind::Ctor
            && let Some(adt) = class
        {
            let obj = self.body.project(this, Proj::Deref);
            self.own_defaults(obj, adt, span);
        }
        self.param_defaults();
    }

    /// Stores the defaults that class `adt` declares (A:939), which its constructor
    /// does before its parameters' defaults: those of its own fields and of the ones
    /// it overrides, in declaration order, an initialiser or a type default each.
    pub(crate) fn own_defaults(&mut self, obj: Place, adt: hir::AdtId, span: enrang_base::Span) {
        let tcx = self.cx.tcx;
        let Some(c) = tcx.adt(adt).as_class() else {
            return;
        };
        let program: &'a hir::CheckedProgram = self.cx.program;
        let inits = program.field_inits.get(&adt);
        let mut fields: Vec<hir::FieldIdx> = c.own_fields().map(|(f, _)| f).collect();
        fields.extend(c.overrides.iter().copied());
        fields.sort();
        let args = tcx.identity_args(tcx.adt(adt).generics);
        let body = inits.map(|i| self.enter_inits(&i.body));
        for f in fields {
            let init = inits.and_then(|i| i.values().find(|(g, _)| *g == f));
            let ty = tcx.field_ty(adt, None, f, args);
            if init.is_some() || tcx.has_type_default(ty) {
                self.store_default(obj, f, ty, init.map(|(_, e)| e), span);
            }
        }
        if let Some(body) = body {
            self.leave_inits(body);
        }
    }

    /// Field `f` of `obj`, of type `ty`, set to `init` or its type default (A:939): a
    /// `FieldInit` entered through a switch on `Overridden(f)`.
    fn store_default(
        &mut self,
        obj: Place,
        f: hir::FieldIdx,
        ty: hir::Ty,
        init: Option<&hir::Expr>,
        span: enrang_base::Span,
    ) {
        let field = self.body.project(obj, Proj::Field(f));
        let (join, init_bb) = (self.new_block(), self.new_block());
        let test = Operand::constant(ConstValue::Overridden(f), self.cx.tcx.common().bool);
        self.terminate(
            TerminatorKind::Switch {
                value: test,
                arms: vec![(0, init_bb)],
                otherwise: Some(join),
            },
            span,
        );
        self.switch_to(init_bb);
        let written = init.map_or(span, |e| e.span);
        self.in_temps(written, |b| {
            let op = match init {
                Some(e) => b.operand_at(e, Some(ty)),
                None => b.default_op(ty, span).expect("a type default"),
            };
            b.push(StatementKind::FieldInit { field, value: op }, written);
        });
        self.goto(join, span);
        self.switch_to(join);
    }

    /// Runs the synthesised constructor of `class`, which declares none, on `obj`: a
    /// call, so that a class's initialisers stay in the module that declares it.
    pub(crate) fn synthesised_ctor(&mut self, obj: Place, class: hir::Ty, span: enrang_base::Span) {
        let tcx = self.cx.tcx;
        let ptr = self.new_temp(tcx.mk_raw(self.place_ty(obj)), span);
        self.assign(ptr.into(), Rvalue::AddrOf(obj), span);
        let done = self.new_temp(tcx.common().void, span);
        let callee = Callee::ImplicitCtor { class };
        self.call(callee, vec![Operand::Move(ptr.into())], done.into(), span);
    }

    /// Parameter defaults in parameter order (A:937): `p = d` when the call
    /// supplied fewer than `k + 1` parameters.
    fn param_defaults(&mut self) {
        let tcx = self.cx.tcx;
        let Some(count) = self.body.meta.defaults_count else {
            return;
        };
        let declared: Vec<hir::LocalId> = self
            .hir
            .params
            .iter()
            .copied()
            .filter(|&p| self.hir.locals[p].kind != hir::LocalKind::This)
            .collect();
        for (p, d) in &self.hir.param_defaults {
            let k = declared.iter().position(|q| q == p).unwrap_or(0);
            let isize = tcx.common().isize;
            let bool_ty = tcx.common().bool;
            let c = self.new_temp(bool_ty, d.span);
            let limit = Operand::constant(ConstValue::Int(k as u128 + 1, isize), isize);
            let lt = Rvalue::Binary(enrang_mir::BinOp::Lt, Operand::Copy(count.into()), limit);
            self.assign(c.into(), lt, d.span);
            let (set, join) = (self.new_block(), self.new_block());
            self.switch_bool(Operand::Move(c.into()), set, join, d.span);
            self.switch_to(set);
            let l = self.local(*p);
            self.in_temps(d.span, |b| b.lower_into(d, l.into()));
            self.goto(join, d.span);
            self.switch_to(join);
        }
    }
}
