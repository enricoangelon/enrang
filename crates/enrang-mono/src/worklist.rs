//! The worklist (ARCHITECTURE 2.6, A:586-642; M4 plan b.3): from the roots, each
//! function at each set of type arguments, once, until nothing new is reached and
//! the method tables name nothing new either.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

use enrang_base::{IdVec, Idx, SourceMap, Span};
use enrang_diag::{Code, DiagCtx, Diagnostic};
use enrang_hir::{
    self as hir, CheckedProgram, Contract, DefId, DefKind, Entry, FnRef, LangItem, Perm, Receiver,
    ResultPerm, RetSources, Tcx, TestItemKind, TestMode, Ty, TyKind, TyList, perm_slots,
};
use enrang_layout::{FRAME_MAX, Frame, LayoutError, StrForm, str_forms, str_slots};
use enrang_mir::{
    Body, BodyOwner, Callee, ForeignRef, InstanceId, Local, LocalKind, Operand, Rule, ShimKind,
    StatementKind, UnsafeKind, UnsafeRegion, VerifyError, verify,
};
use enrang_target::{AsmAttrs, OsLayer};

use crate::emit::Emit;
use crate::program::{Forms, Instance, MonoBody, MonoProgram, Reach, ShapeId, SigForms, TestEntry};
use crate::shape::{ShapeTable, sig_hash};
use crate::statics::Statics;
use crate::strform::Typed;
use crate::subst::Subst;
use crate::tables::Tables;

/// Where mono gets what phase 3 made: each body, its drops elaborated, and each
/// contract.
pub trait BodyProvider {
    /// The generic body of `owner`; `None` for a function that has none.
    fn body(&mut self, owner: BodyOwner) -> Result<Option<Arc<Body>>, String>;
    fn contract(&self, def: DefId) -> Arc<Contract>;
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MonoError {
    /// Reported to the `DiagCtx`.
    Aborted,
    /// A bug of the compiler or its library.
    Internal(String),
    /// The program is right, and needs what this compiler can't do yet.
    Later(Span, String),
}

pub type Res<T> = Result<T, MonoError>;

pub fn internal<T>(text: impl Into<String>) -> Res<T> {
    Err(MonoError::Internal(text.into()))
}

/// What a program is built for.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Root {
    /// The `Start` shim, which runs the entry and maps its result to a status.
    Start(Entry),
    /// Every test, in order; top-level statements never run (S:1736).
    Tests,
    /// One body as it is, as a `.mir` fixture's.
    Body(BodyOwner),
    /// Every function of the program's own modules that has no type parameter, to
    /// see that each can be made. Nothing runs.
    All,
}

/// A concrete signature: the type and the `&string` forms of each argument, `this`,
/// the hidden ones and the supplied count included, and of the result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub forms: SigForms,
    pub takes_this: bool,
}

impl Sig {
    /// A signature whose parameters and result hold no `&string`, or only parts.
    pub fn plain(tcx: &Tcx, params: Vec<Ty>, ret: Ty) -> Sig {
        let forms = SigForms {
            params: (params.iter())
                .map(|&t| str_forms(tcx, t, StrForm::Part))
                .collect(),
            ret: str_forms(tcx, ret, StrForm::Part),
        };
        Sig::with(params, ret, forms)
    }

    pub fn with(params: Vec<Ty>, ret: Ty, forms: SigForms) -> Sig {
        Sig {
            params,
            ret,
            forms,
            takes_this: false,
        }
    }
}

pub struct Mono<'a> {
    pub tcx: &'a Tcx,
    pub program: &'a CheckedProgram,
    pub provider: &'a mut dyn BodyProvider,
    pub dcx: &'a mut DiagCtx,
    pub out: MonoProgram,
    pub shapes: ShapeTable,
    pub tables: Tables,
    pub statics: Statics,
    /// The row of `out.shown` for each type.
    pub shown: BTreeMap<Ty, u32>,
    ids: BTreeMap<Instance, InstanceId>,
    sigs: IdVec<InstanceId, Rc<Sig>>,
    bodies: Vec<Option<MonoBody>>,
    queue: VecDeque<InstanceId>,
    /// The instance being made, and where in it.
    cur: Option<InstanceId>,
    pub span: Span,
}

/// The concrete program `root` reaches.
pub fn monomorphise(
    tcx: &Tcx,
    program: &CheckedProgram,
    provider: &mut dyn BodyProvider,
    root: Root,
    map: Arc<SourceMap>,
    dcx: &mut DiagCtx,
) -> Res<MonoProgram> {
    let mut m = Mono {
        tcx,
        program,
        provider,
        dcx,
        out: MonoProgram::new(tcx.target_arc(), map),
        shapes: ShapeTable::default(),
        tables: Tables::default(),
        statics: Statics::default(),
        shown: BTreeMap::new(),
        ids: BTreeMap::new(),
        sigs: IdVec::new(),
        bodies: Vec::new(),
        queue: VecDeque::new(),
        cur: None,
        span: Span::DUMMY,
    };
    m.roots(root)?;
    if tcx.target().os != OsLayer::Vm && root != Root::All {
        m.helpers()?;
    }
    loop {
        while let Some(id) = m.queue.pop_front() {
            m.process(id).map_err(|e| match e {
                MonoError::Internal(text) => {
                    let owner = m.owner_text(m.out.instances[id].owner);
                    MonoError::Internal(format!("{text}, in {owner}"))
                }
                e => e,
            })?;
        }
        if !m.settle()? && m.queue.is_empty() {
            break;
        }
    }
    m.fill_tables()?;
    m.check_reach()?;
    m.out.host_names = (tcx.host_call_names().iter())
        .map(|n| n.to_string())
        .collect();
    m.out.shapes = m.shapes.shapes;
    m.out.bodies = (m.bodies.into_iter())
        .map(|b| b.expect("every instance was made"))
        .collect();
    Ok(m.out)
}

impl Mono<'_> {
    fn roots(&mut self, root: Root) -> Res<()> {
        match root {
            Root::Start(entry) => {
                let kind = BodyOwner::Shim(ShimKind::Start);
                self.statics.entry = entry;
                self.out.entry = Some(self.instance(plain(self.tcx, kind))?);
            }
            Root::Body(owner) => {
                self.out.entry = Some(self.instance(plain(self.tcx, owner))?);
            }
            Root::All => {
                for (def, data) in self.tcx.defs() {
                    let Some(sig) = self.tcx.sig_opt(def) else {
                        continue;
                    };
                    let of_iface = (data.parent.and_then(|p| self.tcx.adt_of(p)))
                        .is_some_and(|adt| self.tcx.adt(adt).is_interface());
                    if data.path.module.is_library()
                        || of_iface
                        || !self.tcx.all_params(sig.generics).is_empty()
                        || self
                            .provider
                            .body(BodyOwner::Fn(def))
                            .map_err(MonoError::Internal)?
                            .is_none()
                    {
                        continue;
                    }
                    self.span = data.span;
                    self.func(def, self.tcx.empty_list())?;
                }
            }
            Root::Tests => {
                for (item, t) in self.program.tests.iter().enumerate() {
                    let TestItemKind::Test { mode, cases, .. } = &t.kind else {
                        continue;
                    };
                    if let Some(TestMode::Todo) = mode {
                        continue;
                    }
                    self.span = t.span;
                    let run = self.shim(ShimKind::Test(t.def))?;
                    self.out.tests.push(TestEntry {
                        item,
                        run,
                        each: cases.is_some(),
                        native: None,
                        safe: true,
                    });
                }
            }
        }
        Ok(())
    }

    /// The id of an instance, queued when it is new.
    pub fn instance(&mut self, inst: Instance) -> Res<InstanceId> {
        if let Some(&id) = self.ids.get(&inst) {
            self.edge(id);
            return Ok(id);
        }
        self.check_depth(&inst)?;
        let sig = Rc::new(self.sig_of(&inst)?);
        let id = self.out.instances.push(inst.clone());
        self.out.names.push(self.frame_name(inst.owner));
        self.out.labels.push(self.label(&inst));
        self.out.reach.push(Reach {
            span: self.span,
            parent: self.cur,
        });
        self.sigs.push(sig);
        self.bodies.push(None);
        self.out.calls.push(BTreeSet::new());
        self.edge(id);
        self.ids.insert(inst, id);
        self.queue.push_back(id);
        Ok(id)
    }

    fn edge(&mut self, to: InstanceId) {
        if let Some(from) = self.cur {
            self.out.calls[from].insert(to);
        }
    }

    pub fn made_body(&self, id: InstanceId) -> Option<&MonoBody> {
        self.bodies[id.0 as usize].as_ref()
    }

    /// What is asked for next is reached from `site`.
    pub fn at(&mut self, site: Reach) {
        self.span = site.span;
        self.cur = site.parent;
    }

    /// Where what is asked for now is reached from.
    pub fn site(&self) -> Reach {
        Reach {
            span: self.span,
            parent: self.cur,
        }
    }

    /// The owner of the instance being made.
    pub fn owner_here(&self) -> Option<BodyOwner> {
        self.cur.map(|id| self.out.instances[id].owner)
    }

    /// What machine code calls and no body does; the code generator leaves out what
    /// is not called after all.
    fn helpers(&mut self) -> Res<()> {
        for &item in LangItem::HELPERS {
            // A program for no system starts elsewhere.
            if let Some(def) = self.tcx.lang_opt(item) {
                let id = self.func(def, self.tcx.empty_list())?;
                self.out.helpers.insert(item, id);
            }
        }
        Ok(())
    }

    /// The instance of a function at concrete type arguments.
    pub fn func(&mut self, def: DefId, args: TyList) -> Res<InstanceId> {
        if self.tcx.lang_opt(LangItem::Start) == Some(def) {
            return self.shim(ShimKind::Start);
        }
        self.instance(Instance {
            args,
            ..plain(self.tcx, BodyOwner::Fn(def))
        })
    }

    pub fn shim(&mut self, kind: ShimKind) -> Res<InstanceId> {
        self.instance(plain(self.tcx, BodyOwner::Shim(kind)))
    }

    pub fn sig(&self, id: InstanceId) -> Rc<Sig> {
        Rc::clone(&self.sigs[id])
    }

    /// A chain of one function at ever new type arguments never ends: EN0414 past
    /// 64 of them (A:593).
    fn check_depth(&mut self, inst: &Instance) -> Res<()> {
        if inst.args == self.tcx.empty_list() {
            return Ok(());
        }
        let mut copies = Vec::new();
        let mut at = self.cur;
        while let Some(id) = at {
            let i = &self.out.instances[id];
            if i.owner == inst.owner {
                copies.push(i.args);
            }
            at = self.out.reach[id].parent;
        }
        if copies.len() <= 64 {
            return Ok(());
        }
        let name = self.frame_name(inst.owner).unwrap_or_default();
        let text = format!("`{name}` calls itself with ever larger types");
        let first = copies.iter().rev().take(3).map(|args| {
            let tys: Vec<String> = (self.tcx.list(*args).iter())
                .map(|t| self.tcx.ty_string(*t))
                .collect();
            format!("`{}`", tys.join(", "))
        });
        let chain = format!(
            "it is copied for {}, and so on: one copy for each set of type arguments, at most 64 deep",
            first.collect::<Vec<_>>().join(", then "),
        );
        let d = Diagnostic::new(Code::EN0414, text, self.span, "each call needs a new copy");
        let d = d.note(chain);
        self.dcx.emit(d);
        Err(MonoError::Aborted)
    }

    // -----------------------------------------------------------------------------
    // Signatures.

    pub fn sig_of(&mut self, inst: &Instance) -> Res<Sig> {
        match inst.owner {
            BodyOwner::Fn(def) => Ok(self.decl_sig(FnRef {
                def,
                args: inst.args,
            })),
            BodyOwner::Shim(kind) => self.shim_sig(inst, kind),
            owner => {
                let body = self.generic(owner)?;
                let subst = self.subst_of(inst);
                let ty = |l| subst.ty(self.tcx, body.locals[l].ty);
                let params = body.args().map(ty).collect();
                let mut sig = Sig::plain(self.tcx, params, subst.ty(self.tcx, body.ret_ty()));
                if let Some(forms) = &inst.forms {
                    sig.forms = forms.clone();
                }
                Ok(sig)
            }
        }
    }

    /// The types of every argument of `def` and its result, generic.
    pub fn decl_tys(&self, def: DefId) -> (Vec<Ty>, Ty) {
        let tcx = self.tcx;
        let sig = tcx.sig(def);
        let mut params = Vec::new();
        if tcx.takes_this(def) {
            params.push(enrang_mir::this_ty(tcx, def));
        }
        params.extend(sig.params.iter().map(|p| p.ty));
        for v in self.program.hidden_args.get(&def).into_iter().flatten() {
            let ty = self.program.top_vars[v.0 as usize].ty;
            params.push(match hir::is_ref_arg(tcx, ty) {
                true => ty,
                false => tcx.mk_ref(ty),
            });
        }
        if sig.params.iter().any(|p| p.has_default) {
            params.push(tcx.common().isize);
        }
        (params, sig.ret)
    }

    /// The signature of `f`, its forms from its contract (b.7): a `&string` is whole
    /// where it is written through or kept in a field that is, and either where it may
    /// come back in a writable result, which is either itself.
    pub fn decl_sig(&self, f: FnRef) -> Sig {
        let tcx = self.tcx;
        let (generic, ret) = self.decl_tys(f.def);
        let subst = self.fn_subst(f);
        let c = self.provider.contract(f.def);
        let slots = perm_slots(tcx, &generic);
        let writable = c.result == ResultPerm::Writable;
        let class_of = |t: Ty| match tcx.kind(t) {
            TyKind::Ref(t) => tcx.kind(t),
            k => k,
        };
        let mut sig = Sig::plain(tcx, Vec::new(), subst.ty(tcx, ret));
        for (i, &g) in generic.iter().enumerate() {
            let t = subst.ty(tcx, g);
            let source =
                writable && matches!(&c.sources, RetSources::Params(v) if v.contains(&(i as u32)));
            let kept = c.stores.iter().any(|s| {
                s.from as usize == i
                    && matches!(generic.get(s.into as usize).map(|&t| class_of(t)),
                        Some(TyKind::Adt(adt, _)) if tcx.class_contract_memo(adt)
                            .is_some_and(|c| c.writes_through_fields))
            });
            let perm = |path: &[u32]| {
                let k = slots.iter().position(|(j, p)| *j == i && p == path);
                k.and_then(|k| c.perms.get(k)).copied()
            };
            let writes = |path: &[u32]| perm(path).is_some_and(|p| p != Perm::Read);
            let mut forms = Vec::new();
            forms_of(tcx, g, t, &mut Vec::new(), &mut |path| {
                forms.push(match path {
                    Some(path) if writes(path) || kept => StrForm::Whole,
                    Some(_) if !source => StrForm::Part,
                    _ => StrForm::Either,
                });
            });
            sig.params.push(t);
            sig.forms.params.push(forms);
        }
        let mut forms = Vec::new();
        forms_of(tcx, ret, sig.ret, &mut Vec::new(), &mut |path| {
            forms.push(match path {
                Some(_) if !writable => StrForm::Part,
                _ => StrForm::Either,
            });
        });
        sig.forms.ret = forms;
        sig.takes_this = tcx.takes_this(f.def);
        sig
    }

    /// `f`'s type parameters, an interface member's `Self` last, and its arguments.
    pub fn fn_subst(&self, f: FnRef) -> Subst {
        let tcx = self.tcx;
        let args = tcx.list(f.args).to_vec();
        let mut params = match tcx.sig_opt(f.def) {
            Some(sig) => tcx.all_params(sig.generics),
            None => Vec::new(),
        };
        if params.len() < args.len()
            && let Some(iface) = self.iface_of(f.def)
        {
            params.push(tcx.adt(iface).as_interface().expect("one").self_param);
        }
        Subst::new(params, args)
    }

    /// The interface `def` is a member of.
    pub fn iface_of(&self, def: DefId) -> Option<hir::AdtId> {
        let adt = self.tcx.adt_of(self.tcx.def(def).parent?)?;
        self.tcx.adt(adt).is_interface().then_some(adt)
    }

    /// The type parameters of an instance's body, which its parent's are for an
    /// arrow.
    pub fn subst_of(&self, inst: &Instance) -> Subst {
        let tcx = self.tcx;
        let of_class = |adt, args| {
            let params = tcx.generics(tcx.adt(adt).generics).params.clone();
            Subst::new(params, tcx.list(args).to_vec())
        };
        match inst.owner {
            BodyOwner::Fn(def)
            | BodyOwner::Arrow(hir::BodyOwner::Fn(def), _)
            | BodyOwner::Shim(ShimKind::ArrowAsFn(hir::BodyOwner::Fn(def), _)) => {
                self.fn_subst(FnRef {
                    def,
                    args: inst.args,
                })
            }
            // An arrow of a class's initialiser.
            BodyOwner::Arrow(hir::BodyOwner::Const(def), _)
            | BodyOwner::Shim(ShimKind::ArrowAsFn(hir::BodyOwner::Const(def), _)) => {
                let class = tcx.adt_of(def).filter(|&a| tcx.adt(a).is_class());
                class.map_or_else(Subst::default, |adt| of_class(adt, inst.args))
            }
            BodyOwner::Shim(ShimKind::ImplicitCtor { class }) => match tcx.kind(class) {
                TyKind::Adt(adt, args) => of_class(adt, args),
                _ => Subst::default(),
            },
            _ => Subst::default(),
        }
    }

    // -----------------------------------------------------------------------------
    // Bodies.

    pub fn generic(&mut self, owner: BodyOwner) -> Res<Arc<Body>> {
        match self.provider.body(owner).map_err(MonoError::Internal)? {
            Some(body) => Ok(body),
            None => {
                let by = self.cur.and_then(|id| self.out.reach[id].parent);
                let by = by.map_or(String::new(), |id| {
                    let by = self.owner_text(self.out.instances[id].owner);
                    format!(", which {by} needs")
                });
                internal(format!("{} has no body{by}", self.owner_text(owner)))
            }
        }
    }

    /// The concrete body of an instance, its calls resolved: mono's own bodies are
    /// written so.
    fn body_of(&mut self, inst: &Instance, sig: &Sig) -> Res<Body> {
        let tcx = self.tcx;
        let body = match inst.owner {
            BodyOwner::Fn(def) if tcx.lang_opt(LangItem::FmtNested) == Some(def) => {
                return self.nested_printer(inst.owner, tcx.list(inst.args)[0]);
            }
            BodyOwner::Fn(def) if tcx.lang_opt(LangItem::TestEq) == Some(def) => {
                return self.test_eq(inst.owner, tcx.list(inst.args)[0]);
            }
            BodyOwner::Fn(def) if tcx.lang_opt(LangItem::TestShow) == Some(def) => {
                return self.test_show(inst.owner, tcx.list(inst.args)[0]);
            }
            // An intrinsic or another library's function as an `fn` value.
            BodyOwner::Fn(def)
                if tcx.def(def).attrs.intrinsic.is_some() || self.is_foreign(def) =>
            {
                let mut e = Emit::shim(tcx, ShimKind::Start, &sig.params, sig.ret);
                e.body.owner = inst.owner;
                let region = UnsafeRegion {
                    kind: UnsafeKind::WholeBody,
                    parent: None,
                    span: self.span,
                };
                e.region = Some(e.body.unsafe_regions.push(region));
                let args = (1..=sig.params.len()).map(|i| Operand::Move(Local::new(i).into()));
                let args = args.collect();
                match tcx.def(def).attrs.intrinsic {
                    Some(name) => {
                        let first = tcx.list(inst.args).first().copied();
                        let Some(kind) = name.kind(tcx.def(def).name(), first) else {
                            return internal("an intrinsic with no kind");
                        };
                        let dest = Some(Local::RETURN.into());
                        e.push(StatementKind::Intrinsic { kind, args, dest });
                    }
                    None => {
                        let abi = tcx.sig(def).abi;
                        e.call_into(
                            Callee::Foreign(ForeignRef { def, abi }),
                            args,
                            Local::RETURN,
                        );
                    }
                }
                e.ret()
            }
            BodyOwner::Shim(ShimKind::ImplicitCtor { class }) => {
                let TyKind::Adt(adt, _) = tcx.kind(class) else {
                    return internal("an implicit constructor of no class");
                };
                let class = tcx.adt_identity(adt);
                let body = self.generic(BodyOwner::Shim(ShimKind::ImplicitCtor { class }))?;
                self.subst_of(inst).body(tcx, &body)
            }
            BodyOwner::Shim(kind) => return self.shim_body(inst, sig, kind),
            owner => {
                let body = self.generic(owner)?;
                let mut body = self.subst_of(inst).body(tcx, &body);
                if matches!(owner, BodyOwner::Statements(_)) && !reads_args(&body) {
                    body.arg_count = 0;
                    body.locals[ARGS].kind = LocalKind::Temp;
                    for block in body.blocks.iter_mut() {
                        block.stmts.retain(|st| !drops_args(&st.kind));
                    }
                }
                body
            }
        };
        self.lower(inst, body)
    }

    fn process(&mut self, id: InstanceId) -> Res<()> {
        let inst = self.out.instances[id].clone();
        let sig = self.sig(id);
        self.cur = Some(id);
        self.span = self.out.reach[id].span;
        let user = self.is_user(inst.owner);
        let body = self.body_of(&inst, &sig)?;
        self.out.user_unsafe |= user && !body.unsafe_regions.is_empty();
        let mut typed = self.infer_forms(body, &sig)?;
        self.closures(&inst, &mut typed)?;
        self.adapt_closures(&mut typed)?;
        self.record(&typed.body)?;
        let made = self.finish(&inst, &sig, typed)?;
        self.bodies[id.0 as usize] = Some(made);
        Ok(())
    }

    /// Records the shape of every type a body names, and checks it.
    fn finish(&mut self, inst: &Instance, sig: &Sig, typed: Typed) -> Res<MonoBody> {
        let tcx = self.tcx;
        for place in typed.drops() {
            let ty = typed.ty(tcx, place);
            let forms = typed.place_forms(tcx, place);
            let shape = self.shape(ty, &forms)?;
            if self.shapes.shapes[shape].drop.is_none() {
                let mut glue = plain(tcx, BodyOwner::Shim(ShimKind::DropGlue(ty)));
                if !forms.is_empty() {
                    glue.forms = Some(SigForms {
                        params: vec![forms],
                        ret: Vec::new(),
                    });
                }
                self.shapes.shapes[shape].drop = Some(self.instance(glue)?);
            }
        }
        let mut locals = IdVec::new();
        for (l, decl) in typed.body.locals.iter_enumerated() {
            locals.push(self.shape(decl.ty, &typed.forms[l.0 as usize])?);
        }
        self.frame(inst.owner, &typed.body, &locals)?;
        let mut tys = BTreeMap::new();
        for t in typed.named_tys(tcx) {
            let shape = self.shape(t, &str_forms(tcx, t, StrForm::Part))?;
            tys.insert(t, shape);
        }
        if let Err(errors) = verify(tcx, &typed.body) {
            if let [
                VerifyError {
                    rule: Rule::ObjectViews,
                    at: Some(at),
                    message,
                },
                ..,
            ] = &errors[..]
            {
                let block = &typed.body.blocks[at.block];
                let span = block
                    .stmts
                    .get(at.index as usize)
                    .map_or(block.term.span, |st| st.span);
                let text = format!("{message}, outside a function's parameter");
                return Err(MonoError::Later(span, text));
            }
            let each: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            return internal(format!(
                "{} is malformed after mono: {}\n{}",
                self.owner_text(inst.owner),
                each.join("; "),
                enrang_mir::print_body(tcx, &typed.body),
            ));
        }
        // A table calls every drop glue through one type.
        let hash = match inst.owner {
            BodyOwner::Shim(ShimKind::DropGlue(_)) => {
                let bytes = vec![tcx.mk_raw(tcx.common().u8)];
                let plain = Sig::plain(tcx, bytes, sig.ret);
                sig_hash(tcx, &plain.params, plain.ret, &plain.forms)
            }
            _ => sig_hash(tcx, &sig.params, sig.ret, &sig.forms),
        };
        Ok(MonoBody {
            locals,
            tys,
            sig_hash: hash,
            takes_this: sig.takes_this,
            asm: (inst.owner.def(tcx)).map_or_else(AsmAttrs::default, |d| tcx.def(d).attrs.asm()),
            retag: self.retag(inst.owner, &sig),
            body: typed.body,
        })
    }

    /// EN0435 for a frame past the limit, which a value with no name or one of a type
    /// parameter's type can bring it to: sema counts the others.
    fn frame(&mut self, owner: BodyOwner, body: &Body, locals: &IdVec<Local, ShapeId>) -> Res<()> {
        let size = |l: Local| self.shapes.shapes[locals[l]].size;
        let mut frame = Frame::new();
        let own = (1 + body.arg_count..body.locals.len() as u32).map(Local);
        let fits = own.clone().all(|l| {
            let align = self.shapes.shapes[locals[l]].align as u32;
            frame.place(size(l), align).is_some()
        });
        let largest = own.max_by_key(|&l| (size(l), Reverse(l)));
        let Some(largest) = largest.filter(|_| !fits) else {
            return Ok(());
        };
        let owner = match owner {
            BodyOwner::Statements(_) => "the top-level statements".to_owned(),
            BodyOwner::Fn(def) => format!("`{}`", self.def_name(def)),
            BodyOwner::Test(_) => "this test".to_owned(),
            BodyOwner::Arrow(..) => "an arrow".to_owned(),
            BodyOwner::Shim(_) => "a function the compiler makes".to_owned(),
        };
        let target = self.tcx.target().name;
        let decl = &body.locals[largest];
        let what = match decl.name {
            Some(name) => format!("`{name}`"),
            None => format!(
                "the `{}` made here",
                self.shapes.shapes[locals[largest]].name
            ),
        };
        let text = format!("the stack frame of {owner} is too large for `{target}`");
        let label = format!(
            "{what} takes {} of at most {FRAME_MAX} bytes",
            size(largest)
        );
        let span = if decl.span.is_dummy() {
            self.span
        } else {
            decl.span
        };
        self.dcx
            .emit(Diagnostic::new(Code::EN0435, text, span, label));
        Err(MonoError::Aborted)
    }

    /// The arguments the references of a writable result may come from (D:132).
    fn retag(&self, owner: BodyOwner, sig: &Sig) -> Vec<u32> {
        let def = match owner {
            BodyOwner::Fn(def) => def,
            // Its first is its environment, which no result comes from.
            BodyOwner::Arrow(..) => return (1..sig.params.len() as u32).collect(),
            _ => return Vec::new(),
        };
        let c = self.provider.contract(def);
        match (&c.result, &c.sources) {
            (ResultPerm::Writable, RetSources::Params(v)) => v.clone(),
            _ => Vec::new(),
        }
    }

    /// The shape of `ty`, a layout that fails reported where the instance was
    /// reached (EN0435, A:593).
    pub fn shape(&mut self, ty: Ty, forms: &Forms) -> Res<ShapeId> {
        match self.shapes.shape(self.tcx, ty, forms) {
            Ok(id) => Ok(id),
            Err(LayoutError::TooLarge { ty }) => {
                let text = format!("`{}` is too large", self.tcx.ty_string(ty));
                let label = "the target's largest type is `isize.MAX` bytes";
                let span = match self.cur {
                    Some(id) => self.out.reach[id].span,
                    None => self.span,
                };
                self.dcx
                    .emit(Diagnostic::new(Code::EN0435, text, span, label));
                Err(MonoError::Aborted)
            }
            Err(e) => internal(format!(
                "no layout of `{}`: {e:?}",
                self.tcx.ty_path_string(ty)
            )),
        }
    }

    pub fn plain_shape(&mut self, ty: Ty) -> Res<ShapeId> {
        self.shape(ty, &str_forms(self.tcx, ty, StrForm::Part))
    }

    // -----------------------------------------------------------------------------
    // Names.

    fn owner_def(owner: BodyOwner) -> Option<DefId> {
        match owner {
            BodyOwner::Fn(d) | BodyOwner::Test(d) => Some(d),
            BodyOwner::Arrow(
                hir::BodyOwner::Fn(d) | hir::BodyOwner::Const(d) | hir::BodyOwner::Test(d),
                _,
            ) => Some(d),
            _ => None,
        }
    }

    pub fn is_user(&self, owner: BodyOwner) -> bool {
        let library = |m| self.tcx.module(m).library;
        match owner {
            BodyOwner::Statements(m) | BodyOwner::Arrow(hir::BodyOwner::Statements(m), _) => {
                !library(m)
            }
            _ => Self::owner_def(owner).is_some_and(|d| !library(self.tcx.def(d).module)),
        }
    }

    /// How a panic's stack names a frame; library code and shims are left out of
    /// it ([D36]).
    fn frame_name(&self, owner: BodyOwner) -> Option<String> {
        if !self.is_user(owner) {
            return None;
        }
        match owner {
            BodyOwner::Statements(_) => Some("<top level>".to_owned()),
            BodyOwner::Test(_) => Some("<test>".to_owned()),
            BodyOwner::Arrow(..) => Some("<arrow>".to_owned()),
            _ => Self::owner_def(owner).map(|d| self.def_name(d)),
        }
    }

    /// How a chain of calls names an instance; shims are left out of it.
    pub fn site_name(&self, id: InstanceId) -> Option<String> {
        match self.out.instances[id].owner {
            BodyOwner::Shim(_) => None,
            BodyOwner::Statements(_) => Some("<top level>".to_owned()),
            BodyOwner::Test(_) => Some("<test>".to_owned()),
            BodyOwner::Arrow(..) => Some("<arrow>".to_owned()),
            owner => Self::owner_def(owner).map(|d| self.def_name(d)),
        }
    }

    /// `f`, or `C.f` for a member.
    pub fn def_name(&self, def: DefId) -> String {
        let tcx = self.tcx;
        let data = tcx.def(def);
        let own = match data.kind {
            DefKind::Ctor => "constructor".to_owned(),
            DefKind::Dtor => "destructor".to_owned(),
            _ => data.name().map_or("_".to_owned(), |n| n.to_string()),
        };
        match data.parent.and_then(|p| tcx.adt_of(p)) {
            Some(adt) => format!("{}.{own}", tcx.adt(adt).name),
            None => own,
        }
    }

    fn label(&self, inst: &Instance) -> String {
        let of = |what: &str, ty: Ty| format!("{what} of {}", self.tcx.ty_string(ty));
        let by = |what: &str, f: FnRef| format!("{what} of {}", self.def_name(f.def));
        let args: Vec<String> = (self.tcx.list(inst.args).iter())
            .map(|&t| self.tcx.ty_string(t))
            .collect();
        let args = match args.is_empty() {
            true => String::new(),
            false => format!("<{}>", args.join(", ")),
        };
        match inst.owner {
            BodyOwner::Fn(d) | BodyOwner::Test(d) => format!("{}{args}", self.def_name(d)),
            BodyOwner::Statements(m) => format!("statements of {}", self.tcx.module(m).path),
            BodyOwner::Arrow(..) => {
                let of = Self::owner_def(inst.owner).map(|d| self.def_name(d));
                format!("arrow of {}{args}", of.as_deref().unwrap_or("a module"))
            }
            BodyOwner::Shim(kind) => match kind {
                ShimKind::DropGlue(t) => of("drop", t),
                ShimKind::CloneGlue(t) => of("clone", t),
                ShimKind::EqGlue(t) => of("equality", t),
                ShimKind::DisplayGlue(t) => of("printing", t),
                ShimKind::NamedFill(t) => of("fields", t),
                ShimKind::ImplicitCtor { class } => of("constructor", class),
                ShimKind::FnAsClosure(f) => by("closure", f),
                ShimKind::StringForm(f) => by("string form", f),
                ShimKind::AbstractStub(f) => by("stub", f),
                ShimKind::StringFormEnv { to, .. } => of("string form", to),
                ShimKind::FnValueAsClosure(t) => of("closure", t),
                ShimKind::ArrowAsFn(..) => "arrow as fn".to_owned(),
                ShimKind::Test(d) => format!("run of {}", self.def_name(d)),
                ShimKind::Start => "start".to_owned(),
            },
        }
    }

    pub fn owner_text(&self, owner: BodyOwner) -> String {
        match owner {
            BodyOwner::Shim(kind) => format!("{kind:?}"),
            BodyOwner::Statements(m) => format!("the statements of {}", self.tcx.module(m).path),
            BodyOwner::Arrow(..) => format!(
                "an arrow of {}",
                Self::owner_def(owner).map_or("a module".to_owned(), |d| self.def_name(d))
            ),
            BodyOwner::Fn(d) | BodyOwner::Test(d) => {
                format!("`{}` of {}", self.def_name(d), self.tcx.def(d).path.module)
            }
        }
    }

    /// Whether `def` is a function of another library's.
    fn is_foreign(&self, def: DefId) -> bool {
        let data = self.tcx.def(def);
        data.kind == DefKind::DeclareFn && data.attrs.lang.is_none()
    }

    /// Whether `def`'s object is moved into its call.
    pub fn moves_this(&self, def: DefId) -> bool {
        (self.tcx.sig_opt(def)).is_some_and(|s| s.receiver == Some(Receiver::Move))
    }
}

/// The instance of `owner` with no type arguments, overrides or forms.
pub fn plain(tcx: &Tcx, owner: BodyOwner) -> Instance {
    Instance {
        owner,
        args: tcx.empty_list(),
        overrides: Vec::new(),
        forms: None,
    }
}

/// Calls `each` for every `&string` of `ty`, which `generic` was substituted into:
/// with the path of tuple parts to it, or nothing for one behind another reference,
/// whose form no contract decides.
fn forms_of(
    tcx: &Tcx,
    generic: Ty,
    ty: Ty,
    path: &mut Vec<u32>,
    each: &mut dyn FnMut(Option<&[u32]>),
) {
    match (tcx.kind(generic), tcx.kind(ty)) {
        (TyKind::Nullable(g), TyKind::Nullable(t)) => forms_of(tcx, g, t, path, each),
        (TyKind::Tuple(gs), TyKind::Tuple(ts)) => {
            for (k, (&g, &t)) in tcx.list(gs).iter().zip(tcx.list(ts).iter()).enumerate() {
                path.push(k as u32);
                forms_of(tcx, g, t, path, each);
                path.pop();
            }
        }
        (TyKind::Ref(_), TyKind::Ref(t)) if tcx.kind(t) == TyKind::Str => each(Some(path)),
        _ => (0..str_slots(tcx, ty)).for_each(|_| each(None)),
    }
}

/// Whether the statements of a module read what they see as `args`. Most programs do
/// not, and those that do not neither make the list nor hold the code that would.
pub fn reads_args(body: &Body) -> bool {
    let read = |k: &StatementKind| {
        !drops_args(k)
            && enrang_mir::statement_places(k)
                .iter()
                .any(|p| p.local == ARGS)
    };
    let ends = |k| {
        enrang_mir::terminator_places(k)
            .iter()
            .any(|p| p.local == ARGS)
    };
    (body.blocks.iter()).any(|b| b.stmts.iter().any(|st| read(&st.kind)) || ends(&b.term.kind))
}

const ARGS: Local = Local(1);

fn drops_args(kind: &StatementKind) -> bool {
    matches!(kind, StatementKind::DropGlue(p) if *p == ARGS.into())
}
