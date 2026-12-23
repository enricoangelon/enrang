//! Type substitution (M4 plan b.3 step 1): a generic body at one instance's type
//! arguments, every type it names replaced.
//!
//! A parameter of an object type is a type parameter whose fields are the object
//! type's (C20), so a `Field(f)` read through one is found again by its name in the
//! type passed.

use enrang_base::IdVec;
use enrang_hir::{ConstTree, ConstValue, FnRef, Implicit, ParamId, Tcx, Ty, TyKind};
use enrang_mir::{
    AggregateKind, Body, Callee, ClosureFn, ConstKind, Local, LocalDecl, MirPhase, Operand,
    PhaseMeta, Place, PlaceTy, Proj, ProjTable, Rvalue, StatementKind, TerminatorKind,
    visit_places_mut,
};

/// Type parameters and what each stands for.
#[derive(Clone, Debug, Default)]
pub struct Subst {
    pub params: Vec<ParamId>,
    pub args: Vec<Ty>,
}

impl Subst {
    pub fn new(params: Vec<ParamId>, args: Vec<Ty>) -> Subst {
        Subst { params, args }
    }

    pub fn ty(&self, tcx: &Tcx, t: Ty) -> Ty {
        let n = self.params.len().min(self.args.len());
        tcx.subst(t, &self.params[..n], &self.args[..n])
    }

    pub fn fn_ref(&self, tcx: &Tcx, f: FnRef) -> FnRef {
        let args: Vec<Ty> = tcx.list(f.args).iter().map(|&t| self.ty(tcx, t)).collect();
        FnRef {
            def: f.def,
            args: tcx.intern_list(&args),
        }
    }

    /// `body` at these arguments, in the `Mono` phase, with what only the phases
    /// before read dropped.
    pub fn body(&self, tcx: &Tcx, body: &Body) -> Body {
        let mut out = body.clone();
        out.phase = MirPhase::Mono;
        out.meta = PhaseMeta::default();
        out.names = Default::default();
        out.captures.clear();
        out.drop_flags.clear();
        for decl in out.locals.iter_mut() {
            decl.ty = self.ty(tcx, decl.ty);
        }
        for l in &mut out.literals {
            l.ty = self.ty(tcx, l.ty);
            self.tree(tcx, &mut l.value);
        }
        for block in out.blocks.iter_mut() {
            for st in &mut block.stmts {
                self.statement(tcx, &mut st.kind);
            }
            self.terminator(tcx, &mut block.term.kind);
        }
        if (self.params.iter()).any(|&p| matches!(tcx.param(p).implicit, Some(Implicit::Shape(_))))
        {
            fields_by_name(tcx, &body.locals, &mut out);
        }
        out
    }

    fn tree(&self, tcx: &Tcx, tree: &mut ConstTree) {
        match tree {
            ConstTree::Scalar(v) => self.value(tcx, v),
            ConstTree::Array(ts) | ConstTree::Tuple(ts) | ConstTree::Object(ts) => {
                ts.iter_mut().for_each(|t| self.tree(tcx, t));
            }
            ConstTree::Adt { fields, .. } => fields.iter_mut().for_each(|t| self.tree(tcx, t)),
            ConstTree::Null => {}
            ConstTree::Present(t) => self.tree(tcx, t),
            ConstTree::View { elem, items } => {
                *elem = self.ty(tcx, *elem);
                items.iter_mut().for_each(|t| self.tree(tcx, t));
            }
        }
    }

    fn value(&self, tcx: &Tcx, v: &mut ConstValue) {
        match v {
            ConstValue::Int(_, t) | ConstValue::Float(_, t) => *t = self.ty(tcx, *t),
            ConstValue::FnAddr(f) => *f = self.fn_ref(tcx, *f),
            _ => {}
        }
    }

    fn operand(&self, tcx: &Tcx, op: &mut Operand) {
        if let Operand::Const(c) = op {
            c.ty = self.ty(tcx, c.ty);
            if let ConstKind::Value(v) = &mut c.kind {
                self.value(tcx, v);
            }
        }
    }

    fn statement(&self, tcx: &Tcx, st: &mut StatementKind) {
        match st {
            StatementKind::Assign { value, .. } => self.rvalue(tcx, value),
            StatementKind::SetTable { class, .. } => *class = self.ty(tcx, *class),
            StatementKind::Intrinsic { kind, .. } => {
                if let Some(t) = kind.ty_mut() {
                    *t = self.ty(tcx, *t);
                }
            }
            _ => {}
        }
        statement_operands(st, &mut |op| self.operand(tcx, op));
    }

    fn rvalue(&self, tcx: &Tcx, value: &mut Rvalue) {
        match value {
            Rvalue::Cast(_, _, t) => *t = self.ty(tcx, *t),
            Rvalue::Aggregate(kind, _) => match kind {
                AggregateKind::Fixed(t) => *t = self.ty(tcx, *t),
                AggregateKind::Adt { args, .. } => {
                    let new: Vec<Ty> = tcx.list(*args).iter().map(|&t| self.ty(tcx, t)).collect();
                    *args = tcx.intern_list(&new);
                }
                AggregateKind::Object(shape) => {
                    let ty = tcx.mk_object_shape((*tcx.shape(*shape)).clone());
                    if let TyKind::Object(s) = tcx.kind(self.ty(tcx, ty)) {
                        *shape = s;
                    }
                }
                _ => {}
            },
            Rvalue::ClosureValue {
                func: ClosureFn::Named(f),
                ..
            } => *f = self.fn_ref(tcx, *f),
            _ => {}
        }
    }

    fn terminator(&self, tcx: &Tcx, term: &mut TerminatorKind) {
        if let TerminatorKind::Call { callee, .. } = term {
            match callee {
                Callee::Fn(f) | Callee::Virtual { method: f, .. } => *f = self.fn_ref(tcx, *f),
                Callee::NamedFill { class, .. } | Callee::ImplicitCtor { class } => {
                    *class = self.ty(tcx, *class);
                }
                _ => {}
            }
        }
        terminator_operands(term, &mut |op| self.operand(tcx, op));
    }
}

/// Finds each field read through a parameter of an object type by its name in the
/// type that stands there now, `old` being the locals before.
fn fields_by_name(tcx: &Tcx, old: &IdVec<Local, LocalDecl>, body: &mut Body) {
    let from = std::mem::take(&mut body.projs);
    let mut to = ProjTable::new();
    let locals = body.locals.clone();
    visit_places_mut(body, &mut |_, p: &mut Place| {
        let mut was = Some(PlaceTy::of(old[p.local].ty));
        let mut now = Some(PlaceTy::of(locals[p.local].ty));
        let mut projs = from.get(p.proj).to_vec();
        for proj in &mut projs {
            let next = was.and_then(|t| t.project(tcx, *proj));
            if let (Proj::Field(f), Some(a), Some(b)) = (&mut *proj, was, now)
                && let TyKind::Param(q) = tcx.kind(a.ty)
                && let Some(Implicit::Shape(s)) = tcx.param(q).implicit
                && let Some(found) = b.field_named(tcx, tcx.shape(s).fields[f.0 as usize].0)
            {
                *f = found;
            }
            now = now.and_then(|t| t.project(tcx, *proj));
            was = next;
        }
        p.proj = to.intern(&projs);
    });
    body.projs = to;
}

/// Calls `f` on every operand of a statement.
pub fn statement_operands(st: &mut StatementKind, f: &mut dyn FnMut(&mut Operand)) {
    match st {
        StatementKind::Assign { value, .. } => match value {
            Rvalue::Use(a)
            | Rvalue::Unary(_, a)
            | Rvalue::CheckedNeg(a)
            | Rvalue::Cast(_, a, _)
            | Rvalue::Convert(_, a) => f(a),
            Rvalue::Binary(_, a, b) | Rvalue::Checked(_, a, b) => {
                f(a);
                f(b);
            }
            Rvalue::Aggregate(_, ops) => ops.iter_mut().for_each(f),
            _ => {}
        },
        StatementKind::CheckBounds { index, len } => {
            f(index);
            f(len);
        }
        StatementKind::FieldInit { value, .. } => f(value),
        StatementKind::Intrinsic { args, .. } | StatementKind::HostCall { args, .. } => {
            args.iter_mut().for_each(f);
        }
        StatementKind::Asm(asm) => asm.ins.iter_mut().for_each(|(_, op)| f(op)),
        _ => {}
    }
}

/// Calls `f` on every operand of a terminator.
pub fn terminator_operands(term: &mut TerminatorKind, f: &mut dyn FnMut(&mut Operand)) {
    match term {
        TerminatorKind::Switch { value, .. } => f(value),
        TerminatorKind::Call { callee, args, .. } => {
            if let Callee::FnPtr(op) | Callee::Virtual { table: op, .. } = callee {
                f(op);
            }
            args.iter_mut().for_each(f);
        }
        _ => {}
    }
}
