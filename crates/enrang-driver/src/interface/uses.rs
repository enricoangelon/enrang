//! What the code of a stored module does with types ([`StoredUse`]), for the rules of
//! phase 2 that a module with source answers from its typed bodies: where a type may
//! stand, the bounds of type arguments, what satisfies an interface, and which type
//! parameters may stand for a view or a `string` (ARCHITECTURE 2.5, 6.8).
//!
//! The walk names every type a verified body has: the locals and captures, what an
//! aggregate, a cast or an intrinsic makes, the type arguments of a function called or
//! named, what an interface's member is called on, and both sides of a conversion to an
//! interface.

use enrang_base::Span;
use enrang_hir::{BodyOwner as Parent, ConstValue, ConvKind, DefId, Tcx, Ty, TyKind};
use enrang_mir::{
    AggregateKind, Body, BodyOwner, Callee, ClosureFn, ConstKind, LocalKind, Operand, Rvalue,
    Statement, StatementKind, TerminatorKind,
};
use enrang_sema::{StoredUse, StoredUseKind};

struct Walk<'a> {
    tcx: &'a Tcx,
    body: &'a Body,
    owner: DefId,
    out: Vec<StoredUse>,
}

/// The uses of a function's or an arrow's body, which the verifier passed.
pub fn of_body(tcx: &Tcx, body: &Body) -> Vec<StoredUse> {
    let (BodyOwner::Fn(owner) | BodyOwner::Arrow(Parent::Fn(owner), _)) = body.owner else {
        return Vec::new();
    };
    let mut walk = Walk {
        tcx,
        body,
        owner,
        out: Vec::new(),
    };
    for block in body.blocks.iter() {
        for (i, st) in block.stmts.iter().enumerate() {
            walk.statement(st, i.checked_sub(1).map(|i| &block.stmts[i]));
        }
        walk.terminator(&block.term.kind, block.term.span);
    }
    for local in body.locals.iter() {
        walk.add(local.span, StoredUseKind::Holds(local.ty));
    }
    for capture in &body.captures {
        walk.add(capture.span, StoredUseKind::Holds(capture.ty));
    }
    walk.out
}

impl Walk<'_> {
    fn add(&mut self, span: Span, kind: StoredUseKind) {
        self.out.push(StoredUse {
            owner: self.owner,
            span,
            kind,
        });
    }

    fn ty(&self, op: &Operand) -> Option<Ty> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.body.place_ty(self.tcx, *p).map(|t| t.ty),
            Operand::Const(c) => Some(c.ty),
        }
    }

    fn operand(&mut self, op: &Operand, span: Span) {
        if let Operand::Const(c) = op {
            self.add(span, StoredUseKind::Holds(c.ty));
            if let ConstKind::Value(ConstValue::FnAddr(f)) = &c.kind {
                self.add(span, StoredUseKind::Names(*f));
            }
        }
    }

    fn statement(&mut self, st: &Statement, before: Option<&Statement>) {
        let span = st.span;
        let ops = enrang_mir::operands(Some(&st.kind), None);
        ops.for_each(|op| self.operand(op, span));
        match &st.kind {
            StatementKind::Assign { dest, value } => match value {
                Rvalue::Cast(_, _, t) => self.add(span, StoredUseKind::Needs(*t)),
                Rvalue::Convert(ConvKind::RefToInterface | ConvKind::BoxToInterface, op) => {
                    let to = self.body.place_ty(self.tcx, *dest).map(|t| t.ty);
                    if let (Some(from), Some(to)) = (self.ty(op), to) {
                        self.add(span, StoredUseKind::Converts { from, to });
                    }
                }
                Rvalue::Aggregate(AggregateKind::Fixed(t), _) => {
                    self.add(span, StoredUseKind::Holds(self.tcx.mk_array(*t)));
                }
                Rvalue::Aggregate(AggregateKind::Adt { adt, args, .. }, _) => {
                    let t = self.tcx.mk_adt(*adt, &self.tcx.list(*args));
                    self.add(span, StoredUseKind::Holds(t));
                }
                Rvalue::ClosureValue {
                    func: ClosureFn::Named(f),
                    ..
                } => self.add(span, StoredUseKind::Names(*f)),
                _ => {}
            },
            StatementKind::SetTable { class, .. } => self.add(span, StoredUseKind::Holds(*class)),
            StatementKind::Intrinsic { kind, args, dest } => {
                let mut kind = *kind;
                let dest = dest.and_then(|d| self.body.place_ty(self.tcx, d));
                let of = kind.ty_mut().map(|t| *t);
                let tys: Vec<Ty> = (args.iter().filter_map(|a| self.ty(a)))
                    .chain(dest.map(|t| t.ty))
                    .chain(of)
                    .collect();
                for t in tys {
                    self.add(span, StoredUseKind::Needs(t));
                }
            }
            // `mem.forget(x)` moves `x` into a temporary whose storage ends undropped.
            StatementKind::StorageDead(l) => {
                let kept = self.body.locals[*l].kind == LocalKind::Temp
                    && !matches!(self.tcx.kind(self.body.locals[*l].ty), TyKind::Ref(_));
                let moved_in = matches!(
                    before.map(|s| &s.kind),
                    Some(StatementKind::Assign { dest, value: Rvalue::Use(Operand::Move(_)) })
                        if dest.is_local() && dest.local == *l
                );
                if kept && moved_in {
                    self.add(span, StoredUseKind::Forgets);
                }
            }
            _ => {}
        }
    }

    fn terminator(&mut self, term: &TerminatorKind, span: Span) {
        let ops = enrang_mir::operands(None, Some(term));
        ops.for_each(|op| self.operand(op, span));
        if let TerminatorKind::Call { callee, args, .. } = term {
            match callee {
                Callee::Fn(f) | Callee::Virtual { method: f, .. } => {
                    self.add(span, StoredUseKind::Names(*f));
                    if let Some(on) = enrang_mir::callee_self(self.tcx, self.body, *f, args) {
                        self.add(span, StoredUseKind::Calls { member: *f, on });
                    }
                }
                Callee::NamedFill { class, .. } | Callee::ImplicitCtor { class } => {
                    self.add(span, StoredUseKind::Holds(*class));
                }
                _ => {}
            }
        }
    }
}
