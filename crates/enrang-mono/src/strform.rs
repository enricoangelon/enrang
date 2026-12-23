//! The form of every `&string` a body holds (S:1647; A:642; M4 plan b.7): whole,
//! one pointer to the descriptor, or a part, its pointer and length.
//!
//! A slot is one `&string` of a local (`str_slots`). It is whole until a part flows
//! into it, a forward fixed point, and then a part, unless a value it holds is needed
//! whole later, a backward one: `*q += "x"; q = q.slice(1)` makes `q` hold either.
//! Two slots that share storage, one being behind a pointer to the other, agree. A
//! signature, a field and an element fix theirs. Where the two sides of a copy then
//! differ, the value goes through a conversion. An either that is needed whole is, since
//! a part is never written through (N3).

use std::collections::BTreeSet;
use std::rc::Rc;

use enrang_base::{Idx, Span};
use enrang_hir::{ConstValue, ConvKind, FieldIdx, IntrinsicKind, LangItem, Ty, TyKind};
use enrang_layout::{StrForm, field_form, str_forms, str_slots};
use enrang_mir::{
    AggregateKind, BinOp, Block, BlockId, Body, Callee, ClosureFn, ConstKind, Local, LocalDecl,
    LocalKind, Operand, Place, PlaceTy, Proj, Rvalue, ShimKind, Statement, StatementKind,
    Terminator, TerminatorKind, statement_places, statement_places_mut, terminator_places,
    terminator_places_mut, visit_places_mut,
};

use crate::lower::param_indices;
use crate::program::{Forms, Instance, SigForms};
use crate::shape::row_forms;
use crate::worklist::{Mono, Res, Sig, internal, plain};

/// A lowered body and the forms of each local's `&string`s.
pub struct Typed {
    pub body: Body,
    pub forms: Vec<Forms>,
}

/// What decides a slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Node {
    Var(usize),
    Fixed(StrForm),
}

const PART: Node = Node::Fixed(StrForm::Part);
const WHOLE: Node = Node::Fixed(StrForm::Whole);
const EITHER: Node = Node::Fixed(StrForm::Either);

/// The slots of a body and what flows between them.
struct Flow<'t> {
    tcx: &'t enrang_hir::Tcx,
    /// The first slot of each local.
    base: Vec<usize>,
    /// Whether a part flows into each slot.
    part: Vec<bool>,
    /// Whether a value each slot holds is needed whole.
    need: Vec<bool>,
    /// How many slots, the first ones, have the form the signature gives them.
    given: usize,
    edges: Vec<(usize, usize)>,
    /// The slots that share storage with one of a fixed form.
    fixed: Vec<(Node, StrForm)>,
}

impl<'t> Flow<'t> {
    fn new(tcx: &'t enrang_hir::Tcx) -> Flow<'t> {
        Flow {
            tcx,
            base: Vec::new(),
            part: Vec::new(),
            need: Vec::new(),
            given: 0,
            edges: Vec::new(),
            fixed: Vec::new(),
        }
    }

    /// The slots of the next local, in `forms`.
    fn push(&mut self, forms: impl IntoIterator<Item = StrForm>) {
        self.base.push(self.part.len());
        for f in forms {
            self.part.push(f != StrForm::Whole);
            self.need.push(f != StrForm::Part);
        }
    }

    fn flow(&mut self, from: &[Node], to: &[Node]) {
        for (&a, &b) in from.iter().zip(to) {
            match (a, b) {
                (Node::Var(a), Node::Var(b)) => self.edges.push((a, b)),
                (Node::Fixed(f), Node::Var(b)) => self.part[b] |= f != StrForm::Whole,
                (Node::Var(a), Node::Fixed(f)) => self.need[a] |= f != StrForm::Part,
                (Node::Fixed(_), Node::Fixed(_)) => {}
            }
        }
    }

    fn tie(&mut self, a: &[Node], b: &[Node]) {
        self.flow(a, b);
        self.flow(b, a);
        for pair in a.iter().zip(b) {
            if let (&n, &Node::Fixed(f)) | (&Node::Fixed(f), &n) = pair {
                self.fixed.push((n, f));
            }
        }
    }

    /// `to = from` for a value of type `ty`: copied where the slot is the value's
    /// own, shared where it is behind a pointer.
    fn copy(&mut self, ty: Ty, from: &[Node], to: &[Node]) {
        for (i, own) in own_slots(self.tcx, ty).into_iter().enumerate() {
            match own {
                true => self.flow(&from[i..=i], &to[i..=i]),
                false => self.tie(&from[i..=i], &to[i..=i]),
            }
        }
    }

    /// Ties the slots of a `ty` that are behind a pointer to the form that others who
    /// have it know.
    fn behind(&mut self, ty: Ty, nodes: &[Node]) {
        for (&n, own) in nodes.iter().zip(own_slots(self.tcx, ty)) {
            if !own {
                self.tie(&[n], &[EITHER]);
            }
        }
    }

    fn form(&self, n: Node) -> StrForm {
        match n {
            Node::Var(v) if !self.part[v] => StrForm::Whole,
            Node::Var(v) if self.need[v] => StrForm::Either,
            Node::Var(_) => StrForm::Part,
            Node::Fixed(f) => f,
        }
    }

    fn needs(&mut self, n: Node) {
        if let Node::Var(v) = n {
            self.need[v] = true;
        }
    }

    fn solve(&mut self) {
        let set = |of: &mut Vec<bool>, i: usize| !std::mem::replace(&mut of[i], true);
        loop {
            let mut changed = false;
            for &(a, b) in &self.edges {
                changed |= self.part[a] && set(&mut self.part, b);
                changed |= self.need[b] && set(&mut self.need, a);
            }
            if !changed {
                return;
            }
        }
    }

    fn local(&self, body: &Body, l: Local) -> Vec<Node> {
        let from = self.base[l.index()];
        let n = str_slots(self.tcx, body.locals[l].ty);
        let node = |v| match v < self.given {
            true => Node::Fixed(self.form(Node::Var(v))),
            false => Node::Var(v),
        };
        (from..from + n).map(node).collect()
    }

    /// The slots of the value at `p`, and the form a reference to it would have
    /// when it is a `string`.
    fn place(&self, body: &Body, p: Place) -> (Vec<Node>, Node) {
        self.nodes(body, p.local, body.projs(p))
    }

    fn nodes(&self, body: &Body, l: Local, projs: &[Proj]) -> (Vec<Node>, Node) {
        let tcx = self.tcx;
        let mut nodes = self.local(body, l);
        let mut at = PlaceTy::of(body.locals[l].ty);
        let mut text = WHOLE;
        for &proj in projs {
            let Some(next) = at.project(tcx, proj) else {
                break;
            };
            let n = str_slots(tcx, next.ty);
            text = WHOLE;
            nodes = match (proj, tcx.kind(at.ty)) {
                (Proj::Variant(_), _) => nodes,
                (Proj::Deref, TyKind::Ref(t)) if tcx.kind(t) == TyKind::Str => {
                    text = nodes[0];
                    Vec::new()
                }
                (Proj::Deref, TyKind::Ref(_) | TyKind::Raw(_)) => nodes[..n].to_vec(),
                (Proj::Field(_), TyKind::Nullable(_)) => nodes,
                (Proj::Field(FieldIdx(i)), TyKind::Tuple(parts)) => {
                    part_of(tcx, &nodes, parts, i as usize)
                }
                (Proj::ConstIndex(i), TyKind::Tuple(parts)) => {
                    part_of(tcx, &nodes, parts, i as usize)
                }
                (Proj::Field(f), TyKind::Adt(adt, _)) => {
                    let class = tcx.adt(adt).as_class();
                    let form = match class.and_then(|c| c.fields.get(f.index())) {
                        Some(field) => field_form(tcx, field.declared_in, field),
                        None => StrForm::Part,
                    };
                    fixed(str_forms(tcx, next.ty, form))
                }
                _ => fixed(str_forms(tcx, next.ty, StrForm::Part)),
            };
            at = next;
        }
        (nodes, text)
    }

    fn operand(&self, body: &Body, op: &Operand) -> Vec<Node> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place(body, *p).0,
            Operand::Const(c) => {
                let form = match self.is_descriptor(op) {
                    true => StrForm::Whole,
                    false => StrForm::Part,
                };
                fixed(str_forms(self.tcx, c.ty, form))
            }
        }
    }

    /// The address of a `string` constant, which is a whole `&string`.
    fn is_descriptor(&self, op: &Operand) -> bool {
        let Operand::Const(c) = op else { return false };
        matches!(c.kind, ConstKind::Static(_))
            && matches!(self.tcx.kind(c.ty), TyKind::Ref(t) if self.tcx.kind(t) == TyKind::Str)
    }

    fn forms(&self, nodes: &[Node]) -> Forms {
        nodes.iter().map(|&n| self.form(n)).collect()
    }

    /// The `&string` that `p` goes through: how many of its projections lead to it,
    /// and its slot.
    fn through(&self, body: &Body, p: Place) -> Option<(usize, Node)> {
        let projs = body.projs(p);
        let mut at = PlaceTy::of(body.locals[p.local].ty);
        for (k, &proj) in projs.iter().enumerate() {
            if proj == Proj::Deref
                && matches!(self.tcx.kind(at.ty), TyKind::Ref(t) if self.tcx.kind(t) == TyKind::Str)
            {
                return Some((k, self.nodes(body, p.local, &projs[..k]).0[0]));
            }
            at = at.project(self.tcx, proj)?;
        }
        None
    }

    /// Marks the `&string`s that need a whole one for what `st` does with it.
    fn uses(&mut self, body: &Body, st: Option<&StatementKind>, places: Vec<Place>) {
        for p in places {
            if let Some((k, slot)) = self.through(body, p)
                && !reads_part(st, p, body.projs(p).get(k + 1))
            {
                self.needs(slot);
            }
        }
    }
}

/// Whether `st`, or a terminator, reads no more of the string that `p` goes through
/// than a part has: it borrows it, which is no use of it yet, or takes its pointer or
/// its length, `next` being what follows the string in `p`.
fn reads_part(st: Option<&StatementKind>, p: Place, next: Option<&Proj>) -> bool {
    match (st, next) {
        (Some(StatementKind::Assign { dest, .. }), _) if *dest == p => false,
        (Some(StatementKind::Assign { value, .. }), None) => matches!(value, Rvalue::Ref { .. }),
        _ => matches!(next, Some(Proj::Field(f)) if f.index() < 2),
    }
}

fn fixed(forms: Forms) -> Vec<Node> {
    forms.into_iter().map(Node::Fixed).collect()
}

/// The slots of part `i` among those of a tuple.
fn part_of(
    tcx: &enrang_hir::Tcx,
    nodes: &[Node],
    parts: enrang_hir::TyList,
    i: usize,
) -> Vec<Node> {
    let parts = tcx.list(parts);
    let from: usize = parts[..i].iter().map(|&t| str_slots(tcx, t)).sum();
    nodes[from..from + str_slots(tcx, parts[i])].to_vec()
}

/// The slots operand `i` of an aggregate goes to, one of types `tys` made in `to`.
fn part_nodes(
    tcx: &enrang_hir::Tcx,
    kind: &AggregateKind,
    tys: &[Ty],
    i: usize,
    to: &[Node],
) -> Vec<Node> {
    let form = match kind {
        AggregateKind::Tuple | AggregateKind::Present | AggregateKind::ClosureEnv => {
            let from: usize = tys[..i].iter().map(|&t| str_slots(tcx, t)).sum();
            return to[from..from + str_slots(tcx, tys[i])].to_vec();
        }
        AggregateKind::Adt {
            adt, variant: None, ..
        } => {
            let class = tcx.adt(*adt).as_class().expect("a class");
            let field = &class.fields[i];
            field_form(tcx, field.declared_in, field)
        }
        _ => StrForm::Part,
    };
    fixed(str_forms(tcx, tys[i], form))
}

/// For each slot of `ty`, whether it is in the value itself, not behind a pointer.
fn own_slots(tcx: &enrang_hir::Tcx, ty: Ty) -> Vec<bool> {
    match tcx.kind(ty) {
        TyKind::Ref(t) if tcx.kind(t) == TyKind::Str => vec![true],
        TyKind::Nullable(t) => own_slots(tcx, t),
        TyKind::Tuple(parts) => (tcx.list(parts).iter())
            .flat_map(|&t| own_slots(tcx, t))
            .collect(),
        _ => vec![false; str_slots(tcx, ty)],
    }
}

impl Typed {
    pub fn ty(&self, tcx: &enrang_hir::Tcx, p: Place) -> Ty {
        let found = self.body.place_ty(tcx, p);
        found.map_or(tcx.common().error, |t| t.ty)
    }

    /// The forms of the value at `p`.
    pub fn place_forms(&self, tcx: &enrang_hir::Tcx, p: Place) -> Forms {
        let mut flow = Flow::new(tcx);
        for f in &self.forms {
            flow.push(f.iter().copied());
        }
        flow.forms(&flow.place(&self.body, p).0)
    }

    /// Every place a `DropGlue` drops.
    pub fn drops(&self) -> Vec<Place> {
        let all = self.body.blocks.iter().flat_map(|b| &b.stmts);
        let mut out: Vec<Place> = all
            .filter_map(|st| match st.kind {
                StatementKind::DropGlue(p) => Some(p),
                _ => None,
            })
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// Every type the body names besides its locals'.
    pub fn named_tys(&self, tcx: &enrang_hir::Tcx) -> BTreeSet<Ty> {
        let mut out = BTreeSet::new();
        let mut consts = Vec::new();
        for block in self.body.blocks.iter() {
            for st in &block.stmts {
                match &st.kind {
                    StatementKind::Assign { value, .. } => match value {
                        Rvalue::Cast(_, _, t) | Rvalue::Aggregate(AggregateKind::Fixed(t), _) => {
                            out.insert(*t);
                        }
                        Rvalue::Aggregate(AggregateKind::Adt { adt, args, .. }, _) => {
                            out.insert(tcx.mk_adt(*adt, &tcx.list(*args)));
                        }
                        _ => {}
                    },
                    StatementKind::SetTable { class, .. } => {
                        out.insert(*class);
                    }
                    StatementKind::Intrinsic {
                        kind: IntrinsicKind::AllocArray(t) | IntrinsicKind::SliceFromRaw(t),
                        ..
                    } => {
                        out.insert(*t);
                    }
                    _ => {}
                }
                let mut kind = st.kind.clone();
                crate::subst::statement_operands(&mut kind, &mut |op| consts.push(op.clone()));
            }
            let mut kind = block.term.kind.clone();
            crate::subst::terminator_operands(&mut kind, &mut |op| consts.push(op.clone()));
        }
        out.extend(consts.iter().filter_map(|op| match op {
            Operand::Const(c) => Some(c.ty),
            _ => None,
        }));
        out
    }
}

/// Gives parameter `p` a variable of its own where a `&string` it holds may get another
/// form than the caller gave it: where the body rebinds it, as `p = p.slice(0, 1)` or
/// its default does, or borrows `p`, so that another function may. A caller that leaves
/// `p` to its default gives nothing to take.
fn own_variable(tcx: &enrang_hir::Tcx, body: &mut Body, p: Local) {
    let decl = body.locals[p].clone();
    if !own_slots(tcx, decl.ty).contains(&true) {
        return;
    }
    let own = |to: Place| to.local == p && !body.has_deref(to);
    let changes = |st: &Statement| match &st.kind {
        StatementKind::Assign { dest, .. } if own(*dest) => true,
        StatementKind::Assign {
            value: Rvalue::Ref { place, .. } | Rvalue::AddrOf(place),
            ..
        } => own(*place),
        _ => false,
    };
    let set = |t: &Terminator| matches!(t.kind, TerminatorKind::Call { dest, .. } if own(dest));
    if !(body.blocks.iter()).any(|b| b.stmts.iter().any(changes) || set(&b.term)) {
        return;
    }
    let mut given = Statement::new(StatementKind::Nop, decl.span);
    let value = match tcx.kind(decl.ty) {
        TyKind::Ref(_) => Operand::Copy(p.into()),
        _ => Operand::Move(p.into()),
    };
    let kind = LocalKind::User;
    let own = body.locals.push(LocalDecl { kind, ..decl });
    visit_places_mut(body, &mut |_, place| {
        if place.local == p {
            place.local = own;
        }
    });
    given.kind = StatementKind::Assign {
        dest: own.into(),
        value: Rvalue::Use(value),
    };
    let needed = supplied_from(tcx, body, p);
    let entry = &mut body.blocks[BlockId::ENTRY];
    let Some(needed) = needed else {
        entry.stmts.insert(0, given);
        return;
    };
    let block = |stmts, term| Block {
        stmts,
        term: Terminator::new(term, decl.span),
    };
    let rest = std::mem::replace(entry, block(Vec::new(), TerminatorKind::Return));
    let rest = body.blocks.push(rest);
    let take = body
        .blocks
        .push(block(vec![given], TerminatorKind::Goto(rest)));
    // The number of those supplied is the last argument (A:967).
    let count = Local(body.arg_count);
    let isize = tcx.common().isize;
    let needed = Operand::constant(ConstValue::Int(needed as u128, isize), isize);
    let left_out = body.locals.push(LocalDecl::new(
        tcx.common().bool,
        LocalKind::Temp,
        decl.span,
    ));
    let test = StatementKind::Assign {
        dest: left_out.into(),
        value: Rvalue::Binary(BinOp::Lt, Operand::Copy(count.into()), needed),
    };
    body.blocks[BlockId::ENTRY] = block(
        vec![Statement::new(test, decl.span)],
        TerminatorKind::Switch {
            value: Operand::Move(left_out.into()),
            arms: vec![(0, take)],
            otherwise: Some(rest),
        },
    );
}

/// How many parameters a call supplies at least when it supplies `p`, one with a
/// default.
fn supplied_from(tcx: &enrang_hir::Tcx, body: &Body, p: Local) -> Option<usize> {
    let enrang_mir::BodyOwner::Fn(def) = body.owner else {
        return None;
    };
    let n = (p.0 as usize).checked_sub(usize::from(tcx.takes_this(def)))?;
    let param = tcx.sig(def).params.get(n.checked_sub(1)?)?;
    param.has_default.then_some(n)
}

/// Rewrites a body whose slots are decided.
struct Convert<'f, 't> {
    flow: &'f mut Flow<'t>,
    body: Body,
    forms: Vec<Forms>,
    out: Vec<Statement>,
    like: Statement,
}

impl Convert<'_, '_> {
    fn push(&mut self, kind: StatementKind) {
        let mut st = self.like.clone();
        st.kind = kind;
        self.out.push(st);
    }

    /// A new temporary of type `ty` in `forms`.
    fn temp(&mut self, ty: Ty, forms: Forms) -> Local {
        self.flow.push(forms.iter().copied());
        self.forms.push(forms);
        let decl = LocalDecl::new(ty, LocalKind::Temp, self.like.span);
        self.body.locals.push(decl)
    }

    fn assign(&mut self, dest: impl Into<Place>, value: Rvalue) {
        let dest = dest.into();
        self.push(StatementKind::Assign { dest, value });
    }

    /// `op` in the forms `want`.
    fn operand(&mut self, op: Operand, want: &Forms) -> Res<Operand> {
        let ty = match &op {
            Operand::Const(c) => c.ty,
            Operand::Copy(p) | Operand::Move(p) => {
                let found = self.body.place_ty(self.flow.tcx, *p);
                found.map_or(self.flow.tcx.common().error, |t| t.ty)
            }
        };
        let have = self.flow.forms(&self.flow.operand(&self.body, &op));
        if have == *want {
            return Ok(op);
        }
        self.may(&have, want)?;
        let t = self.temp(ty, want.clone());
        self.assign(t, Rvalue::Convert(ConvKind::StringForm, op));
        Ok(Operand::Move(t.into()))
    }

    /// `p` through the whole string, or the part of one, that a `&string` which may
    /// hold either has when `st` uses it.
    fn settle(&mut self, st: Option<&StatementKind>, p: Place) -> Place {
        let Some((k, slot)) = self.flow.through(&self.body, p) else {
            return p;
        };
        if self.flow.form(slot) != StrForm::Either {
            return p;
        }
        let projs = self.body.projs(p).to_vec();
        let form = match reads_part(st, p, projs.get(k + 1)) {
            true => StrForm::Part,
            false => StrForm::Whole,
        };
        let held = self.body.place(p.local, &projs[..k]);
        let string = self.flow.tcx.mk_ref(self.flow.tcx.common().str);
        let t = self.temp(string, vec![form]);
        self.assign(
            t,
            Rvalue::Convert(ConvKind::StringForm, Operand::Copy(held)),
        );
        self.body.place(t, &projs[k..])
    }

    fn may(&self, have: &Forms, want: &Forms) -> Res<()> {
        let grows = |(&a, &b)| (a, b) == (StrForm::Part, StrForm::Whole);
        match have.iter().zip(want).any(grows) {
            true => internal("a part of a string where a whole one goes"),
            false => Ok(()),
        }
    }

    fn place_forms(&self, p: Place) -> Forms {
        self.flow.forms(&self.flow.place(&self.body, p).0)
    }

    fn operands(&mut self, ops: Vec<Operand>, want: &[Forms]) -> Res<Vec<Operand>> {
        let each = ops.into_iter().zip(want);
        each.map(|(op, want)| self.operand(op, want)).collect()
    }
}

impl Mono<'_> {
    /// Decides the form of each `&string` of `body`, called as `sig` says, and
    /// converts where two meet.
    pub fn infer_forms(&mut self, mut body: Body, sig: &Sig) -> Res<Typed> {
        let tcx = self.tcx;
        for i in 0..sig.params.len() {
            own_variable(tcx, &mut body, Local::new(i + 1));
        }
        let mut flow = Flow::new(tcx);
        flow.push(sig.forms.ret.iter().copied());
        for forms in &sig.forms.params {
            flow.push(forms.iter().copied());
        }
        flow.given = flow.part.len();
        for d in body.locals.iter().skip(sig.params.len() + 1) {
            flow.push(std::iter::repeat_n(StrForm::Whole, str_slots(tcx, d.ty)));
        }
        flow.need[flow.given..].fill(false);
        if flow.part.is_empty() {
            let forms = vec![Vec::new(); body.locals.len()];
            return Ok(Typed { body, forms });
        }
        for block in body.blocks.iter() {
            for st in &block.stmts {
                flow.uses(&body, Some(&st.kind), statement_places(&st.kind));
                self.flow_statement(&mut flow, &body, &st.kind);
            }
            flow.uses(&body, None, terminator_places(&block.term.kind));
            self.flow_terminator(&mut flow, &body, &block.term.kind)?;
        }
        flow.solve();
        let differs = |&(n, f): &(Node, StrForm)| flow.form(n) != f;
        if flow.fixed.iter().any(differs) {
            return internal("a `&string` in another form than its place");
        }
        self.convert(flow, body)
    }

    fn flow_statement(&self, flow: &mut Flow, body: &Body, st: &StatementKind) {
        let tcx = self.tcx;
        match st {
            StatementKind::Assign { dest, value } => {
                let to = flow.place(body, *dest).0;
                let ty = body
                    .place_ty(tcx, *dest)
                    .map_or(tcx.common().error, |t| t.ty);
                match value {
                    Rvalue::Ref { place, .. } if is_text(tcx, body, *place) => {
                        let text = flow.place(body, *place).1;
                        flow.flow(&[text], &to);
                    }
                    Rvalue::Ref { place, .. } | Rvalue::AddrOf(place) => {
                        let nodes = flow.place(body, *place).0;
                        flow.tie(&nodes, &to);
                    }
                    Rvalue::Use(op) | Rvalue::Convert(_, op) | Rvalue::Cast(_, op, _) => {
                        let from = flow.operand(body, op);
                        if from.len() == to.len() {
                            flow.copy(ty, &from, &to);
                        } else {
                            flow.flow(&vec![PART; to.len()], &to);
                        }
                    }
                    Rvalue::Aggregate(kind, ops) => {
                        let tys: Vec<Ty> = ops.iter().map(|op| operand_ty(tcx, body, op)).collect();
                        for (i, (op, &ty)) in ops.iter().zip(&tys).enumerate() {
                            let from = flow.operand(body, op);
                            let part = part_nodes(tcx, kind, &tys, i, &to);
                            flow.copy(ty, &from, &part);
                            // What an arrow does with a variable is not seen here.
                            if *kind == AggregateKind::ClosureEnv {
                                part.iter().for_each(|&n| flow.needs(n));
                                flow.behind(ty, &from);
                            }
                        }
                    }
                    _ => {}
                }
            }
            StatementKind::Intrinsic { kind, args, dest } => {
                let from: Vec<Vec<Node>> = args.iter().map(|a| flow.operand(body, a)).collect();
                let to = dest.map_or(Vec::new(), |d| flow.place(body, d).0);
                match kind {
                    IntrinsicKind::ReadUnaligned | IntrinsicKind::VolatileRead => {
                        let ty = dest.and_then(|d| body.place_ty(tcx, d));
                        if let Some(t) = ty {
                            flow.copy(t.ty, &from[0], &to);
                        }
                    }
                    IntrinsicKind::WriteUnaligned | IntrinsicKind::VolatileWrite => {
                        let ty = operand_ty(tcx, body, &args[1]);
                        flow.copy(ty, &from[1], &from[0]);
                    }
                    IntrinsicKind::MemCopy | IntrinsicKind::MemCopyOverlap => {
                        flow.tie(&from[0], &from[1]);
                    }
                    _ => {
                        for nodes in from.iter().chain([&to]) {
                            flow.tie(nodes, &vec![PART; nodes.len()]);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// What a call takes and gives, its receiver as `this` is there.
    fn callee_forms(&self, body: &Body, callee: &Callee, args: &[Operand]) -> Res<Option<Rc<Sig>>> {
        let tcx = self.tcx;
        let row = |ty: Ty| match tcx.kind(ty) {
            TyKind::FnPtr(_, s) | TyKind::Closure(s) => {
                let s = tcx.fn_sig(s);
                let params = s.params.iter().map(|p| p.0).collect();
                Some(Rc::new(Sig::with(params, s.ret, row_forms(tcx, &s))))
            }
            _ => None,
        };
        Ok(match callee {
            Callee::Inst(i) => Some(self.sig(*i)),
            Callee::Virtual { method, .. } => {
                let mut sig = self.decl_sig(*method);
                sig.params[0] = operand_ty(tcx, body, &args[0]);
                Some(Rc::new(sig))
            }
            Callee::FnPtr(op) => row(operand_ty(tcx, body, op)),
            Callee::ClosureLocal(l) => row(body.locals[*l].ty),
            Callee::Foreign(_) => None,
            _ => return internal("a call that was not resolved"),
        })
    }

    fn flow_terminator(&self, flow: &mut Flow, body: &Body, term: &TerminatorKind) -> Res<()> {
        let TerminatorKind::Call {
            callee, args, dest, ..
        } = term
        else {
            return Ok(());
        };
        let from: Vec<Vec<Node>> = args.iter().map(|a| flow.operand(body, a)).collect();
        let to = flow.place(body, *dest).0;
        let Some(sig) = self.callee_forms(body, callee, args)? else {
            for nodes in from.iter().chain([&to]) {
                flow.tie(nodes, &vec![PART; nodes.len()]);
            }
            return Ok(());
        };
        let Some(at) = param_indices(args, sig.params.len(), sig.takes_this) else {
            return internal("a call given the wrong number of arguments");
        };
        for (nodes, k) in from.iter().zip(at) {
            flow.copy(sig.params[k], nodes, &fixed(sig.forms.params[k].clone()));
        }
        flow.copy(sig.ret, &fixed(sig.forms.ret.clone()), &to);
        Ok(())
    }

    fn convert(&mut self, mut flow: Flow, mut body: Body) -> Res<Typed> {
        let tcx = self.tcx;
        let blocks = std::mem::replace(&mut body.blocks, enrang_base::IdVec::new());
        let forms = (body.locals.iter_enumerated())
            .map(|(l, _)| flow.forms(&flow.local(&body, l)))
            .collect();
        let nothing = Statement::new(StatementKind::Nop, body.span);
        let mut c = Convert {
            flow: &mut flow,
            body,
            forms,
            out: Vec::new(),
            like: nothing,
        };
        let n = blocks.len();
        let mut done: Vec<Block> = Vec::new();
        let mut edges: Vec<Block> = Vec::new();
        for block in blocks {
            for st in block.stmts {
                c.like = st.clone();
                let kind = self.convert_statement(&mut c, st.kind)?;
                c.push(kind);
            }
            let mut term = block.term;
            c.like.span = term.span;
            c.like.region = term.region;
            terminator_places_mut(&mut term.kind, &mut |p| *p = c.settle(None, *p));
            let mut edge = None;
            if let TerminatorKind::Call {
                callee,
                args,
                dest,
                next,
            } = &mut term.kind
                && let Some(sig) = self.callee_forms(&c.body, callee, args)?
            {
                let at = param_indices(args, sig.params.len(), sig.takes_this);
                let at = at.expect("checked");
                for (k, arg) in at.into_iter().zip(args.iter_mut()) {
                    let op = c.operand(arg.clone(), &sig.forms.params[k])?;
                    *arg = op;
                }
                let want = c.place_forms(*dest);
                if want != sig.forms.ret
                    && let Some(after) = *next
                {
                    c.may(&sig.forms.ret, &want)?;
                    let made = c.temp(sig.ret, sig.forms.ret.clone());
                    let call = std::mem::take(&mut c.out);
                    let op = Operand::Move(made.into());
                    c.assign(*dest, Rvalue::Convert(ConvKind::StringForm, op));
                    *dest = made.into();
                    *next = Some(BlockId::new(n + edges.len()));
                    edge = Some(Block {
                        stmts: std::mem::replace(&mut c.out, call),
                        term: Terminator::new(TerminatorKind::Goto(after), term.span),
                    });
                }
            }
            edges.extend(edge);
            let stmts = std::mem::take(&mut c.out);
            done.push(Block { stmts, term });
        }
        done.extend(edges);
        let Convert {
            mut body, forms, ..
        } = c;
        for b in done {
            body.blocks.push(b);
        }
        debug_assert!(body.locals.len() == forms.len(), "{}", tcx.ty_count());
        Ok(Typed { body, forms })
    }

    fn convert_statement(&self, c: &mut Convert, mut st: StatementKind) -> Res<StatementKind> {
        let tcx = self.tcx;
        if let StatementKind::Assign { value, .. } = &mut st
            && let Rvalue::Ref { place, .. } = value
            && let Some((k, slot)) = c.flow.through(&c.body, *place)
            && k + 1 == c.body.projs(*place).len()
            && c.flow.form(slot) == StrForm::Either
        {
            // Whoever has the reference made here, as a caller given it back, may need
            // the string whole.
            let projs = c.body.projs(*place)[..k].to_vec();
            *value = Rvalue::Use(Operand::Copy(c.body.place(place.local, &projs)));
        }
        let as_it_was = st.clone();
        statement_places_mut(&mut st, &mut |p| *p = c.settle(Some(&as_it_was), *p));
        let (dest, value) = match st {
            StatementKind::Assign { dest, value } => (dest, value),
            StatementKind::Intrinsic {
                kind,
                mut args,
                dest,
            } => {
                if let IntrinsicKind::WriteUnaligned | IntrinsicKind::VolatileWrite = kind {
                    let to = c.flow.forms(&c.flow.operand(&c.body, &args[0]));
                    args[1] = c.operand(args[1].clone(), &to)?;
                }
                return Ok(StatementKind::Intrinsic { kind, args, dest });
            }
            st => return Ok(st),
        };
        let want = c.place_forms(dest);
        let value = match value {
            Rvalue::Use(op) => {
                let have = c.flow.forms(&c.flow.operand(&c.body, &op));
                match have == want {
                    true => Rvalue::Use(op),
                    false => Rvalue::Use(c.operand(op, &want)?),
                }
            }
            // A part of a whole string: the borrow first, then its two words.
            Rvalue::Ref { place, .. } if tcx.kind(c.ty(place)) == TyKind::Str => {
                let (_, text) = c.flow.place(&c.body, place);
                let have = c.flow.forms(&[text]);
                match have == want {
                    true => value,
                    false => {
                        let t = c.temp(tcx.mk_ref(tcx.common().str), have);
                        c.assign(t, value);
                        Rvalue::Use(c.operand(Operand::Move(t.into()), &want)?)
                    }
                }
            }
            Rvalue::Aggregate(kind, ops) => {
                let tys: Vec<Ty> = (ops.iter())
                    .map(|op| operand_ty(tcx, &c.body, op))
                    .collect();
                let to = fixed(want);
                let each: Vec<Forms> = (0..ops.len())
                    .map(|i| c.flow.forms(&part_nodes(tcx, &kind, &tys, i, &to)))
                    .collect();
                Rvalue::Aggregate(kind, c.operands(ops, &each)?)
            }
            value => value,
        };
        Ok(StatementKind::Assign { dest, value })
    }

    // -----------------------------------------------------------------------------
    // Function values.

    /// Gives each closure its code, called in the row its type declares and with
    /// an environment in the forms it is captured in.
    pub fn closures(&mut self, inst: &Instance, typed: &mut Typed) -> Res<()> {
        let tcx = self.tcx;
        for b in typed.body.blocks.indices() {
            for i in 0..typed.body.blocks[b].stmts.len() {
                let StatementKind::Assign { dest, value } =
                    typed.body.blocks[b].stmts[i].kind.clone()
                else {
                    continue;
                };
                let (func, env) = match value {
                    Rvalue::ClosureValue { func, env } => (func, Some(env)),
                    Rvalue::ArrowFn(k) => (ClosureFn::Arrow(k), None),
                    _ => continue,
                };
                let ty = typed.ty(tcx, dest);
                let (TyKind::FnPtr(_, s) | TyKind::Closure(s)) = tcx.kind(ty) else {
                    return internal("a function value of no function type");
                };
                let sig = tcx.fn_sig(s);
                let mut forms = row_forms(tcx, &sig);
                let mut made = plain(tcx, inst.owner);
                made.args = match inst.owner {
                    // Its class's type arguments are in the class itself.
                    enrang_mir::BodyOwner::Shim(ShimKind::ImplicitCtor { class }) => {
                        match tcx.kind(class) {
                            TyKind::Adt(_, args) => args,
                            _ => inst.args,
                        }
                    }
                    _ => inst.args,
                };
                match (func, env) {
                    (ClosureFn::Arrow(k), env) => {
                        let Some(owner) = inst.owner.source(tcx) else {
                            return internal("an arrow in a shim");
                        };
                        made.owner = match env {
                            Some(_) => enrang_mir::BodyOwner::Arrow(owner, k),
                            None => enrang_mir::BodyOwner::Shim(ShimKind::ArrowAsFn(owner, k)),
                        };
                    }
                    (ClosureFn::Named(f), _) => {
                        let mut row: Vec<Ty> = sig.params.iter().map(|p| p.0).collect();
                        row.push(sig.ret);
                        made.args = tcx.intern_list(&row);
                        made.owner = enrang_mir::BodyOwner::Shim(ShimKind::FnAsClosure(f));
                    }
                    (ClosureFn::FnValue, Some(env)) => {
                        let fields = typed.ty(tcx, env);
                        let TyKind::Tuple(parts) = tcx.kind(fields) else {
                            return internal("an `fn` value's closure holds none");
                        };
                        let of = tcx.list(parts)[0];
                        made.args = tcx.empty_list();
                        made.owner = enrang_mir::BodyOwner::Shim(ShimKind::FnValueAsClosure(of));
                    }
                    _ => continue,
                }
                if let Some(env) = env {
                    forms.params.insert(0, typed.place_forms(tcx, env));
                }
                made.forms = Some(forms);
                let id = self.instance(made)?;
                let value = match env {
                    Some(env) => Rvalue::ClosureValue {
                        func: ClosureFn::Inst(id),
                        env,
                    },
                    None => Rvalue::Use(Operand::Const(Box::new(enrang_mir::Constant {
                        kind: ConstKind::Inst(id),
                        ty,
                    }))),
                };
                typed.body.blocks[b].stmts[i].kind = StatementKind::Assign { dest, value };
            }
        }
        Ok(())
    }

    /// Passes each closure to a parameter whose row has other `&string` forms
    /// through an adapter, a closure on the stack that holds it (S:1647): where the
    /// call passes it, where it is made present for a parameter that may be null, or
    /// where it is reborrowed into a slot of that row (`c ? f : g`).
    pub fn adapt_closures(&mut self, typed: &mut Typed) -> Res<()> {
        let tcx = self.tcx;
        for b in typed.body.blocks.indices() {
            for mut st in std::mem::take(&mut typed.body.blocks[b].stmts) {
                let at = (st.span, st.region);
                if let StatementKind::Assign { dest, value } = &mut st.kind {
                    let to = typed.ty(tcx, *dest);
                    match value {
                        Rvalue::Aggregate(AggregateKind::Present, ops) => {
                            if let TyKind::Nullable(to) = tcx.kind(to) {
                                self.adapt(typed, b, at, &mut ops[0], to)?;
                            }
                        }
                        Rvalue::ClosureReborrow(place) => {
                            let mut op = Operand::Copy(*place);
                            self.adapt(typed, b, at, &mut op, to)?;
                            if op != Operand::Copy(*place) {
                                *value = Rvalue::Use(op);
                            }
                        }
                        _ => {}
                    }
                }
                typed.body.blocks[b].stmts.push(st);
            }
            let term = &typed.body.blocks[b].term;
            let at = (term.span, term.region);
            let TerminatorKind::Call { callee, args, .. } = &term.kind else {
                continue;
            };
            if !(args.iter()).any(|op| row_of(tcx, operand_ty(tcx, &typed.body, op)).is_some()) {
                continue;
            }
            let Some(sig) = self.callee_forms(&typed.body, callee, args)? else {
                continue;
            };
            let params = param_indices(args, sig.params.len(), sig.takes_this);
            let mut args = args.clone();
            for (k, arg) in params.expect("checked").into_iter().zip(&mut args) {
                self.adapt(typed, b, at, arg, sig.params[k])?;
            }
            if let TerminatorKind::Call { args: old, .. } = &mut typed.body.blocks[b].term.kind {
                *old = args;
            }
        }
        Ok(())
    }

    /// Makes `op`, when it is a closure of another row than `to`'s, the adapter
    /// that calls it, made at the end of block `b`.
    fn adapt(
        &mut self,
        typed: &mut Typed,
        b: BlockId,
        (span, region): (Span, Option<enrang_mir::RegionId>),
        op: &mut Operand,
        to: Ty,
    ) -> Res<()> {
        let tcx = self.tcx;
        let from = operand_ty(tcx, &typed.body, op);
        let (Some(have), Some(mut forms)) = (row_of(tcx, from), row_of(tcx, to)) else {
            return Ok(());
        };
        if have == forms {
            return Ok(());
        }
        if !matches!(tcx.kind(from), TyKind::Closure(_)) {
            // Phase 3 compares the rows below `| null` for equality (EN0615).
            return internal("a closure or `null` where one with another row goes");
        }
        let mut local = |ty| {
            typed.forms.push(Vec::new());
            let decl = LocalDecl::new(ty, LocalKind::Temp, Span::DUMMY);
            Place::from(typed.body.locals.push(decl))
        };
        let (env, made) = (local(tcx.mk_tuple(&[from])), local(to));
        forms.params.insert(0, Vec::new());
        let adapter = enrang_mir::BodyOwner::Shim(ShimKind::StringFormEnv { from, to });
        let func = ClosureFn::Inst(self.instance(Instance {
            forms: Some(forms),
            ..plain(tcx, adapter)
        })?);
        let held = std::mem::replace(op, Operand::Move(made));
        for (dest, value) in [
            (
                env,
                Rvalue::Aggregate(AggregateKind::ClosureEnv, vec![held]),
            ),
            (made, Rvalue::ClosureValue { func, env }),
        ] {
            typed.body.blocks[b].stmts.push(Statement {
                kind: StatementKind::Assign { dest, value },
                span,
                region,
            });
        }
        Ok(())
    }

    /// The code of `f` as an `fn` value, or an `InterruptHandler`, of type `ty`.
    pub fn fn_value(&mut self, f: enrang_hir::FnRef, ty: Ty) -> Res<enrang_mir::InstanceId> {
        if matches!(self.tcx.kind(ty), TyKind::Adt(a, _) if self.tcx.is_lang_adt(a, LangItem::InterruptHandler))
        {
            return self.func(f.def, f.args);
        }
        let TyKind::FnPtr(_, s) = self.tcx.kind(ty) else {
            return internal(format!("a function as a `{}`", self.tcx.ty_string(ty)));
        };
        let sig = self.tcx.fn_sig(s);
        let params: Vec<Ty> = sig.params.iter().map(|p| p.0).collect();
        let forms = row_forms(self.tcx, &sig);
        self.adapted(f, &params, sig.ret, forms)
    }

    /// An instance that runs `f` and is called with `params` and `forms`: `f`
    /// itself, or an adapter.
    pub fn adapted(
        &mut self,
        f: enrang_hir::FnRef,
        params: &[Ty],
        ret: Ty,
        forms: SigForms,
    ) -> Res<enrang_mir::InstanceId> {
        let tcx = self.tcx;
        let found = self.resolve(f, params.first().copied(), false)?;
        let as_it_is = |sig: &Sig| {
            // An object is one of its base's where it is.
            let object = |a, b| matches!((tcx.kind(a), tcx.kind(b)), (TyKind::Ref(a), TyKind::Ref(b)) if self.chain(b).contains(&a));
            let same = |a: &[Ty], b: &[Ty]| {
                let same = |(&a, &b)| tcx.same_ignoring_rows(a, b) || object(a, b);
                a.len() == b.len() && a.iter().zip(b).all(same)
            };
            same(&sig.params, params) && same(&[sig.ret], &[ret]) && sig.forms == forms
        };
        if let crate::resolve::Found::Fn(g) = found
            && !self.moves_this(g.def)
            && as_it_is(&self.decl_sig(g))
        {
            return self.func(g.def, g.args);
        }
        let mut list = params.to_vec();
        list.push(ret);
        self.instance(Instance {
            args: tcx.intern_list(&list),
            forms: Some(forms),
            ..plain(tcx, enrang_mir::BodyOwner::Shim(ShimKind::StringForm(f)))
        })
    }
}

impl Convert<'_, '_> {
    fn ty(&self, p: Place) -> Ty {
        let found = self.body.place_ty(self.flow.tcx, p);
        found.map_or(self.flow.tcx.common().error, |t| t.ty)
    }
}

/// The forms a closure of type `ty`, or one that may be `null`, is called with.
fn row_of(tcx: &enrang_hir::Tcx, ty: Ty) -> Option<SigForms> {
    match tcx.kind(ty) {
        TyKind::Nullable(t) => row_of(tcx, t),
        TyKind::Closure(sig) => Some(row_forms(tcx, &tcx.fn_sig(sig))),
        _ => None,
    }
}

fn is_text(tcx: &enrang_hir::Tcx, body: &Body, p: Place) -> bool {
    (body.place_ty(tcx, p)).is_some_and(|t| tcx.kind(t.ty) == TyKind::Str)
}

pub fn operand_ty(tcx: &enrang_hir::Tcx, body: &Body, op: &Operand) -> Ty {
    match op {
        Operand::Const(c) => c.ty,
        Operand::Copy(p) | Operand::Move(p) => {
            let found = body.place_ty(tcx, *p);
            found.map_or(tcx.common().error, |t| t.ty)
        }
    }
}
