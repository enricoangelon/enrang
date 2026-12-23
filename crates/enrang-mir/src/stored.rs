//! The checks on code read from an interface file (ARCHITECTURE 2.5, 6.8). No front end
//! typed it, so everything a later phase takes for granted of code this compiler built
//! is asked of it here: what the verifier asks, with every type known; the `unsafe`
//! boundary (EN0801, EN0803, EN0907); what the code may see and name (EN0308, EN0311);
//! how an object is made (EN0433, EN0445, EN0447, EN0448); and that arguments,
//! constants, closures and drops are what their types say.
//!
//! Where a type may stand, bounds and what satisfies an interface are phase 2's rules,
//! asked by `enrang_sema` of the same code, and phase 3 runs over it as over any other.
//!
//! These checks find a file that was damaged, edited, or made by something that is not
//! this compiler. They are no wall against its author: stored code may use `unsafe`, as
//! any code may, and nothing checks what that does.

use std::cell::OnceCell;

use enrang_base::{BitSet, Idx};
use enrang_hir::{
    Abi, AdtId, BodyOwner as Parent, ClassModifier, ConstTree, ConstValue, ConvKind, DefId,
    DefKind, FieldIdx, FnPtrSig, FnRef, IntrinsicKind, LangItem, ModuleId, ParamEnv, ParamId,
    Receiver, Tcx, Ty, TyKind, Vis,
};

use crate::body::{
    AggregateKind, BinOp, Bodies, Body, BodyOwner, BorrowOrigin, Callee, ClosureFn, ConstKind,
    Constant, DropOrigin, FormCall, LocalKind, MirPhase, Operand, Place, Proj, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind,
};
use crate::cfg::Cfg;
use crate::dataflow::{DataflowAnalysis, GenKill, GenKillAnalysis, Results, solve};
use crate::ids::{BlockId, Local, Point};
use crate::proj::{PlaceTy, statement_places, terminator_places};
use crate::verify::{builtin, callee_types, initialised, operands, verify_as};

/// What is wrong, as a predicate whose subject is the code: "writes through a raw
/// pointer outside `unsafe`".
type Check = Result<(), String>;

/// Checks `b`, a function's body or an arrow's in it, against the declarations `tcx`
/// has. `bodies` are all its module's.
pub fn check_stored(tcx: &Tcx, b: &Body, bodies: &Bodies) -> Check {
    let (BodyOwner::Fn(owner) | BodyOwner::Arrow(Parent::Fn(owner), _)) = b.owner else {
        return Err("belongs to no function".to_owned());
    };
    if b.phase != MirPhase::Built {
        return Err("is no code to check".to_owned());
    }
    if let Err(errors) = verify_as(tcx, b, true) {
        return Err(format!(
            "breaks the code's own rules: {}",
            errors[0].message
        ));
    }
    let sig = tcx.sig(owner);
    let data = tcx.def(owner);
    let c = Checker {
        tcx,
        b,
        bodies,
        env: ParamEnv {
            bounds: sig.where_bounds.clone(),
        },
        owner,
        module: data.module,
        class: data.parent.and_then(|p| tcx.adt_of(p)),
        cfg: Cfg::new(b),
        tables: OnceCell::new(),
    };
    c.locals()?;
    c.acyclic()?;
    c.loops()?;
    c.storage()?;
    c.parameters()?;
    c.defaults()?;
    for (id, block) in b.blocks.iter_enumerated() {
        for (i, st) in block.stmts.iter().enumerate() {
            c.statement(Point::new(id, i), st)?;
        }
        c.terminator(id)?;
    }
    Ok(())
}

/// An item as messages about stored code name it.
pub fn shown_name(tcx: &Tcx, d: DefId) -> String {
    let path = &tcx.def(d).path;
    let segments: Vec<&str> = path.segments.iter().map(|s| s.as_str()).collect();
    match segments.split_last() {
        Some((&"#ctor", class)) => format!("the constructor of `{}`", class.join(".")),
        Some((&"#dtor", class)) => format!("the destructor of `{}`", class.join(".")),
        _ => format!("`{}`", segments.join(".")),
    }
}

struct Checker<'a> {
    tcx: &'a Tcx,
    b: &'a Body,
    bodies: &'a Bodies,
    env: ParamEnv,
    owner: DefId,
    module: ModuleId,
    /// The class or enum the code is in.
    class: Option<AdtId>,
    cfg: Cfg,
    tables: OnceCell<Results<GenKill<Tables>>>,
}

fn ensure(ok: bool, what: impl FnOnce() -> String) -> Check {
    if ok { Ok(()) } else { Err(what()) }
}

impl Checker<'_> {
    fn place_ty(&self, p: Place) -> Ty {
        let ty = self.b.place_ty(self.tcx, p);
        ty.expect("the verifier typed every place").ty
    }

    fn operand_ty(&self, op: &Operand) -> Ty {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_ty(*p),
            Operand::Const(c) => c.ty,
        }
    }

    fn shown(&self, t: Ty) -> String {
        self.tcx.ty_string(t)
    }

    fn name(&self, d: DefId) -> String {
        shown_name(self.tcx, d)
    }

    // -----------------------------------------------------------------------------
    // Types, locals and constants.

    fn locals(&self) -> Check {
        let (tcx, b) = (self.tcx, self.b);
        let count = match b.owner {
            BodyOwner::Fn(d) => {
                let sig = tcx.sig(d);
                let supplied = sig.params.iter().any(|p| p.has_default);
                let last = b.meta.defaults_count == supplied.then_some(Local(b.arg_count));
                ensure(last, || {
                    "does not count the arguments it was given".to_owned()
                })?;
                usize::from(tcx.takes_this(d)) + sig.params.len() + usize::from(supplied)
            }
            _ => {
                let env: Vec<Ty> = b.captures.iter().map(|c| c.ty).collect();
                let env = tcx.mk_ref(tcx.mk_tuple(&env));
                let ok = b.arg_count > 0
                    && b.locals[Local(1)].kind == LocalKind::ClosureEnv
                    && b.locals[Local(1)].ty == env;
                ensure(ok, || "does not hold what it captures".to_owned())?;
                b.arg_count as usize
            }
        };
        ensure(b.arg_count as usize == count, || {
            "takes other arguments".to_owned()
        })
    }

    /// No temporary is made from itself, through others or not: a report follows them
    /// back to what the source names.
    fn acyclic(&self) -> Check {
        let b = self.b;
        let is_temp = |l: Local| b.locals[l].kind == LocalKind::Temp;
        let mut needs: Vec<Vec<Local>> = vec![Vec::new(); b.locals.len()];
        let mut made = |dest: Place, from: &[Place]| {
            if dest.is_local() && is_temp(dest.local) {
                let from = from.iter().map(|p| p.local).filter(|&l| is_temp(l));
                needs[dest.local.index()].extend(from);
            }
        };
        for block in b.blocks.iter() {
            for st in &block.stmts {
                if let StatementKind::Assign { dest, .. } = &st.kind {
                    made(*dest, &statement_places(&st.kind)[1..]);
                }
            }
            if let TerminatorKind::Call { args, dest, .. } = &block.term.kind {
                let args: Vec<Place> = args.iter().filter_map(Operand::place).collect();
                made(*dest, &args);
            }
        }
        // Each that needs only what is known to end ends too, until nothing changes.
        let mut ends = vec![false; needs.len()];
        loop {
            let before = ends.clone();
            for (i, from) in needs.iter().enumerate() {
                ends[i] = ends[i] || from.iter().all(|l| ends[l.index()]);
            }
            if ends == before {
                return ensure(ends.iter().all(|&e| e), || {
                    "makes a value from itself".to_owned()
                });
            }
        }
    }

    /// The counter of a loop over borrowed elements starts at 0 before it and is one
    /// more after each, so no two turns are at the same element (ARCHITECTURE 5.4):
    /// it is written nowhere else.
    fn loops(&self) -> Check {
        let b = self.b;
        let isize = self.tcx.common().isize;
        let number = |op: &Operand, n: u128| matches!(op, Operand::Const(c) if c.kind == ConstKind::Value(ConstValue::Int(n, isize)));
        for l in &b.meta.loops {
            let bound = match &b.blocks[l.bind.block].stmts[l.bind.index as usize].kind {
                StatementKind::Assign {
                    value: Rvalue::Ref { place, .. },
                    ..
                } => b.projs(*place).last().copied(),
                _ => None,
            };
            let Some(Proj::Index(counter)) = bound else {
                return Err("has a loop over no elements".to_owned());
            };
            for (id, block) in b.blocks.iter_enumerated() {
                let stored = block.stmts.iter().filter_map(|st| match &st.kind {
                    StatementKind::Assign { dest, value } if dest.local == counter => Some(value),
                    _ => None,
                });
                for value in stored {
                    let ok = match value {
                        Rvalue::Use(op) => number(op, 0) && id == l.preheader,
                        Rvalue::Binary(BinOp::Add, i, one) => {
                            i.place() == Some(counter.into())
                                && number(one, 1)
                                && id == l.bind.block
                        }
                        _ => false,
                    };
                    ensure(ok, || "changes the counter of a loop".to_owned())?;
                }
            }
        }
        Ok(())
    }

    /// A local with a `StorageLive` is used only after it and before its `StorageDead`.
    /// One with none is a temporary, whose storage is the whole frame's.
    fn storage(&self) -> Check {
        let mut declared = BitSet::new(self.b.locals.len());
        for st in self.b.blocks.iter().flat_map(|block| &block.stmts) {
            if let StatementKind::StorageLive(l) = st.kind {
                declared.insert(l);
            }
        }
        let mut fine = true;
        solve(self.b, GenKill(Storage { declared })).visit(self.b, |at, live, _| {
            let (read, dest) = names(self.b, at);
            fine &= read.into_iter().chain(dest).all(|p| {
                live.contains(p.local)
                    && self.b.projs(p).iter().all(|proj| match proj {
                        Proj::Index(l) => live.contains(*l),
                        _ => true,
                    })
            });
        });
        ensure(fine, || "uses a variable outside its block".to_owned())
    }

    /// A parameter a call may leave out is used only where the call gave it or its
    /// default was stored.
    fn parameters(&self) -> Check {
        let b = self.b;
        let Some(count) = b.meta.defaults_count else {
            return Ok(());
        };
        let sig = self.tcx.sig(self.owner);
        let first = 1 + usize::from(self.tcx.takes_this(self.owner));
        let mut optional = BitSet::new(b.locals.len());
        for i in (0..sig.params.len()).filter(|&i| sig.params[i].has_default) {
            optional.insert(Local::new(first + i));
        }
        let mut fine = true;
        let given = Given {
            b,
            optional: &optional,
            count,
            first,
        };
        solve(b, given).visit(b, |at, given, _| {
            let (read, dest) = names(b, at);
            fine &= read.iter().all(|p| given.contains(p.local))
                && dest
                    .is_none_or(|p| p.local != count && (p.is_local() || given.contains(p.local)));
        });
        ensure(fine, || {
            "uses a parameter that a call may leave out".to_owned()
        })
    }

    /// Every field of an object whose value its class gives has it when the constructor
    /// returns.
    fn defaults(&self) -> Check {
        let (tcx, b) = (self.tcx, self.b);
        let class = self.class.and_then(|c| tcx.adt(c).as_class());
        let Some(class) = class.filter(|_| {
            b.owner == BodyOwner::Fn(self.owner) && tcx.def(self.owner).kind == DefKind::Ctor
        }) else {
            return Ok(());
        };
        let given: Vec<usize> = (class.own_from as usize..class.fields.len())
            .filter(|&i| class.fields[i].has_default || tcx.has_type_default(class.fields[i].ty))
            .collect();
        let mut unset = None;
        initialised(b, class.fields.len()).visit(b, |at, set, _| {
            let returns = b.stmt_at(at).is_none()
                && matches!(b.blocks[at.block].term.kind, TerminatorKind::Return);
            let reads = |f: usize| {
                names(b, at).0.iter().any(|&p| {
                    p.local == Local(1)
                        && matches!(b.projs(p), [Proj::Deref, Proj::Field(g), ..] if g.index() == f)
                })
            };
            let lost = |&&f: &&usize| !set.contains(FieldIdx::new(f)) && (returns || reads(f));
            unset = unset.or(given.iter().find(lost).copied());
        });
        ensure(unset.is_none(), || {
            let name = unset.map(|f| class.fields[f].name.to_string());
            format!(
                "leaves the field `{}` without its value",
                name.unwrap_or_default()
            )
        })
    }

    fn constant(&self, c: &Constant, region: bool) -> Check {
        let tcx = self.tcx;
        let ConstKind::Value(value) = c.kind else {
            return Ok(());
        };
        let ok = match value {
            ConstValue::FnAddr(f) => {
                match tcx.def(f.def).kind {
                    DefKind::DeclareFn => self.named(f)?,
                    _ => self.callable(f)?,
                }
                let handler = tcx.def(f.def).attrs.interrupt.is_some();
                match tcx.kind(c.ty) {
                    TyKind::Adt(a, _) => handler && tcx.is_lang_adt(a, LangItem::InterruptHandler),
                    TyKind::FnPtr(abi, sig) => {
                        let sig = tcx.fn_sig(sig);
                        let unsafety = self.needs_unsafe(f.def);
                        !handler
                            && abi == tcx.sig(f.def).abi
                            && (sig.unsafety || !unsafety)
                            && self.same_sig(f, &sig)
                    }
                    _ => false,
                }
            }
            ConstValue::StaticAddr(d) => {
                let data = tcx.def(d);
                self.sees_item(d)?;
                let of = tcx.item_ty(d);
                let target = match tcx.kind(c.ty) {
                    TyKind::Ref(t) | TyKind::Raw(t) => Some(t),
                    _ => None,
                };
                match data.kind {
                    DefKind::Static => {
                        ensure(region, || {
                            format!("uses {}, an `unsafe let`, outside `unsafe`", self.name(d))
                        })?;
                        of.is_some() && of == target
                    }
                    // Its own value when that is a reference, else a borrow of it.
                    DefKind::Const => match tcx.kind(c.ty) {
                        TyKind::Ref(_) => of == Some(c.ty) || (of.is_some() && of == target),
                        _ => false,
                    },
                    _ => false,
                }
            }
            ConstValue::Overridden(_) => {
                tcx.kind(c.ty) == TyKind::Bool && tcx.def(self.owner).kind == DefKind::Ctor
            }
            // A number or a text, which is read only at its own type.
            _ => true,
        };
        ensure(ok, || {
            format!("holds a constant that is no `{}`", self.shown(c.ty))
        })
    }

    /// Whether `f` at its type arguments has the parameters and the result of `sig`.
    fn same_sig(&self, f: FnRef, sig: &FnPtrSig) -> bool {
        let tcx = self.tcx;
        let own = tcx.sig(f.def);
        let (params, args) = (tcx.all_params(own.generics), tcx.list(f.args));
        let at = |t: Ty| tcx.subst(t, &params, &args);
        params.len() == args.len()
            && !tcx.takes_this(f.def)
            && own.params.len() == sig.params.len()
            && (own.params.iter().zip(&sig.params))
                .all(|(p, s)| tcx.same_ignoring_rows(at(p.ty), s.0))
            && tcx.same_ignoring_rows(at(own.ret), sig.ret)
    }

    // -----------------------------------------------------------------------------
    // Names: what the code sees and what needs `unsafe`.

    fn sees_item(&self, d: DefId) -> Check {
        let tcx = self.tcx;
        let data = tcx.def(d);
        let seen = match data.parent.and_then(|p| tcx.adt_of(p)) {
            Some(adt) => tcx.sees(data.vis, adt, self.module, self.class),
            None => data.vis == Vis::Public || data.module == self.module,
        };
        ensure(seen, || {
            format!("uses {}, which it can't see", self.name(d))
        })
    }

    /// A function the code sees.
    fn named(&self, f: FnRef) -> Check {
        self.sees_item(f.def)?;
        ensure(self.tcx.sig_opt(f.def).is_some(), || {
            format!("calls {}, which is no function", self.name(f.def))
        })
    }

    /// A function with code.
    fn callable(&self, f: FnRef) -> Check {
        self.named(f)?;
        let data = self.tcx.def(f.def);
        let code = data.flags.has_body || self.tcx.module(data.module).library;
        ensure(code && !self.is_member(f), || {
            format!("calls {}, which has no code", self.name(f.def))
        })
    }

    /// Whether `f` is an interface's member, which its implementer's code stands for.
    fn is_member(&self, f: FnRef) -> bool {
        let parent = self.tcx.def(f.def).parent.and_then(|p| self.tcx.adt_of(p));
        parent.is_some_and(|a| self.tcx.adt(a).is_interface())
    }

    fn needs_unsafe(&self, d: DefId) -> bool {
        let data = self.tcx.def(d);
        self.tcx.sig(d).unsafety
            || !data.attrs.requires.is_empty()
            || data.kind == DefKind::DeclareFn
    }

    /// The parts of `p`: each field is one the code sees, and a raw pointer is followed
    /// only in `unsafe`.
    fn place(&self, p: Place, region: bool, how: &str) -> Check {
        let tcx = self.tcx;
        let mut pt = PlaceTy::of(self.b.locals[p.local].ty);
        for &proj in self.b.projs(p) {
            match (proj, tcx.kind(pt.ty)) {
                (Proj::Deref, TyKind::Raw(_)) => ensure(region, || {
                    format!("{how} through a raw pointer outside `unsafe`")
                })?,
                (Proj::Field(f), TyKind::Adt(adt, _)) if pt.variant.is_none() => {
                    self.field(adt, f)?
                }
                _ => {}
            }
            pt = pt.project(tcx, proj).expect("a typed place");
        }
        Ok(())
    }

    fn field(&self, adt: AdtId, f: FieldIdx) -> Check {
        let tcx = self.tcx;
        let Some(field) = tcx
            .adt(adt)
            .as_class()
            .and_then(|c| c.fields.get(f.index()))
        else {
            return Ok(());
        };
        ensure(
            tcx.sees(field.vis, field.declared_in, self.module, self.class),
            || {
                let class = self.name(tcx.adt(adt).def);
                format!(
                    "uses the field `{}` of {class}, which it can't see",
                    field.name
                )
            },
        )
    }

    // -----------------------------------------------------------------------------
    // Statements.

    fn operand(&self, op: &Operand, region: bool) -> Check {
        match op {
            Operand::Copy(p) => {
                let t = self.place_ty(*p);
                ensure(self.tcx.is_copy(t, &self.env), || {
                    format!("copies a `{}`, which only moves", self.shown(t))
                })
            }
            Operand::Move(_) => Ok(()),
            Operand::Const(c) => self.constant(c, region),
        }
    }

    fn statement(&self, at: Point, st: &Statement) -> Check {
        let (tcx, b) = (self.tcx, self.b);
        let region = st.region.is_some();
        let (read, dest) = names(b, at);
        for p in read {
            self.place(p, region, "reads")?;
        }
        if let Some(p) = dest {
            self.place(p, region, "writes")?;
        }
        for op in operands(Some(&st.kind), None) {
            self.operand(op, region)?;
        }
        match &st.kind {
            StatementKind::Assign { dest, value } => self.rvalue(at, value, self.place_ty(*dest)),
            StatementKind::CheckBounds { len, .. } => ensure(self.fresh_length(at, len), || {
                "checks an index against an old length".to_owned()
            }),
            StatementKind::Drop(p, DropOrigin::Scope) => {
                // A `move` method drops the object it took.
                let taken = b.owner == BodyOwner::Fn(self.owner)
                    && tcx.sig(self.owner).receiver == Some(Receiver::Move)
                    && b.projs(*p) == [Proj::Deref]
                    && p.local == Local(1);
                ensure(p.is_local() || taken, || {
                    "drops a value that is not its own".to_owned()
                })
            }
            StatementKind::Drop(p, DropOrigin::Assign) => {
                // The checks of the store come between, with the lengths they read.
                let next = &b.blocks[at.block].stmts[at.index as usize + 1..];
                let next = next.iter().find(|s| {
                    let length = matches!(&s.kind, StatementKind::Assign { dest, value: Rvalue::Len(_) } if dest != p && dest.is_local());
                    !is_check(s) && !length
                });
                let assigned = matches!(next.map(|s| &s.kind),
                    Some(StatementKind::Assign { dest, .. }) if dest == p);
                ensure(assigned, || "drops a value it does not replace".to_owned())
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                let own = matches!(
                    b.locals[*l].kind,
                    LocalKind::User | LocalKind::Temp | LocalKind::HiddenLoop(_)
                );
                ensure(own, || "ends an argument before the function".to_owned())
            }
            StatementKind::Intrinsic { kind, args, dest } => {
                let args: Vec<Ty> = args.iter().map(|a| self.operand_ty(a)).collect();
                let dest = dest.map_or(tcx.common().void, |d| self.place_ty(d));
                ensure(self.intrinsic(*kind, &args, dest), || {
                    format!("uses `{}` at types it does not take", kind.name())
                })
            }
            StatementKind::Asm(_) => ensure(region, || "runs `asm` outside `unsafe`".to_owned()),
            _ => Ok(()),
        }
    }

    /// Whether `len`, which the check at `at` compares an index with, was read where
    /// nothing since could have changed it: with nothing but stores to other whole
    /// locals after it, in the same block or in the head of the loop whose element
    /// this is.
    fn fresh_length(&self, at: Point, len: &Operand) -> bool {
        let b = self.b;
        let Some(len) = len.place().filter(|p| p.is_local()).map(|p| p.local) else {
            return true;
        };
        // What ran before `at`: its own block's statements, then the only block it
        // comes from by a jump.
        let own = &b.blocks[at.block].stmts[..at.index as usize];
        let head = match self.cfg.preds[at.block][..] {
            [head] if matches!(b.blocks[head].term.kind, TerminatorKind::Switch { .. }) => {
                &b.blocks[head].stmts[..]
            }
            _ => &[],
        };
        let mut stored = BitSet::new(b.locals.len());
        for st in own.iter().rev().chain(head.iter().rev()) {
            match &st.kind {
                StatementKind::Assign { dest, value } if *dest == Place::local(len) => {
                    let Rvalue::Len(of) = value else { return false };
                    let mut projs = b.projs(*of).iter();
                    return !stored.contains(of.local)
                        && projs.all(|p| !matches!(p, Proj::Index(i) if stored.contains(*i)));
                }
                StatementKind::Assign { dest, .. } if !dest.is_local() => return false,
                StatementKind::Assign { dest, .. } => {
                    stored.insert(dest.local);
                }
                StatementKind::StorageLive(_) => {}
                _ if is_check(st) => {}
                _ => return false,
            }
        }
        false
    }

    fn rvalue(&self, at: Point, value: &Rvalue, dt: Ty) -> Check {
        let tcx = self.tcx;
        match value {
            Rvalue::Unary(op, x) => {
                let t = tcx.kind(self.operand_ty(x));
                let ok = match op {
                    crate::body::UnOp::Not => t == TyKind::Bool,
                    crate::body::UnOp::BitNot => matches!(t, TyKind::Int(_)),
                    crate::body::UnOp::Neg => matches!(t, TyKind::Float(_)),
                };
                ensure(ok, || {
                    format!("computes with a `{}`", self.shown(self.operand_ty(x)))
                })
            }
            Rvalue::CheckedNeg(x) | Rvalue::Checked(_, x, _) => {
                let t = self.operand_ty(x);
                ensure(matches!(tcx.kind(t), TyKind::Int(_)), || {
                    format!("computes with a `{}`", self.shown(t))
                })
            }
            Rvalue::Binary(op, x, _) => {
                let t = self.operand_ty(x);
                let scalar = match tcx.kind(t) {
                    TyKind::Int(_) | TyKind::Float(_) => true,
                    TyKind::Bool | TyKind::Raw(_) | TyKind::FnPtr(..) => op.is_comparison(),
                    TyKind::Adt(a, _) => {
                        op.is_comparison()
                            && tcx.adt(a).as_enum().is_some_and(|e| e.is_payload_free())
                    }
                    _ => false,
                };
                ensure(scalar, || format!("computes with a `{}`", self.shown(t)))
            }
            Rvalue::Aggregate(AggregateKind::Adt { adt, variant, .. }, ops) => {
                ensure(variant.is_some() || self.of_const(at, dt, ops), || {
                    format!(
                        "makes a {} with no constructor",
                        self.name(tcx.adt(*adt).def)
                    )
                })
            }
            Rvalue::ClosureValue { func, env } => {
                let TyKind::Closure(sig) = tcx.kind(dt) else {
                    return Err("makes a closure of another type".to_owned());
                };
                let sig = tcx.fn_sig(sig);
                let env = self.place_ty(*env);
                let ok = match func {
                    ClosureFn::Arrow(a) => self.arrow_fits(*a, Some(env), &sig),
                    ClosureFn::Named(f) => {
                        self.callable(*f)?;
                        !self.needs_unsafe(f.def)
                            && env == tcx.mk_tuple(&[])
                            && self.same_sig(*f, &sig)
                    }
                    ClosureFn::FnValue => match tcx.kind(env) {
                        TyKind::Tuple(l) => matches!(tcx.list(l)[..],
                            [t] if matches!(tcx.kind(t), TyKind::FnPtr(Abi::Enrang, s) if !tcx.fn_sig(s).unsafety)),
                        _ => false,
                    },
                    ClosureFn::Inst(_) => false,
                };
                ensure(ok, || {
                    "makes a closure of code that does not fit it".to_owned()
                })
            }
            Rvalue::ArrowFn(a) => {
                let ok = match tcx.kind(dt) {
                    TyKind::FnPtr(Abi::Enrang, sig) => self.arrow_fits(*a, None, &tcx.fn_sig(sig)),
                    _ => false,
                };
                ensure(ok, || {
                    "names an arrow that does not fit its type".to_owned()
                })
            }
            Rvalue::Use(Operand::Const(c))
                if matches!(c.kind, ConstKind::Value(ConstValue::Overridden(_))) =>
            {
                Err("reads which fields a class below sets".to_owned())
            }
            _ => Ok(()),
        }
    }

    /// Whether the object of the type `ty` made of `ops` is the value of a `const` the
    /// code sees, or a part of one: a `const` is read by making its value.
    fn of_const(&self, at: Point, ty: Ty, ops: &[Operand]) -> bool {
        let tcx = self.tcx;
        let has = |d: DefId| match (tcx.const_value(d), tcx.item_ty(d)) {
            (Some(tree), Some(t)) => self.has_part(at, (tree, t), ty, ops),
            _ => false,
        };
        let consts = tcx.defs().filter(|(_, data)| data.kind == DefKind::Const);
        (consts.map(|(d, _)| d)).any(|d| self.sees_item(d).is_ok() && has(d))
    }

    /// Whether `ops` are the fields of an object of the type `ty` in the value `tree`.
    fn has_part(&self, at: Point, (tree, t): (&ConstTree, Ty), ty: Ty, ops: &[Operand]) -> bool {
        let tcx = self.tcx;
        let is_it = matches!(tree, ConstTree::Adt { variant: None, fields, .. }
            if tcx.same_ignoring_rows(t, ty) && self.are_parts(at, fields, ops));
        is_it
            || match (tree, tcx.kind(t)) {
                (ConstTree::Array(parts), TyKind::Fixed(e, _)) => {
                    (parts.iter()).any(|part| self.has_part(at, (part, e), ty, ops))
                }
                (ConstTree::Present(part), TyKind::Nullable(t)) => {
                    self.has_part(at, (part, t), ty, ops)
                }
                (ConstTree::Tuple(parts), TyKind::Tuple(l)) => (parts.iter().zip(&tcx.list(l)[..]))
                    .any(|(part, &t)| self.has_part(at, (part, t), ty, ops)),
                (ConstTree::Object(parts), TyKind::Object(shape)) => (parts.iter())
                    .zip(&tcx.shape(shape).fields)
                    .any(|(part, f)| self.has_part(at, (part, f.1), ty, ops)),
                (
                    ConstTree::Adt {
                        adt,
                        variant,
                        fields,
                    },
                    TyKind::Adt(_, args),
                ) => fields.iter().enumerate().any(|(i, part)| {
                    let t = tcx.field_ty(*adt, *variant, FieldIdx::new(i), args);
                    self.has_part(at, (part, t), ty, ops)
                }),
                _ => false,
            }
    }

    fn are_parts(&self, at: Point, trees: &[ConstTree], ops: &[Operand]) -> bool {
        trees.len() == ops.len() && (trees.iter().zip(ops)).all(|(t, op)| self.is_part(at, t, op))
    }

    /// Whether the operand `op` of the statement at `at` holds the value `tree`.
    fn is_part(&self, at: Point, tree: &ConstTree, op: &Operand) -> bool {
        if let Operand::Const(c) = op {
            return matches!((tree, &c.kind), (ConstTree::Scalar(v), ConstKind::Value(w)) if v == w);
        }
        let local = op.place().filter(|p| p.is_local()).map(|p| p.local);
        let Some((at, value)) = local.and_then(|l| self.stored(at, l)) else {
            return false;
        };
        match (value, tree) {
            (Rvalue::Use(op), _) => self.is_part(at, tree, op),
            (Rvalue::Aggregate(AggregateKind::Null, _), ConstTree::Null) => true,
            (Rvalue::Aggregate(AggregateKind::Present, ops), ConstTree::Present(part)) => {
                self.are_parts(at, std::slice::from_ref(part), ops)
            }
            (Rvalue::Aggregate(AggregateKind::Fixed(_), ops), ConstTree::Array(parts))
            | (Rvalue::Aggregate(AggregateKind::Tuple, ops), ConstTree::Tuple(parts))
            | (Rvalue::Aggregate(AggregateKind::Object(_), ops), ConstTree::Object(parts)) => {
                self.are_parts(at, parts, ops)
            }
            (
                Rvalue::Aggregate(AggregateKind::Adt { adt, variant, .. }, ops),
                ConstTree::Adt {
                    adt: a,
                    variant: v,
                    fields,
                },
            ) => adt == a && variant == v && self.are_parts(at, fields, ops),
            _ => false,
        }
    }

    /// Whether arrow `a` of this function has the environment `env`, or captures
    /// nothing, and the parameters and the result of `sig`.
    fn arrow_fits(&self, a: enrang_hir::ArrowId, env: Option<Ty>, sig: &FnPtrSig) -> bool {
        let tcx = self.tcx;
        let Some(body) = self
            .bodies
            .get(&BodyOwner::Arrow(Parent::Fn(self.owner), a))
        else {
            return false;
        };
        let captures: Vec<Ty> = body.captures.iter().map(|c| c.ty).collect();
        let env_ok = match env {
            Some(env) => env == tcx.mk_tuple(&captures),
            None => captures.is_empty(),
        };
        let own: Vec<Ty> = body.args().skip(1).map(|l| body.locals[l].ty).collect();
        env_ok
            && own.len() == sig.params.len()
            && (own.iter().zip(&sig.params)).all(|(&t, s)| tcx.same_ignoring_rows(t, s.0))
            && tcx.same_ignoring_rows(body.ret_ty(), sig.ret)
    }

    /// Whether some declaration of the intrinsic `kind`, all the library's, takes `args`
    /// and gives `ret`.
    fn intrinsic(&self, kind: IntrinsicKind, args: &[Ty], ret: Ty) -> bool {
        let tcx = self.tcx;
        let c = tcx.common();
        match kind {
            IntrinsicKind::SizeOf(_) | IntrinsicKind::AlignOf(_) | IntrinsicKind::OffsetOf(..) => {
                return args.is_empty() && ret == c.usize;
            }
            IntrinsicKind::CpuHas(_) => return args.is_empty() && ret == c.bool,
            IntrinsicKind::AllocArray(t) => {
                return args.iter().all(|&e| tcx.same_ignoring_rows(e, t))
                    && ret == tcx.mk_array(t);
            }
            _ => {}
        }
        tcx.defs().any(|(d, data)| {
            let named = data.attrs.intrinsic == Some(kind.name());
            named && tcx.module(data.module).library && {
                let sig = tcx.sig(d);
                let params = tcx.all_params(sig.generics);
                let mut pats: Vec<Ty> = sig.params.iter().map(|p| p.ty).chain([sig.ret]).collect();
                let mut tys = args.to_vec();
                tys.push(ret);
                if tcx.takes_this(d) {
                    let this = builtin(tcx, crate::decls::self_ty(tcx, d));
                    // A number or a raw pointer is passed itself, and the address of
                    // anything else.
                    let own = matches!(tys.first().map(|&t| tcx.kind(t)), Some(TyKind::Ref(_)));
                    pats.insert(0, if own { tcx.mk_ref(this) } else { this });
                }
                tcx.match_types(&params, &pats, &tys)
                    .is_some_and(|binding| {
                        let bound = |p: ParamId, b| match tcx.bound(b) {
                            enrang_hir::Bound::Iface { adt, .. } => {
                                let at =
                                    params.iter().position(|&q| q == p).and_then(|i| binding[i]);
                                match tcx.adt(*adt).as_interface().and_then(|i| i.sealed) {
                                    Some(item) => {
                                        at.is_some_and(|t| tcx.sealed_implements(item, t))
                                    }
                                    None => true,
                                }
                            }
                            _ => true,
                        };
                        let first = binding.first().copied().flatten();
                        (sig.where_bounds.iter()).all(|(p, bs)| bs.iter().all(|&b| bound(*p, b)))
                            && kind.name().kind(data.name(), first) == Some(kind)
                    })
            }
        })
    }

    // -----------------------------------------------------------------------------
    // Calls and construction.

    fn terminator(&self, id: BlockId) -> Check {
        let (tcx, b) = (self.tcx, self.b);
        let term = &b.blocks[id].term;
        let region = term.region.is_some();
        let (read, dest) = names(b, b.terminator_point(id));
        for p in read {
            self.place(p, region, "reads")?;
        }
        if let Some(p) = dest {
            self.place(p, region, "writes")?;
        }
        for op in operands(None, Some(&term.kind)) {
            self.operand(op, region)?;
        }
        let (callee, args) = match &term.kind {
            TerminatorKind::Call { callee, args, .. } => (callee, args),
            TerminatorKind::Switch {
                otherwise: None, ..
            } => {
                return Err("goes nowhere for some value".to_owned());
            }
            _ => return Ok(()),
        };
        let unsafe_call = |d: DefId| {
            ensure(region || !self.needs_unsafe(d), || {
                format!("calls {} outside `unsafe`", self.name(d))
            })
        };
        match callee {
            Callee::Fn(f) | Callee::Virtual { method: f, .. } => {
                match callee {
                    Callee::Virtual { .. } => self.named(*f)?,
                    _ if self.is_member(*f) => self.named(*f)?,
                    _ => self.callable(*f)?,
                }
                unsafe_call(f.def)?;
                let data = tcx.def(f.def);
                ensure(data.attrs.interrupt.is_none(), || {
                    format!("calls {}, an `@interrupt` function", self.name(f.def))
                })?;
                ensure(data.kind != DefKind::Dtor, || {
                    "calls a destructor".to_owned()
                })?;
            }
            Callee::Foreign(f) => {
                self.sees_item(f.def)?;
                unsafe_call(f.def)?;
                let declared = tcx.def(f.def).kind == DefKind::DeclareFn;
                ensure(declared && f.abi == tcx.sig(f.def).abi, || {
                    format!("calls {} as a foreign function", self.name(f.def))
                })?;
            }
            Callee::FnPtr(op) => {
                let safe = match tcx.kind(self.operand_ty(op)) {
                    TyKind::FnPtr(abi, sig) => abi == Abi::Enrang && !tcx.fn_sig(sig).unsafety,
                    _ => false,
                };
                ensure(region || safe, || {
                    "calls an `unsafe` function pointer outside `unsafe`".to_owned()
                })?;
            }
            Callee::Form(FormCall::Expect { .. })
            | Callee::FormParts {
                form: FormCall::Expect { .. },
                ..
            } => return Err("holds a test".to_owned()),
            Callee::Inst(_) => return Err("calls code no source names".to_owned()),
            _ => {}
        }
        self.arguments(callee, args)?;
        self.construction(id, callee, args)
    }

    /// As many arguments as the callee takes; the verifier compared their types.
    fn arguments(&self, callee: &Callee, args: &[Operand]) -> Check {
        let tcx = self.tcx;
        let what = || "calls a function with other arguments".to_owned();
        match callee {
            Callee::NamedFill { .. } | Callee::ImplicitCtor { .. } => {
                return ensure(args.len() == 1, what);
            }
            Callee::Form(_) | Callee::FormParts { .. } => return Ok(()),
            _ => {}
        }
        let (Some(params), Some(_)) = callee_types(tcx, self.b, callee, args) else {
            return Err(what());
        };
        let mut want = params.len();
        if let Callee::Fn(f) | Callee::Virtual { method: f, .. } = callee
            && tcx.sig(f.def).params.iter().any(|p| p.has_default)
        {
            // The parameters supplied, then how many those are.
            let this = usize::from(tcx.takes_this(f.def));
            let given = match args.last() {
                Some(Operand::Const(c)) => match c.kind {
                    ConstKind::Value(ConstValue::Int(n, t)) if t == tcx.common().isize => Some(n),
                    _ => None,
                },
                _ => None,
            };
            let sig = tcx.sig(f.def);
            let ok = given.is_some_and(|n| {
                n <= sig.params.len() as u128 && n >= sig.required_params() as u128
            });
            ensure(ok, what)?;
            want = this + given.unwrap_or_default() as usize + 1;
        }
        ensure(args.len() == want, what)
    }

    /// The class of `t`.
    fn class_of(&self, t: Ty) -> Option<AdtId> {
        match self.tcx.kind(t) {
            TyKind::Adt(a, _) if self.tcx.adt(a).is_class() => Some(a),
            _ => None,
        }
    }

    /// The class, `adt` or one it extends, whose constructor makes an `adt`.
    fn ctor_class(&self, adt: AdtId) -> Option<AdtId> {
        let mut cur = Some(adt);
        while let Some(c) = cur {
            if self.tcx.declares_ctor(c) {
                return Some(c);
            }
            let base = self.tcx.adt(c).as_class().and_then(|c| c.base);
            cur = base.and_then(|b| self.class_of(b));
        }
        None
    }

    /// What was stored last into the whole local `l` in the block of `at`, before it.
    fn stored(&self, at: Point, l: Local) -> Option<(Point, &Rvalue)> {
        let before = &self.b.blocks[at.block].stmts[..at.index as usize];
        (before.iter().enumerate().rev()).find_map(|(i, s)| match &s.kind {
            StatementKind::Assign { dest, value } if *dest == Place::local(l) => {
                Some((Point::new(at.block, i), value))
            }
            _ => None,
        })
    }

    /// The object a constructor is given: `&object`, upcast to a base's or not, or its
    /// address, taken in the storage it still has, and whether it was borrowed as a new
    /// object is.
    fn object(&self, id: BlockId, args: &[Operand]) -> Option<(Place, bool)> {
        let end = self.b.terminator_point(id);
        let mut at = end;
        let mut l = args.first()?.place().filter(|p| p.is_local())?.local;
        let (object, borrowed) = loop {
            let (p, value) = self.stored(at, l)?;
            at = p;
            match value {
                Rvalue::Convert(ConvKind::Upcast, op) => {
                    l = op.place().filter(|p| p.is_local())?.local;
                }
                Rvalue::Ref { place, origin, .. } => {
                    break (*place, *origin == BorrowOrigin::AutoBorrow);
                }
                Rvalue::AddrOf(place) => break (*place, true),
                _ => return None,
            }
        };
        let since = &self.b.blocks[id].stmts[at.index as usize..end.index as usize];
        let moved = since.iter().any(|st| {
            matches!(st.kind, StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if l == object.local)
        });
        (!moved).then_some((object, borrowed))
    }

    /// The call block `id` ends with, as a constructor's: the callee, and its object.
    fn ctor_call(&self, id: BlockId) -> Option<(&Callee, Place)> {
        match &self.b.blocks[id].term.kind {
            TerminatorKind::Call { callee, args, .. } => Some((callee, self.object(id, args)?.0)),
            _ => None,
        }
    }

    /// How an object is made (SPEC 4.3): a whole local of a class that is not
    /// `abstract`, its table set first; then the constructor of the nearest class that
    /// declares one, after the implicit one of the classes below it; or a named form,
    /// of a class with no constructor, whose left-out fields have defaults and whose
    /// others are stored next. In a constructor, the same of its base, on `this`.
    fn construction(&self, id: BlockId, callee: &Callee, args: &[Operand]) -> Check {
        let (tcx, b) = (self.tcx, self.b);
        let declared = match callee {
            Callee::Fn(f) if tcx.def(f.def).kind == DefKind::Ctor => {
                Some(tcx.def(f.def).parent.and_then(|p| tcx.adt_of(p)))
            }
            Callee::NamedFill { .. } | Callee::ImplicitCtor { .. } => None,
            _ => return Ok(()),
        };
        let wrong = || "makes an object in no way a class allows".to_owned();
        let (object, borrowed) = self.object(id, args).ok_or_else(wrong)?;
        let ty = self.place_ty(object);
        // `super(...)` makes the part of `this` its base declares.
        let on_this = object.local == Local(1) && b.projs(object) == [Proj::Deref];
        let class = match on_this {
            true => {
                ensure(tcx.def(self.owner).kind == DefKind::Ctor, wrong)?;
                let base = self.class.and_then(|c| tcx.adt(c).as_class()?.base);
                base.and_then(|b| self.class_of(b)).ok_or_else(wrong)?
            }
            false => {
                ensure(object.is_local() && borrowed, wrong)?;
                match self.class_of(ty) {
                    Some(c) => c,
                    // `new Box<T>(v)` and the like, whose classes the library writes.
                    None => {
                        let lang = tcx.lang_class_of(ty).map(|(a, _)| a);
                        return ensure(declared.is_some_and(|d| d == lang), wrong);
                    }
                }
            }
        };
        let data = tcx.adt(class).as_class().expect("a class");
        if !on_this {
            ensure(data.modifier != ClassModifier::Abstract, || {
                format!("makes a `{}`, which is `abstract`", self.shown(ty))
            })?;
            let named = matches!(callee, Callee::NamedFill { .. });
            if data.hidden_table && !named {
                ensure(self.table_set(id, object), || {
                    format!("makes a `{}` with no method table", self.shown(ty))
                })?;
            }
        }
        let maker = self.ctor_class(class);
        // Whether the implicit constructor of `class` on `object` ends block `p`.
        let implicit = |p: BlockId| {
            self.ctor_call(p).is_some_and(|(c, place)| {
                place == object
                    && matches!(c, Callee::ImplicitCtor { class: t } if self.class_of(*t) == Some(class))
            })
        };
        match callee {
            Callee::Fn(_) => {
                let maker = maker.ok_or_else(wrong)?;
                ensure(declared == Some(Some(maker)), wrong)?;
                let preds = &self.cfg.preds[id];
                let after = !preds.is_empty() && preds.iter().all(|&p| implicit(p));
                ensure(maker == class || after, wrong)
            }
            Callee::ImplicitCtor { class: t } => {
                ensure(
                    self.class_of(*t) == Some(class) && maker != Some(class),
                    wrong,
                )?;
                let Some(maker) = maker else { return Ok(()) };
                let next = b.blocks[id].term.kind.successors();
                let made = next.into_iter().all(|n| {
                    self.ctor_call(n).is_some_and(|(c, place)| {
                        let class = match c {
                            Callee::Fn(f) if tcx.def(f.def).kind == DefKind::Ctor => {
                                tcx.def(f.def).parent.and_then(|p| tcx.adt_of(p))
                            }
                            _ => None,
                        };
                        place == object && class == Some(maker)
                    })
                });
                ensure(made, wrong)
            }
            Callee::NamedFill { class: t, left_out } => {
                ensure(!on_this && *t == ty && maker.is_none(), wrong)?;
                let given: Vec<FieldIdx> = (0..data.fields.len())
                    .map(FieldIdx::new)
                    .filter(|f| !left_out.contains(f))
                    .collect();
                for f in left_out {
                    let field = data.fields.get(f.index()).ok_or_else(wrong)?;
                    let filled = field.has_default || tcx.has_type_default(field.ty);
                    ensure(filled, || {
                        format!(
                            "leaves out the field `{}`, which has no default",
                            field.name
                        )
                    })?;
                }
                let next = b.blocks[id].term.kind.successors();
                let stored = next.into_iter().all(|n| {
                    let mut left = given.clone();
                    for st in &b.blocks[n].stmts {
                        let StatementKind::Assign { dest, .. } = &st.kind else {
                            break;
                        };
                        match b.projs(*dest) {
                            [Proj::Field(f)] if dest.local == object.local => {
                                left.retain(|g| g != f)
                            }
                            _ => break,
                        }
                    }
                    left.is_empty()
                });
                ensure(stored, || {
                    format!("makes a `{}` with a field left out", self.shown(ty))
                })
            }
            _ => Ok(()),
        }
    }

    /// Whether the table of the new object `object` is set on every way to the end of
    /// block `id`.
    fn table_set(&self, id: BlockId, object: Place) -> bool {
        let end = Point::new(id, self.b.blocks[id].stmts.len());
        let tables = self.tables.get_or_init(|| solve(self.b, GenKill(Tables)));
        tables.before(self.b, end).contains(object.local)
    }
}

/// The locals that hold an object with its table, set since its storage began.
struct Tables;

impl GenKillAnalysis for Tables {
    type Idx = Local;
    const FORWARD: bool = true;
    const MUST: bool = true;

    fn domain_size(&self, b: &Body) -> usize {
        b.locals.len()
    }

    fn statement_effect(&self, set: &mut BitSet<Local>, st: &Statement, _at: Point) {
        match &st.kind {
            StatementKind::SetTable { place, .. } => {
                set.insert(place.local);
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                set.remove(*l);
            }
            StatementKind::Drop(p, _) => {
                set.remove(p.local);
            }
            _ => {}
        }
    }

    fn terminator_effect(&self, _: &mut BitSet<Local>, _: &Terminator, _at: Point) {}
}

/// The locals with a value as far as the caller goes: every one but a parameter the
/// call may leave out, which has one where the number of arguments says so and after a
/// store.
struct Given<'g> {
    b: &'g Body,
    optional: &'g BitSet<Local>,
    /// The local that holds the number of arguments given.
    count: Local,
    /// The first parameter's.
    first: usize,
}

impl DataflowAnalysis for Given<'_> {
    type Domain = BitSet<Local>;
    const FORWARD: bool = true;

    fn bottom(&self, b: &Body) -> BitSet<Local> {
        BitSet::full(b.locals.len())
    }

    fn entry(&self, b: &Body) -> BitSet<Local> {
        let mut set = BitSet::full(b.locals.len());
        for l in self.optional.iter() {
            set.remove(l);
        }
        set
    }

    fn join(&self, into: &mut BitSet<Local>, from: &BitSet<Local>) -> bool {
        into.intersect(from)
    }

    fn statement(&self, set: &mut BitSet<Local>, st: &Statement, _at: Point) {
        if let Some(dest) = statement_dest(&st.kind).filter(|p| p.is_local()) {
            set.insert(dest.local);
        }
    }

    fn terminator(&self, set: &mut BitSet<Local>, t: &Terminator, _at: Point) {
        if let Some(dest) = terminator_dest(&t.kind).filter(|p| p.is_local()) {
            set.insert(dest.local);
        }
    }

    fn edge(&self, set: &mut BitSet<Local>, from: BlockId, to: BlockId) {
        // `if (count < k)`: past its other branch the first `k` were given.
        let block = &self.b.blocks[from];
        let TerminatorKind::Switch {
            value: Operand::Move(less),
            arms,
            otherwise,
        } = &block.term.kind
        else {
            return;
        };
        let compared = block.stmts.iter().rev().find_map(|st| match &st.kind {
            StatementKind::Assign { dest, value } if dest == less => Some(value),
            _ => None,
        });
        if let Some(Rvalue::Binary(BinOp::Lt, Operand::Copy(n), Operand::Const(k))) = compared
            && *n == self.count.into()
            && let ConstKind::Value(ConstValue::Int(k, _)) = k.kind
            && arms[..] == [(0, to)]
            && *otherwise != Some(to)
        {
            for l in self
                .optional
                .iter()
                .filter(|l| ((l.index() - self.first) as u128) < k)
            {
                set.insert(l);
            }
        }
    }
}

/// The place a statement stores into.
fn statement_dest(st: &StatementKind) -> Option<Place> {
    match st {
        StatementKind::Assign { dest, .. } => Some(*dest),
        StatementKind::FieldInit { field, .. } => Some(*field),
        StatementKind::Intrinsic { dest, .. } | StatementKind::HostCall { dest, .. } => *dest,
        _ => None,
    }
}

/// The place a terminator stores into.
fn terminator_dest(t: &TerminatorKind) -> Option<Place> {
    match t {
        TerminatorKind::Call { dest, .. } => Some(*dest),
        _ => None,
    }
}

/// The places a point reads, and the one it stores into, which it may read too.
fn names(b: &Body, at: Point) -> (Vec<Place>, Option<Place>) {
    let (mut places, dest) = match b.stmt_at(at).map(|st| &st.kind) {
        Some(st) => (statement_places(st), statement_dest(st)),
        None => {
            let term = &b.blocks[at.block].term.kind;
            (terminator_places(term), terminator_dest(term))
        }
    };
    if let Some(at) = places.iter().position(|p| Some(*p) == dest) {
        places.remove(at);
    }
    (places, dest)
}

/// The locals whose storage lives on every path.
struct Storage {
    /// Those with a `StorageLive`.
    declared: BitSet<Local>,
}

impl GenKillAnalysis for Storage {
    type Idx = Local;
    const FORWARD: bool = true;
    const MUST: bool = true;

    fn domain_size(&self, b: &Body) -> usize {
        b.locals.len()
    }

    fn entry_set(&self, b: &Body, set: &mut BitSet<Local>) {
        for l in b.locals.indices().filter(|&l| !self.declared.contains(l)) {
            set.insert(l);
        }
    }

    fn statement_effect(&self, set: &mut BitSet<Local>, st: &Statement, _at: Point) {
        match st.kind {
            StatementKind::StorageLive(l) => {
                set.insert(l);
            }
            // A temporary's next turn of a loop begins where this one ends.
            StatementKind::StorageDead(l) if self.declared.contains(l) => {
                set.remove(l);
            }
            _ => {}
        }
    }

    fn terminator_effect(&self, _: &mut BitSet<Local>, _: &Terminator, _at: Point) {}
}

/// Whether `st` is a check directly before the statement it guards.
fn is_check(st: &Statement) -> bool {
    matches!(
        st.kind,
        StatementKind::CheckBounds { .. }
            | StatementKind::CheckTag { .. }
            | StatementKind::CheckClass { .. }
    )
}
