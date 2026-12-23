//! Tests (S:1744-1763; T:44-50; M4 plan b.6.1): each matcher written out where it
//! stands, `__eq<T>` and `__show<T>` for each type a matcher compares or shows, and
//! what the runner starts for a test. Values go to the runner through the library's
//! `ShowWriter`, which never allocates, as the records `program::frame` lists.

use enrang_base::Idx;
use enrang_hir::{
    CastKind, ConstValue, FnRef, IntTy, IntrinsicKind, LangItem, Matcher, TestItemKind, Ty, TyKind,
    VariantIdx, VariantValue,
};
use enrang_mir::{
    BinOp, BlockId, Body, BodyOwner, Callee, ConstKind, Local, Operand, Place, Proj, Rvalue,
    ShimKind, TerminatorKind,
};

use crate::emit::Emit;
use crate::program::{Shown, Site, frame};
use crate::worklist::{Mono, Res, internal, plain};

/// Where a check goes on: where it holds, and where it does not.
#[derive(Clone, Copy)]
struct Ways {
    yes: BlockId,
    no: BlockId,
}

impl Mono<'_> {
    // -----------------------------------------------------------------------------
    // `expect`.

    /// `expect(actual).matcher(args)`: goes on to `next` where it holds; where not,
    /// shows the values and ends the test.
    pub fn expect(
        &mut self,
        e: &mut Emit,
        (matcher, negated): (Matcher, bool),
        args: &[Operand],
        next: Option<BlockId>,
    ) -> Res<()> {
        let actual = self.pointee(e, &args[0])?;
        let site = self.site_of(e, matcher, negated, args);
        if let Matcher::Snapshot | Matcher::InlineSnapshot = matcher {
            // The runner compares it.
            self.send(e, actual, frame::SNAPSHOT, site)?;
            return self.to(e, next);
        }
        let ways = Ways {
            yes: e.block(),
            no: e.block(),
        };
        self.check(e, matcher, actual, &args[1..], ways)?;
        let (good, bad) = match negated {
            true => (ways.no, ways.yes),
            false => (ways.yes, ways.no),
        };
        e.go(good);
        self.to(e, next)?;
        e.go(bad);
        self.send(e, actual, frame::ACTUAL, site)?;
        if matcher != Matcher::Pattern {
            for (arg, role) in args[1..].iter().zip([frame::EXPECTED, frame::MARGIN]) {
                let value = self.pointee(e, arg)?;
                self.send(e, value, role, site)?;
            }
        }
        let (w, _) = self.message(e, frame::FAIL, 1, site)?;
        self.end_test(e, w)
    }

    /// The row of [`crate::MonoProgram::sites`] for one `expect`.
    fn site_of(&mut self, e: &Emit, matcher: Matcher, negated: bool, args: &[Operand]) -> u32 {
        let span = |op: &Operand| match op {
            Operand::Copy(p) | Operand::Move(p) => e.body.locals[p.local].span,
            Operand::Const(_) => e.span,
        };
        let text = match (matcher, args.get(1)) {
            (Matcher::InlineSnapshot, Some(op)) => constant_text(e, op),
            _ => None,
        };
        let actual = e.operand_ty(&args[0]);
        let TyKind::Ref(actual) = self.tcx.kind(actual) else {
            unreachable!("`expect` borrows what it checks")
        };
        self.out.sites.push(Site {
            matcher,
            negated,
            span: e.span,
            actual: span(&args[0]),
            args: args[1..].iter().map(span).collect(),
            nullable: (self.is_nullable(actual) && matcher != Matcher::Null)
                .then(|| self.tcx.ty_string(actual)),
            text: text.map(|id| self.tcx.str(id).to_string()),
        });
        self.out.sites.len() as u32 - 1
    }

    fn check(
        &mut self,
        e: &mut Emit,
        matcher: Matcher,
        actual: Place,
        args: &[Operand],
        ways: Ways,
    ) -> Res<()> {
        let Ways { yes, no } = ways;
        let mut given = Vec::new();
        if matcher != Matcher::Pattern {
            for arg in args {
                given.push(self.pointee(e, arg)?);
            }
        }
        match matcher {
            Matcher::Be => return self.same(e, actual, given[0], ways),
            Matcher::Pattern => {
                let is = e.hold(self.tcx.common().bool, Rvalue::Use(args[0].clone()));
                e.branch(is, ways);
                return Ok(());
            }
            Matcher::Null => {
                self.present(e, actual, yes);
                e.end(TerminatorKind::Goto(no));
                return Ok(());
            }
            _ => {}
        }
        // Nothing else holds of `null`.
        let x = self.present(e, actual, no);
        let mut rest = Vec::new();
        if !matches!(matcher, Matcher::Ok | Matcher::Err) {
            for &p in &given {
                rest.push(self.present(e, p, no));
            }
        }
        let c = self.tcx.common();
        let (bool, isize) = (c.bool, c.isize);
        let copy = Operand::Copy;
        let ty = e.ty(x);
        let is = match matcher {
            Matcher::True => e.hold(bool, Rvalue::Use(copy(x))),
            Matcher::False => {
                let is = e.hold(bool, Rvalue::Use(copy(x)));
                e.branch(is, Ways { yes: no, no: yes });
                return Ok(());
            }
            Matcher::Ok => return self.result(e, x, VariantIdx::OK, given.first(), ways),
            Matcher::Err => return self.result(e, x, VariantIdx::ERR, given.first(), ways),
            Matcher::Greater => return self.order(e, BinOp::Gt, x, rest[0], ways),
            Matcher::GreaterOrEqual => return self.order(e, BinOp::Ge, x, rest[0], ways),
            Matcher::Less => return self.order(e, BinOp::Lt, x, rest[0], ways),
            Matcher::LessOrEqual => return self.order(e, BinOp::Le, x, rest[0], ways),
            Matcher::CloseTo => {
                // The same infinity is close to itself, though their difference is NaN.
                let same = e.binary(BinOp::Eq, copy(x), copy(rest[0]), bool);
                let apart = e.block();
                e.branch(same, Ways { yes, no: apart });
                e.go(apart);
                for (a, b) in [(x, rest[0]), (rest[0], x)] {
                    let by = e.binary(BinOp::Sub, copy(a), copy(b), ty);
                    let near = e.binary(BinOp::Le, copy(by.into()), copy(rest[1]), bool);
                    e.unless(near, no);
                }
                e.end(TerminatorKind::Goto(yes));
                return Ok(());
            }
            Matcher::NaN => e.binary(BinOp::Ne, copy(x), copy(x), bool),
            Matcher::HasBits => {
                let bits = e.ty(rest[0]);
                let x = e.intrinsic(IntrinsicKind::ToBitsCanon, vec![copy(x)], bits);
                e.binary(BinOp::Eq, copy(x.into()), copy(rest[0]), bool)
            }
            Matcher::HasLength => {
                let n = match self.tcx.kind(ty) {
                    TyKind::Str => {
                        let len = e.field(x, self.lang_field(LangItem::Str, "len")?);
                        e.cast(CastKind::IntToInt, len, isize)
                    }
                    _ => e.hold(isize, Rvalue::Len(x)),
                };
                e.binary(BinOp::Eq, copy(n.into()), copy(rest[0]), bool)
            }
            Matcher::Contain if self.tcx.kind(ty) != TyKind::Str => {
                let mut done = Ok(());
                e.elements(x, false, |e, i| {
                    let part = e.proj(x, &[Proj::Index(i)]);
                    let next = e.block();
                    done = self.same(e, part, given[0], Ways { yes, no: next });
                    e.go(next);
                });
                e.end(TerminatorKind::Goto(no));
                return done;
            }
            Matcher::Contain => self.ask_text(e, "includes", x, rest[0])?,
            Matcher::StartWith => self.ask_text(e, "startsWith", x, rest[0])?,
            Matcher::EndWith => self.ask_text(e, "endsWith", x, rest[0])?,
            Matcher::Be
            | Matcher::Null
            | Matcher::Pattern
            | Matcher::Snapshot
            | Matcher::InlineSnapshot => unreachable!("written above"),
        };
        e.branch(is, ways);
        Ok(())
    }

    fn is_nullable(&self, ty: Ty) -> bool {
        match self.tcx.kind(ty) {
            TyKind::Ref(t) => self.is_nullable(t),
            TyKind::Nullable(_) => true,
            _ => false,
        }
    }

    /// What `p` holds under each `&` and `| null` (S:1748), or on to `null`.
    fn present(&mut self, e: &mut Emit, mut p: Place, null: BlockId) -> Place {
        loop {
            match self.tcx.kind(e.ty(p)) {
                TyKind::Ref(_) => p = e.deref(p),
                TyKind::Nullable(_) => {
                    let there = VariantIdx::PRESENT;
                    let tag = e.hold(self.tcx.common().u32, Rvalue::Discriminant(p));
                    let next = e.block();
                    e.end(TerminatorKind::Switch {
                        value: Operand::Copy(tag.into()),
                        arms: vec![(there.index() as u128, next)],
                        otherwise: Some(null),
                    });
                    e.go(next);
                    p = e.payload(p, there, 0);
                }
                _ => return p,
            }
        }
    }

    /// `toBe`: both `null`, or both there and the same.
    fn same(&mut self, e: &mut Emit, a: Place, b: Place, ways: Ways) -> Res<()> {
        let Ways { yes, no } = ways;
        let absent = e.block();
        let mut x = self.present(e, a, absent);
        let y = self.present(e, b, no);
        let text = |ty| {
            self.tcx
                .lang_adt(LangItem::Failure)
                .is_some_and(|f| matches!(self.tcx.kind(ty), TyKind::Adt(adt, _) if adt == f))
        };
        // A `Failure` against a text is compared by its own.
        if text(e.ty(x)) && self.tcx.kind(e.ty(y)) == TyKind::Str {
            x = e.field(x, self.lang_field(LangItem::Failure, "text")?);
        }
        // A literal `null` has nothing under it.
        match self.tcx.kind(e.ty(y)) {
            TyKind::Never | TyKind::Error | TyKind::Infer(_) => {}
            // A list against one held in another form, element by element.
            TyKind::Array(_) | TyKind::Fixed(..) | TyKind::Slice(_) if e.ty(x) != e.ty(y) => {
                self.equal_parts(e, e.ty(x), x, y, no, true)?;
            }
            _ => self.equal(e, x, y, no, true)?,
        }
        e.end(TerminatorKind::Goto(yes));
        e.go(absent);
        if self.is_nullable(e.ty(a)) {
            self.present(e, b, yes);
            e.end(TerminatorKind::Goto(no));
        }
        Ok(())
    }

    /// `toBeOk` and `toBeErr`: the case, and the value under it when one is given.
    fn result(
        &mut self,
        e: &mut Emit,
        p: Place,
        case: VariantIdx,
        given: Option<&Place>,
        ways: Ways,
    ) -> Res<()> {
        let mut done = Ok(());
        e.cases(p, 2, |e, v| {
            if v != case.index() {
                e.end(TerminatorKind::Goto(ways.no));
            } else if let Some(&given) = given {
                let x = e.payload(p, case, 0);
                done = self.same(e, x, given, ways);
            } else {
                e.end(TerminatorKind::Goto(ways.yes));
            }
            false
        });
        done
    }

    /// The order matchers: numbers by value, whatever their types, anything else as
    /// its `compare` says.
    fn order(&mut self, e: &mut Emit, op: BinOp, x: Place, y: Place, ways: Ways) -> Res<()> {
        let c = self.tcx.common();
        let (bool, i32) = (c.bool, c.i32);
        let copy = Operand::Copy;
        let is = match (self.tcx.kind(e.ty(x)), self.tcx.kind(e.ty(y))) {
            (TyKind::Int(a), TyKind::Int(b)) if a != b => {
                return self.mixed(e, op, (x, a), (y, b), ways);
            }
            (TyKind::Int(_) | TyKind::Float(_), _) => e.binary(op, copy(x), copy(y), bool),
            (_, _) => {
                let ord = self.lang(LangItem::Ord)?;
                let iface = self.tcx.adt_of(ord).expect("an interface");
                let def = self.tcx.adt(iface).own_methods()[0];
                let args = self.tcx.intern_list(&[e.ty(x)]);
                let both = vec![e.shared(x), e.shared(y)];
                let order = self.call(e, FnRef { def, args }, both)?;
                let zero = e.int(0, i32);
                e.binary(op, copy(order.into()), zero, bool)
            }
        };
        e.branch(is, ways);
        Ok(())
    }

    /// Two integer types: below zero is below anything unsigned; the rest fits 64
    /// bits either way.
    fn mixed(
        &mut self,
        e: &mut Emit,
        op: BinOp,
        (x, a): (Place, IntTy),
        (y, b): (Place, IntTy),
        ways: Ways,
    ) -> Res<()> {
        let c = self.tcx.common();
        let (bool, i64, u64) = (c.bool, c.int(IntTy::I64), c.int(IntTy::U64));
        let wide = match (a.is_signed(), b.is_signed()) {
            (true, true) => i64,
            (false, false) => u64,
            (first, _) => {
                let signed = if first { x } else { y };
                let zero = e.int(0, e.ty(signed));
                let rest = e.binary(BinOp::Ge, Operand::Copy(signed), zero, bool);
                let less = matches!(op, BinOp::Lt | BinOp::Le);
                e.unless(rest, if less == first { ways.yes } else { ways.no });
                u64
            }
        };
        let (x, y) = (
            e.cast(CastKind::IntToInt, x, wide),
            e.cast(CastKind::IntToInt, y, wide),
        );
        let is = e.binary(op, Operand::Copy(x.into()), Operand::Copy(y.into()), bool);
        e.branch(is, ways);
        Ok(())
    }

    /// `x.name(y)` of two texts.
    fn ask_text(&mut self, e: &mut Emit, name: &str, x: Place, y: Place) -> Res<Local> {
        let Some(f) = self.any_method(self.tcx.common().str, name) else {
            return internal(format!("the library has no `string.{name}`"));
        };
        let args = vec![e.shared(x), e.shared(y)];
        self.call(e, f, args)
    }

    // -----------------------------------------------------------------------------
    // `__eq<T>`.

    /// The body of `__eq<T>(a: &T, b: *u8)`: a pointer, so that a table's entry
    /// takes the object behind any reference.
    pub fn test_eq(&mut self, inst: BodyOwner, ty: Ty) -> Res<Body> {
        let c = self.tcx.common();
        let bool = c.bool;
        let params = [self.tcx.mk_ref(ty), self.tcx.mk_raw(c.u8)];
        let mut e = Emit::shim(self.tcx, ShimKind::EqGlue(ty), &params, bool);
        e.body.owner = inst;
        let a = e.deref(Local(1));
        let b = match self.tcx.kind(ty) {
            // A view is passed as the address of its reference.
            TyKind::Slice(_) => {
                let to = self.tcx.mk_raw(self.tcx.mk_ref(ty));
                let at = e.cast(CastKind::RawToRaw, Local(2), to);
                e.proj(at, &[Proj::Deref, Proj::Deref])
            }
            _ => {
                let at = e.cast(CastKind::RawToRaw, Local(2), self.tcx.mk_raw(ty));
                e.deref(at)
            }
        };
        let differ = e.block();
        self.equal_parts(&mut e, ty, a, b, differ, true)?;
        let is = |b| Operand::constant(ConstValue::Bool(b), bool);
        e.put(Local::RETURN, is(true));
        e.end(TerminatorKind::Return);
        e.go(differ);
        e.put(Local::RETURN, is(false));
        Ok(e.ret())
    }

    /// Whether two values are the same all through, floats by their bits; to
    /// `differ` where not.
    pub fn equal_deep(&mut self, e: &mut Emit, a: Place, b: Place, differ: BlockId) -> Res<()> {
        let tcx = self.tcx;
        let c = tcx.common();
        let (bool, u8) = (c.bool, c.u8);
        let ty = e.ty(a);
        let copy = |l: Local| Operand::Copy(l.into());
        match tcx.kind(ty) {
            TyKind::Ref(_) | TyKind::Boxed(_) => {
                let (a, b) = (e.deref(a), e.deref(b));
                return self.equal(e, a, b, differ, true);
            }
            TyKind::Float(_) => {
                let bits = c.int(if self.size_align(ty)?.0 == 4 {
                    IntTy::U32
                } else {
                    IntTy::U64
                });
                let kind = IntrinsicKind::ToBitsCanon;
                let x = e.intrinsic(kind, vec![Operand::Copy(a)], bits);
                let y = e.intrinsic(kind, vec![Operand::Copy(b)], bits);
                let same = e.binary(BinOp::Eq, copy(x), copy(y), bool);
                e.unless(same, differ);
            }
            TyKind::Closure(_) => self.same_words(e, a, b, 2, differ),
            _ => {
                let def = self.lang(LangItem::TestEq)?;
                let args = tcx.intern_list(&[ty]);
                let this = e.shared(a);
                if tcx.is_interface_ty(ty) || self.is_open(ty) {
                    // Objects of two classes differ, whatever they hold.
                    let (x, y) = (e.shared(a), e.shared(b));
                    let hold = |e: &mut Emit, r: Operand| e.hold(tcx.mk_ref(ty), Rvalue::Use(r));
                    let (x, y) = (hold(e, x), hold(e, y));
                    match tcx.is_interface_ty(ty) {
                        true => self.same_table(e, x, y, differ),
                        false => {
                            let (x, y) = (e.deref(x), e.deref(y));
                            self.same_words(e, x, y, 1, differ);
                        }
                    }
                    let callee = self.own_glue(def, ty, &this)?;
                    let at = self.object(e, b);
                    let same = e.call(callee, vec![this, at], bool);
                    e.unless(same, differ);
                    return Ok(());
                }
                let id = self.func(def, args)?;
                let at = match tcx.kind(ty) {
                    TyKind::Slice(_) => {
                        let view = e.shared(b);
                        let view = e.hold(tcx.mk_ref(ty), Rvalue::Use(view));
                        e.address(view, u8)
                    }
                    _ => e.address(b, u8),
                };
                let same = e.call(Callee::Inst(id), vec![this, copy(at)], bool);
                e.unless(same, differ);
            }
        }
        Ok(())
    }

    /// The address of the object at `p`, without its table.
    fn object(&mut self, e: &mut Emit, p: Place) -> Operand {
        let u8 = self.tcx.common().u8;
        if !self.tcx.is_interface_ty(e.ty(p)) {
            return Operand::Copy(e.address(p, u8).into());
        }
        let words = self.tcx.mk_fixed(self.tcx.mk_raw(u8), 2);
        let r = e.shared(p);
        let r = e.hold(self.tcx.mk_ref(e.ty(p)), Rvalue::Use(r));
        let at = e.address(r, words);
        Operand::Copy(e.proj(at, &[Proj::Deref, Proj::ConstIndex(0)]))
    }

    /// To `differ` unless two references to an interface have one table.
    fn same_table(&mut self, e: &mut Emit, a: Local, b: Local, differ: BlockId) {
        let c = self.tcx.common();
        let words = self.tcx.mk_fixed(self.tcx.mk_raw(c.u8), 2);
        let (x, y) = (e.address(a, words), e.address(b, words));
        let word = |e: &mut Emit, at: Local| {
            Operand::Copy(e.proj(at, &[Proj::Deref, Proj::ConstIndex(1)]))
        };
        let (x, y) = (word(e, x), word(e, y));
        let same = e.binary(BinOp::Eq, x, y, c.bool);
        e.unless(same, differ);
    }

    /// To `differ` unless the first `n` addresses at two places are the same.
    fn same_words(&mut self, e: &mut Emit, a: Place, b: Place, n: u64, differ: BlockId) {
        let c = self.tcx.common();
        let words = self.tcx.mk_fixed(self.tcx.mk_raw(c.u8), n);
        let (x, y) = (e.address(a, words), e.address(b, words));
        for i in 0..n {
            let word = |e: &mut Emit, at: Local| {
                Operand::Copy(e.proj(at, &[Proj::Deref, Proj::ConstIndex(i)]))
            };
            let (x, y) = (word(e, x), word(e, y));
            let same = e.binary(BinOp::Eq, x, y, c.bool);
            e.unless(same, differ);
        }
    }

    // -----------------------------------------------------------------------------
    // `__show<T>`.

    /// A new message to the runner, and a reference its writers share.
    fn message(&mut self, e: &mut Emit, kind: u8, what: u8, site: u32) -> Res<(Operand, Local)> {
        let site = e.int(site.into(), self.tcx.common().int(IntTy::U32));
        self.message_with(e, kind, what, site)
    }

    fn message_with(
        &mut self,
        e: &mut Emit,
        kind: u8,
        what: u8,
        site: Operand,
    ) -> Res<(Operand, Local)> {
        let c = self.tcx.common();
        let args = vec![e.int(kind.into(), c.u8), e.int(what.into(), c.u8), site];
        let w = self.call_lang(e, LangItem::ShowWriter, Some("begin"), &[], args)?;
        Ok((e.exclusive(w), w))
    }

    fn tell(&mut self, e: &mut Emit, w: &Operand, what: &str, args: Vec<Operand>) -> Res<Local> {
        let mut all = vec![e.again(w)];
        all.extend(args);
        self.call_lang(e, LangItem::ShowWriter, Some(what), &[], all)
    }

    /// Sends the value at `p` as a message of its own.
    fn send(&mut self, e: &mut Emit, p: Place, role: u8, site: u32) -> Res<()> {
        let (w, _) = self.message(e, frame::VALUE, role, site)?;
        self.show(e, p, &w)?;
        self.tell(e, &w, "end", vec![])?;
        Ok(())
    }

    /// Sends what a failure's message `w` holds, and never comes back.
    fn end_test(&mut self, e: &mut Emit, w: Operand) -> Res<()> {
        self.call_lang(e, LangItem::Fail, None, &[], vec![w])?;
        Ok(())
    }

    fn mark(&mut self, e: &mut Emit, w: &Operand, tag: u8) -> Res<()> {
        let tag = e.int(tag.into(), self.tcx.common().u8);
        self.tell(e, w, "mark", vec![tag])?;
        Ok(())
    }

    fn open(&mut self, e: &mut Emit, w: &Operand, tag: u8, id: Operand, n: Operand) -> Res<()> {
        let tag = e.int(tag.into(), self.tcx.common().u8);
        self.tell(e, w, "open", vec![tag, id, n])?;
        Ok(())
    }

    /// Writes the value at `p` to the message `w`.
    fn show(&mut self, e: &mut Emit, p: Place, w: &Operand) -> Res<()> {
        let tcx = self.tcx;
        let c = tcx.common();
        let ty = e.ty(p);
        let (tag, info) = match tcx.kind(ty) {
            TyKind::Void | TyKind::Never => return self.mark(e, w, frame::NOTHING),
            TyKind::Ref(_) | TyKind::Boxed(_) => {
                let to = e.deref(p);
                return self.show(e, to, w);
            }
            TyKind::Nullable(_) => {
                let mut done = Ok(());
                e.cases(p, 2, |e, v| {
                    let one = if v == VariantIdx::PRESENT.index() {
                        let value = e.payload(p, VariantIdx::PRESENT, 0);
                        self.show(e, value, w)
                    } else {
                        self.mark(e, w, frame::NULL)
                    };
                    done = std::mem::replace(&mut done, Ok(())).and(one);
                    true
                });
                return done;
            }
            TyKind::Bool => (frame::BOOL, 0),
            TyKind::Int(int) => (frame::INT, u8::from(int.is_signed())),
            TyKind::Float(_) => (frame::FLOAT, 0),
            TyKind::Raw(_) | TyKind::FnPtr(..) | TyKind::Closure(_) => {
                // Its first word, whatever the value is.
                let at = e.address(p, tcx.mk_raw(c.u8));
                let word = e.deref(at);
                let n = e.cast(CastKind::RawToUsize, word, c.usize);
                return self.scalar(e, w, (frame::ADDRESS, 0), n.into());
            }
            TyKind::Str => {
                let text = e.shared(p);
                self.tell(e, w, "text", vec![text])?;
                return Ok(());
            }
            _ => {
                let def = self.lang(LangItem::TestShow)?;
                let mut this = e.shared(p);
                let w = e.again(w);
                let callee = if tcx.is_interface_ty(ty) || self.is_open(ty) {
                    self.own_glue(def, ty, &this)?
                } else {
                    let of = match tcx.kind(ty) {
                        TyKind::Array(t) | TyKind::Fixed(t, _) => {
                            let view = tcx.mk_slice(t);
                            this = self.coerce(e, this, tcx.mk_ref(view))?;
                            view
                        }
                        _ => ty,
                    };
                    Callee::Inst(self.func(def, tcx.intern_list(&[of]))?)
                };
                e.call(callee, vec![this, w], c.void);
                return Ok(());
            }
        };
        self.scalar(e, w, (tag, info), p)
    }

    /// Writes a number, a `bool` or an address as its bytes.
    fn scalar(&mut self, e: &mut Emit, w: &Operand, (tag, info): (u8, u8), p: Place) -> Res<()> {
        let c = self.tcx.common();
        let size = self.size_align(e.ty(p))?.0;
        let at = e.address(p, c.u8);
        let args = vec![
            e.int(tag.into(), c.u8),
            // The size, and whether it is signed.
            e.int(i128::from(size) << 1 | i128::from(info), c.u8),
            Operand::Copy(at.into()),
            e.int(size.into(), c.usize),
        ];
        self.tell(e, w, "scalar", args)?;
        Ok(())
    }

    /// The body of `__show<T>(x: &T, w: &ShowWriter)`.
    pub fn test_show(&mut self, inst: BodyOwner, ty: Ty) -> Res<Body> {
        let tcx = self.tcx;
        let c = tcx.common();
        let Some(writer) = tcx.lang_adt(LangItem::ShowWriter) else {
            return internal("the library has no `ShowWriter`");
        };
        let params = [tcx.mk_ref(ty), tcx.mk_ref(tcx.mk_adt(writer, &[]))];
        let mut e = Emit::shim(tcx, ShimKind::EqGlue(ty), &params, c.void);
        e.body.owner = inst;
        let e2 = &mut e;
        let p = e2.deref(Local(1));
        let w = Operand::Copy(Local(2).into());
        self.show_parts(e2, ty, p, &w)?;
        Ok(e.ret())
    }

    fn show_parts(&mut self, e: &mut Emit, ty: Ty, p: Place, w: &Operand) -> Res<()> {
        let tcx = self.tcx;
        let u32 = tcx.common().int(IntTy::U32);
        let kind = tcx.kind(ty);
        if let TyKind::Adt(adt, _) = kind {
            if tcx.is_lang_adt(adt, LangItem::Failure) {
                let text = e.field(p, self.lang_field(LangItem::Failure, "text")?);
                return self.show(e, text, w);
            }
            // What the type itself says, run only for a report (S:1748).
            if let Some(own) = self.any_method(ty, "fmt") {
                self.mark(e, w, frame::PRINTED)?;
                let f = self.tell(e, w, "formatter", vec![])?;
                let args = vec![e.shared(p), e.exclusive(f)];
                self.call(e, own, args)?;
                let end = e.int(0, u32);
                self.tell(e, w, "word", vec![end])?;
                return Ok(());
            }
        }
        let mut parts = Vec::new();
        match kind {
            // Asked for only through an interface's table.
            TyKind::Str
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::Bool
            | TyKind::Array(_)
            | TyKind::Fixed(..) => return self.show(e, p, w),
            TyKind::Slice(_) => {
                let len = e.hold(tcx.common().isize, Rvalue::Len(p));
                let len = e.cast(CastKind::IntToInt, len, u32);
                let id = e.int(0, u32);
                self.open(e, w, frame::LIST, id, Operand::Copy(len.into()))?;
                let mut done = Ok(());
                e.elements(p, false, |e, i| {
                    let part = e.proj(p, &[Proj::Index(i)]);
                    done = self.show_part(e, part, w);
                });
                done?;
                return self.mark(e, w, frame::END);
            }
            TyKind::Adt(adt, _) if tcx.adt(adt).as_enum().is_some() => {
                let def = tcx.adt(adt).as_enum().expect("an enum");
                let id = self.shown(ty);
                let mut done = Ok(());
                e.cases(p, def.variants.len(), |e, v| {
                    let case = &def.variants[v];
                    let one = if let Some(VariantValue::Text(text)) = case.value {
                        let text = e.text(&tcx.str(text));
                        self.tell(e, w, "text", vec![text]).map(|_| ())
                    } else {
                        let fields = (0..case.fields.len())
                            .map(|f| e.payload(p, VariantIdx::new(v), f))
                            .collect();
                        let (id, v) = (e.int(id.into(), u32), e.int(v as i128, u32));
                        self.open(e, w, frame::CASE, id, v)
                            .and_then(|()| self.show_all(e, fields, w))
                    };
                    done = std::mem::replace(&mut done, Ok(())).and(one);
                    true
                });
                return done;
            }
            TyKind::Tuple(list) => {
                let n = tcx.list(list).len();
                parts.extend((0..n).map(|i| e.field(p, i)));
                let (id, n) = (e.int(0, u32), e.int(n as i128, u32));
                self.open(e, w, frame::LIST, id, n)?;
            }
            TyKind::Object(_) | TyKind::Adt(..) => {
                let id = self.shown(ty);
                let n = self.out.shown[id as usize].fields.len();
                parts.extend((0..n).map(|i| e.field(p, i)));
                let (id, n) = (e.int(id.into(), u32), e.int(n as i128, u32));
                self.open(e, w, frame::OBJECT, id, n)?;
            }
            _ => return internal(format!("no showing of `{}`", tcx.ty_string(ty))),
        }
        self.show_all(e, parts, w)
    }

    fn show_all(&mut self, e: &mut Emit, parts: Vec<Place>, w: &Operand) -> Res<()> {
        for part in parts {
            self.show_part(e, part, w)?;
        }
        self.mark(e, w, frame::END)
    }

    /// A part of another value, copied out first from a `@packed` class.
    fn show_part(&mut self, e: &mut Emit, p: Place, w: &Operand) -> Res<()> {
        let at = e.unpacked(p);
        self.show(e, at, w)
    }

    /// The row of [`crate::MonoProgram::shown`] with the names of `ty`'s parts.
    fn shown(&mut self, ty: Ty) -> u32 {
        if let Some(&id) = self.shown.get(&ty) {
            return id;
        }
        let tcx = self.tcx;
        let mut row = Shown::default();
        match tcx.kind(ty) {
            TyKind::Object(shape) => {
                row.fields = (tcx.shape(shape).fields.iter())
                    .map(|(name, _)| name.to_string())
                    .collect();
            }
            TyKind::Adt(adt, _) => {
                let def = tcx.adt(adt);
                // `Ok` and `Err` are known without it.
                if !tcx.is_lang_adt(adt, LangItem::Result) {
                    row.name = def.name.to_string();
                }
                let names = |fields: &[enrang_hir::FieldDef]| {
                    fields.iter().map(|f| f.name.to_string()).collect()
                };
                if let Some(class) = def.as_class() {
                    row.fields = names(&class.fields);
                } else if let Some(def) = def.as_enum() {
                    row.cases = (def.variants.iter())
                        .map(|v| (v.name.to_string(), names(&v.fields)))
                        .collect();
                }
            }
            _ => {}
        }
        self.out.shown.push(row);
        let id = self.out.shown.len() as u32 - 1;
        self.shown.insert(ty, id);
        id
    }

    // -----------------------------------------------------------------------------
    // A test.

    /// Runs one test, on element `_1` of a `test.each`'s list, and says how it ended;
    /// an `Err` it returns is a failure with the error's text (S:1739).
    pub fn run_test(&mut self, e: &mut Emit, def: enrang_hir::DefId) -> Res<()> {
        let tcx = self.tcx;
        let c = tcx.common();
        let (bool, isize) = (c.bool, c.isize);
        let item = self.program.tests.iter().find(|t| t.def == def);
        let Some(TestItemKind::Test { cases, .. }) = item.map(|t| &t.kind) else {
            return internal("a test that is no test");
        };
        let zero = e.int(0, c.i32);
        e.put(Local::RETURN, zero);
        let body = self.instance(plain(tcx, BodyOwner::Test(def)))?;
        let sig = self.sig(body);
        let mut args = Vec::new();
        let mut list = None;
        if let Some(cases) = *cases {
            let made = self.instance(plain(tcx, BodyOwner::Test(cases)))?;
            let made = e.call(Callee::Inst(made), vec![], self.sig(made).ret);
            let len = e.hold(isize, Rvalue::Len(made.into()));
            let i = Operand::Copy(Local(1).into());
            let more = e.binary(BinOp::Lt, i, Operand::Copy(len.into()), bool);
            let past = e.when(more);
            let there = e.at;
            e.go(past);
            e.drop(made.into());
            let count = e.cast(CastKind::IntToInt, len, c.int(IntTy::U32));
            let count = Operand::Copy(count.into());
            let (w, _) = self.message_with(e, frame::ENDED, frame::NO_CASE, count)?;
            self.tell(e, &w, "end", vec![])?;
            e.end(TerminatorKind::Return);
            e.go(there);
            let case = e.proj(made, &[Proj::Index(Local(1))]);
            let case = e.shared(case);
            args.push(self.coerce(e, case, sig.params[0])?);
            list = Some(made);
        }
        let made = e.call(Callee::Inst(body), args, sig.ret);
        if let TyKind::Adt(..) = tcx.kind(sig.ret) {
            let mut done = Ok(());
            e.cases(made.into(), 2, |e, v| {
                if v != VariantIdx::ERR.index() {
                    return true;
                }
                done = self.failed_with(e, made);
                false
            });
            done?;
            e.drop(made.into());
        }
        if let Some(list) = list {
            e.drop(list.into());
        }
        let (w, _) = self.message(e, frame::ENDED, frame::DONE, 0)?;
        self.tell(e, &w, "end", vec![])?;
        Ok(())
    }

    /// T0007, with `error: ` and the error as `main` prints it.
    fn failed_with(&mut self, e: &mut Emit, made: Local) -> Res<()> {
        let error = e.payload(made, VariantIdx::ERR, 0);
        let (w, _) = self.message(e, frame::FAIL, 7, 0)?;
        let f = self.tell(e, &w, "formatter", vec![])?;
        let f = e.exclusive(f);
        self.write(e, &f, "error: ")?;
        let ty = e.ty(error);
        self.print(e, ty, error, &f, false)?;
        self.end_test(e, w)
    }
}

/// The fixed text `op`, a borrow of a temporary, points at.
fn constant_text(e: &Emit, op: &Operand) -> Option<enrang_hir::StringId> {
    let mut at = op.place()?.local;
    for _ in 0..4 {
        let from = e.body.blocks.iter().flat_map(|b| &b.stmts).find_map(|st| {
            let enrang_mir::StatementKind::Assign { dest, value } = &st.kind else {
                return None;
            };
            (dest.is_local() && dest.local == at).then_some(value)
        })?;
        match from {
            Rvalue::Use(Operand::Const(c)) => {
                return match c.kind {
                    ConstKind::Value(ConstValue::Str(id)) => Some(id),
                    _ => None,
                };
            }
            Rvalue::Ref { place, .. }
            | Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) => {
                at = place.local;
            }
            _ => return None,
        }
    }
    None
}

impl Emit<'_> {
    fn branch(&mut self, is: Local, ways: Ways) {
        self.end(TerminatorKind::Switch {
            value: Operand::Copy(is.into()),
            arms: vec![(0, ways.no)],
            otherwise: Some(ways.yes),
        });
    }
}
