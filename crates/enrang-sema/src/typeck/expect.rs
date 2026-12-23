//! `expect(a).matcher(args);` (SPEC 12.2; plan d.17): where it may stand (EN1101),
//! which matchers there are (EN1104 for one of Jest's, EN1108 for any other name),
//! and what each takes: how many arguments (EN0423) and of which types (EN0401,
//! EN0420). A matcher looks under each `&` and `| null` of the value and of its
//! arguments (S:1748), and a literal takes the type found there.
//!
//! Plan choices, where SPEC names no rule: the order matchers take two numbers or a
//! type that satisfies `Ord`; `toHaveLength` and `toContain` take a `string` or a
//! list; `toHaveBits` takes the unsigned integer as wide as the float; `toBe` takes a
//! list against one of the same elements held in another form, such as a view.

use enrang_base::Span;
use enrang_diag::{Code, Diagnostic, Edit, Help, did_you_mean};
use enrang_hir::{self as hir, ExpectArg, LangItem, Matcher, StmtKind, Ty, TyKind};
use enrang_syntax::ast;

use crate::classes::satisfy;
use crate::typeck::infer::VarKind;
use crate::typeck::{Expect, FnCtxt};

/// Jest's matchers that have another name here, or none (S:1763).
const JEST: &[(&[&str], Hint)] = &[
    (&["toEqual", "toStrictEqual"], Hint::Rename("toBe")),
    (
        &["toBeTruthy", "toBeFalsy"],
        Hint::Text(
            "a value is never true or false by itself: use `toBeTrue`, `toBeFalse` or `toBeNull`",
        ),
    ),
    (&["toBeUndefined"], Hint::Rename("toBeNull")),
    (
        &["toBeDefined"],
        Hint::Text("there is no `undefined`: write `.not.toBeNull()`"),
    ),
    (
        &["toThrow", "toThrowError"],
        Hint::Text(
            "nothing catches a panic: write `test.panics(\"name\", \"part of the message\", () => { ... });`",
        ),
    ),
    (
        &[
            "toHaveBeenCalled",
            "toHaveBeenCalledOnce",
            "toHaveBeenCalledTimes",
            "toHaveBeenCalledWith",
            "toHaveBeenLastCalledWith",
        ],
        Hint::Text(
            "there are no mocks: pass the code a class of the test's own, through a type parameter such as `T extends Clock`",
        ),
    ),
];

#[derive(Clone, Copy)]
enum Hint {
    Rename(&'static str),
    Text(&'static str),
}

impl FnCtxt<'_, '_> {
    pub(crate) fn check_expect(&mut self, x: &ast::ExpectStmt) -> StmtKind {
        // A test file whose module does not exist is checked as one of its own.
        let file = self.sema.tcx.map().file_of(x.span.lo);
        if !self.at.test_part && !enrang_syntax::is_test_file(file) {
            let d = Diagnostic::new(
                Code::EN1101,
                "`expect` outside a test",
                x.span,
                "only a `*.test.en` file has tests",
            );
            let d = d.with_help(Help::text(
                "move it into a `test(\"name\", () => { ... });` of the module's `*.test.en` file",
            ));
            self.sema.emit(d);
        }
        let name = x.matcher.name.as_str();
        let matcher = Matcher::from_name(name);
        if matcher.is_none() {
            self.no_matcher(name, x.matcher.span);
        }
        let actual = self.check_expr(&x.actual, Expect::None);
        let base = self.under(actual.ty);
        let given = x.args.len();
        let fits = matcher.is_none_or(|m| {
            let (least, most) = m.arity();
            (least..=most).contains(&given)
        });
        if let (Some(m), false) = (matcher, fits) {
            let (least, most) = m.arity();
            self.arity_error(m.name(), least, most, given, x.matcher.span, None);
        }
        let known = matcher.filter(|_| fits && !self.is_error(base));
        let takes = known.and_then(|m| self.takes(m, &actual, base));
        let mut args = Vec::new();
        for arg in &x.args {
            args.push(match arg {
                ast::MatcherArg::Arm(v) => {
                    ExpectArg::Arm(self.expect_arm(v, &actual), super::expr::arm_value_span(v))
                }
                ast::MatcherArg::Expr(e) => {
                    let hint = match takes {
                        // A list literal for a view has the elements' type.
                        Some(t) if matches!(e.kind, ast::ExprKind::Array(_)) => {
                            Expect::Has(match self.kind(t) {
                                TyKind::Slice(of) => self.sema.tcx.mk_array(of),
                                _ => t,
                            })
                        }
                        // `null` has a type only where the value may be one.
                        Some(t) if matches!(e.kind, ast::ExprKind::Null) => {
                            match self.may_be_null(t) || self.may_be_null(actual.ty) {
                                true => Expect::Has(self.sema.tcx.mk_nullable(self.under(t))),
                                false => Expect::Has(t),
                            }
                        }
                        Some(t) => Expect::Has(t),
                        None => Expect::None,
                    };
                    let arg = self.check_expr(e, hint);
                    if let (Some(m), Some(t)) = (known, takes) {
                        self.fits_matcher(m, &actual, t, &arg);
                    }
                    ExpectArg::Expr(arg)
                }
            });
        }
        if known == Some(Matcher::InlineSnapshot)
            && let Some(ast::MatcherArg::Expr(e)) = x.args.first()
            && !matches!(
                &e.kind,
                ast::ExprKind::Str(_) | ast::ExprKind::RawTemplate(_)
            )
        {
            let text = "`toMatchInlineSnapshot` takes a literal, which `enrang test -u` rewrites";
            let d = Diagnostic::new(Code::EN0401, text, e.span, "this is no literal");
            self.sema
                .emit(d.with_help(Help::text("write it as a raw`...` literal")));
        }
        StmtKind::Expect(hir::ExpectForm {
            actual,
            negated: x.negated,
            matcher: matcher.unwrap_or(Matcher::Be),
            args,
            span: x.span,
        })
    }

    /// EN1104 or EN1108.
    fn no_matcher(&mut self, name: &str, span: Span) {
        let jest = JEST.iter().find(|(names, _)| names.contains(&name));
        let d = match jest {
            Some((_, hint)) => {
                let text = format!("`{name}` is a matcher of Jest's");
                let d = Diagnostic::new(Code::EN1104, text, span, "not a matcher here");
                d.with_help(match *hint {
                    Hint::Text(text) => Help::text(text),
                    Hint::Rename(to) => {
                        Help::machine(format!("use `{to}`"), vec![Edit::replace(span, to)])
                    }
                })
            }
            None => {
                let names: Vec<&str> = Matcher::ALL.iter().map(|m| m.name()).collect();
                let text = format!("there is no matcher `{name}`");
                let d = Diagnostic::new(Code::EN1108, text, span, "unknown matcher");
                d.with_help(match did_you_mean(name, &names) {
                    Some(close) => Help::machine(
                        format!("did you mean `{close}`?"),
                        vec![Edit::replace(span, close)],
                    ),
                    None => Help::text(format!("the matchers are {}", names.join(", "))),
                })
            }
        };
        self.sema.emit(d);
    }

    /// `t` under each `&` and `| null`.
    fn under(&self, mut t: Ty) -> Ty {
        loop {
            t = self.shallow(t);
            match self.kind(t) {
                TyKind::Ref(inner) | TyKind::Nullable(inner) => t = inner,
                _ => return t,
            }
        }
    }

    /// The form of a list, and its elements' type.
    fn list_of(&self, t: Ty) -> Option<(&'static str, Ty)> {
        match self.kind(t) {
            TyKind::Array(t) => Some(("array", t)),
            TyKind::Fixed(t, _) => Some(("fixed", t)),
            TyKind::Slice(t) => Some(("view", t)),
            _ => None,
        }
    }

    fn may_be_null(&self, t: Ty) -> bool {
        let t = self.shallow(t);
        match self.kind(t) {
            TyKind::Ref(inner) => self.may_be_null(inner),
            TyKind::Nullable(_) => true,
            _ => false,
        }
    }

    /// The type `m`'s arguments have, for a value of type `base` under its `&` and
    /// `| null`; an error when `m` says nothing of such a value.
    fn takes(&mut self, m: Matcher, actual: &hir::Expr, base: Ty) -> Option<Ty> {
        let c = self.sema.tcx.common();
        let kind = self.kind(base);
        let number = matches!(self.var_kind(base), Some(VarKind::Int | VarKind::Float));
        let float = matches!(kind, TyKind::Float(_)) || self.var_kind(base) == Some(VarKind::Float);
        let list = self.list_of(base).map(|(_, t)| t);
        let (fits, wants, takes) = match m {
            Matcher::Be => (true, "", Some(base)),
            Matcher::Pattern | Matcher::Snapshot => (true, "", None),
            Matcher::InlineSnapshot => (true, "", Some(c.str)),
            Matcher::True | Matcher::False => (self.unify(base, c.bool), "a `bool`", None),
            Matcher::Null => {
                if !self.may_be_null(actual.ty) {
                    let shown = self.ty_str(actual.ty);
                    self.sema.emit(Diagnostic::new(
                        Code::EN0401,
                        format!("mismatched types: expected `{shown} | null`, found `{shown}`"),
                        actual.span,
                        format!("this is `{shown}`, which is never `null`"),
                    ));
                }
                return None;
            }
            Matcher::Ok | Matcher::Err => match kind {
                TyKind::Adt(adt, args) if self.sema.tcx.is_lang_adt(adt, LangItem::Result) => {
                    let args = self.sema.tcx.list(args);
                    let of = self.under(args[usize::from(m == Matcher::Err)]);
                    let text = match self.kind(of) {
                        // A `Failure` is compared by its text (S:1761).
                        TyKind::Adt(adt, _)
                            if self.sema.tcx.is_lang_adt(adt, LangItem::Failure) =>
                        {
                            c.str
                        }
                        _ => of,
                    };
                    (true, "", Some(text))
                }
                _ => (false, "a `Result`", None),
            },
            Matcher::Greater | Matcher::GreaterOrEqual | Matcher::Less | Matcher::LessOrEqual => {
                let ord = self.sema.tcx.lang_adt(LangItem::Ord);
                let numeric = number || matches!(kind, TyKind::Int(_) | TyKind::Float(_));
                let ordered = numeric
                    || ord.is_some_and(|ord| {
                        let ord = self.sema.tcx.mk_adt(ord, &[]);
                        let of = self.resolve(base);
                        satisfy::satisfies(self.sema.tcx, of, ord, &self.env).is_ok()
                    });
                (ordered, "a number, or a type with `compare`,", Some(base))
            }
            Matcher::CloseTo => (float, "a float", Some(base)),
            Matcher::NaN => (float, "a float", None),
            Matcher::HasBits => {
                let single = kind == TyKind::Float(hir::FloatTy::F32);
                let bits = if single {
                    hir::IntTy::U32
                } else {
                    hir::IntTy::U64
                };
                (float, "a float", Some(c.int(bits)))
            }
            Matcher::HasLength => (
                list.is_some() || kind == TyKind::Str,
                "a `string` or a list",
                Some(c.isize),
            ),
            Matcher::Contain => (
                list.is_some() || kind == TyKind::Str,
                "a `string` or a list",
                Some(list.map_or(c.str, |t| self.under(t))),
            ),
            Matcher::StartWith | Matcher::EndWith => {
                (kind == TyKind::Str, "a `string`", Some(c.str))
            }
        };
        if fits {
            return takes;
        }
        let shown = self.ty_str(base);
        self.sema.emit(Diagnostic::new(
            Code::EN0401,
            format!("`{}` checks {wants} and not `{shown}`", m.name()),
            actual.span,
            format!("this is `{shown}`"),
        ));
        None
    }

    /// EN0401 unless `arg` has, under its own `&` and `| null`, the type `want` that
    /// `m` compares with; an order matcher takes any integer against another, as `<`
    /// does.
    fn fits_matcher(&mut self, m: Matcher, actual: &hir::Expr, want: Ty, arg: &hir::Expr) {
        let have = self.under(arg.ty);
        if self.is_error(want) || self.is_error(have) {
            return;
        }
        if matches!(arg.kind, hir::ExprKind::NullLit) && self.may_be_null(actual.ty) {
            return;
        }
        let int = |me: &Self, t: Ty| {
            matches!(me.kind(t), TyKind::Int(_)) || me.var_kind(t) == Some(VarKind::Int)
        };
        let order = matches!(
            m,
            Matcher::Greater | Matcher::GreaterOrEqual | Matcher::Less | Matcher::LessOrEqual
        );
        // A literal takes the other's type.
        if order
            && int(self, want)
            && int(self, have)
            && self.var_kind(want).is_none()
            && self.var_kind(have).is_none()
        {
            return;
        }
        // `toBeErr(e)` of a `Failure` takes one too.
        let failure = m == Matcher::Err
            && self.kind(want) == TyKind::Str
            && matches!(self.kind(have), TyKind::Adt(adt, _)
                if self.sema.tcx.is_lang_adt(adt, LangItem::Failure));
        // A list is the same as one held in another form.
        let lists = m == Matcher::Be
            && match (self.list_of(want), self.list_of(have)) {
                (Some((a, x)), Some((b, y))) => a != b && self.unify(x, y),
                _ => false,
            };
        if failure || lists || self.unify(want, have) {
            return;
        }
        let (want, have) = (self.ty_str(want), self.ty_str(have));
        let d = Diagnostic::new(
            Code::EN0401,
            format!("mismatched types: expected `{want}`, found `{have}`"),
            arg.span,
            format!("this is `{have}`"),
        );
        let label = match m {
            Matcher::Be => format!("`toBe` compares it with this `{want}`"),
            m => format!("`{}` checks this", m.name()),
        };
        self.sema.emit(d.with_secondary(actual.span, label));
    }
}
