//! `expect(x).f(y);` in a file with an `expect` of its own (SPEC 3.6).

use enrang_base::{Span, intern};

use crate::ast::{ExpectStmt, Expr, ExprKind, File, Ident, MatcherArg, NodeIdGen, Stmt, StmtKind};
use crate::walk::{MutVisitor, Walk};

/// Makes each `ExpectStmt` of `file` the call it is where `expect` names an item. The
/// parser, which cannot resolve names, never builds that call.
pub fn expect_calls(file: &mut File, ids: &mut NodeIdGen) {
    file.walk(&mut Calls { ids });
}

struct Calls<'i> {
    ids: &'i mut NodeIdGen,
}

impl MutVisitor for Calls<'_> {
    fn visit_stmt(&mut self, stmt: &mut Stmt) {
        if let StmtKind::Expect(x) = &stmt.kind
            && let Some(call) = self.call(x)
        {
            stmt.kind = StmtKind::Expr(call);
        }
    }
}

impl Calls<'_> {
    fn expr(&mut self, kind: ExprKind, span: Span) -> Expr {
        let id = self.ids.next_id();
        Expr { id, span, kind }
    }

    fn member(&mut self, base: Expr, name: Ident) -> Expr {
        let span = base.span.to(name.span);
        let base = Box::new(base);
        let kind = ExprKind::Member {
            base,
            name,
            optional: false,
        };
        self.expr(kind, span)
    }

    fn call_of(&mut self, callee: Expr, args: Vec<Expr>, span: Span) -> Expr {
        let callee = Box::new(callee);
        let kind = ExprKind::Call {
            callee,
            type_args: Vec::new(),
            args,
        };
        self.expr(kind, span)
    }

    /// `x` as the call; `None` for a `toMatchPattern`, whose argument is no expression.
    fn call(&mut self, x: &ExpectStmt) -> Option<Expr> {
        let args = x.args.iter().map(|arg| match arg {
            MatcherArg::Expr(e) => Some(e.clone()),
            MatcherArg::Arm(_) => None,
        });
        let args: Vec<Expr> = args.collect::<Option<_>>()?;
        let lo = x.span.lo;
        let word = Span {
            lo,
            hi: lo + "expect".len() as u32,
        };
        let callee = self.expr(ExprKind::Ident(intern("expect")), word);
        let span = word.to(x.actual.span);
        let mut made = self.call_of(callee, vec![x.actual.clone()], span);
        if x.negated {
            let name = Ident {
                name: intern("not"),
                span,
            };
            made = self.member(made, name);
        }
        let callee = self.member(made, x.matcher);
        Some(self.call_of(callee, args, x.span))
    }
}
