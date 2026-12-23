//! Test forms (A:979; M3 plan c.19; owner 2C): `expect(actual).matcher(args)` as
//! one `Form(Expect)` call over shared borrows of its values (D19), real borrows
//! for one statement; a packed field is copied to a temporary first (A:977). Each
//! operand's temporary has the span of the expression it holds, which a report
//! points at.

use enrang_base::Span;
use enrang_hir::{self as hir, ArmBody, ArmValue, ConstValue, ExpectArg, ExprKind, TyKind};
use enrang_mir::{BorrowOrigin, Callee, FormCall, Operand, Place, PlaceTy, Proj, Rvalue};

use crate::builder::Builder;
use crate::matches::{Subject, borrow, call, is_place, lower_arms, temp, to_temp};
use crate::scope::ScopeKind;

/// Lowers one `expect` (c.19).
pub fn lower_expect(b: &mut Builder, f: &hir::ExpectForm) {
    let void = b.cx.tcx.common().void;
    b.open(ScopeKind::Statement, f.span);
    let (actual, place) = shared(b, &f.actual);
    let mut args = vec![actual];
    for a in &f.args {
        args.push(match a {
            ExpectArg::Expr(e) => shared(b, e).0,
            ExpectArg::Arm(v, span) => matched(b, place, &f.actual, v, *span),
        });
    }
    let form = FormCall::Expect {
        matcher: f.matcher,
        negated: f.negated,
    };
    let d = temp(b, void, f.span);
    call(b, Callee::Form(form), args, d, f.span);
    b.pop_scope();
}

/// Whether the value at `place` is one a `match` arm of `value` takes, as a `bool`.
fn matched(
    b: &mut Builder,
    place: Place,
    actual: &hir::Expr,
    value: &ArmValue,
    span: Span,
) -> Operand {
    let bool = b.cx.tcx.common().bool;
    let dest = temp(b, bool, span);
    let arm = |values: Vec<ArmValue>| {
        let is = ExprKind::Const(ConstValue::Bool(!values.is_empty()));
        hir::Arm {
            value_spans: vec![span; values.len()],
            values,
            guard: None,
            body: ArmBody::Expr(hir::Expr::new(actual.id, bool, span, is)),
            span,
        }
    };
    let arms = [arm(vec![value.clone()]), arm(Vec::new())];
    lower_arms(b, Some(Subject::at(place)), actual.span, &arms, dest, span);
    Operand::Move(dest)
}

/// A shared borrow of `e`'s place, or of a temporary holding its value or a
/// packed field's copy, and that place.
fn shared(b: &mut Builder, e: &hir::Expr) -> (Operand, Place) {
    let tcx = b.cx.tcx;
    let mut s = Subject::of(b, e);
    let mut origin = BorrowOrigin::TempArg;
    if is_place(e) {
        s.guard(b, s.place, e.span);
        match packed(b, s.place) {
            true => {
                let t = b.place_ty(s.place);
                s.place = to_temp(b, Rvalue::Use(Operand::Copy(s.place)), t, e.span);
            }
            false => origin = BorrowOrigin::AutoBorrow,
        }
    }
    let r = tcx.mk_ref(b.place_ty(s.place));
    let op = Operand::Move(to_temp(b, borrow(s.place, origin), r, e.span));
    (op, s.place)
}

/// Whether `p` steps into a field of a `@packed` class.
pub(crate) fn packed(b: &Builder, p: Place) -> bool {
    let tcx = b.cx.tcx;
    let mut pt = PlaceTy::of(b.body.locals[p.local].ty);
    for &x in b.body.projs(p) {
        if let (Proj::Field(_), TyKind::Adt(a, _)) = (x, tcx.kind(pt.ty))
            && tcx.def(tcx.adt(a).def).attrs.packed
        {
            return true;
        }
        match pt.project(tcx, x) {
            Some(n) => pt = n,
            None => return false,
        }
    }
    false
}
