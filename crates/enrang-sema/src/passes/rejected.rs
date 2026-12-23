//! The safety net of phase 2: what typing rejects it also reports, so a program with no
//! error holds nothing rejected. One that does shows a bug in the compiler, and running
//! it would run code that means nothing.

use enrang_base::Span;
use enrang_hir::{ArmValue, Body, CheckedProgram, ConstValue, Expr, ExprKind, Tcx};

use crate::passes::for_each_expr;

/// The value of a `match` arm that typing rejected.
pub(crate) const REJECTED_ARM: ArmValue = ArmValue::Const(ConstValue::Void);

/// The first thing typing rejected in `program`, whose phase 2 reported no error. A
/// `this` in a field's initialiser is not one: phase 3 reports it.
pub fn unreported(program: &CheckedProgram, tcx: &Tcx) -> Option<Span> {
    let inits = (program.field_inits.values())
        .filter(|i| i.this_spans.is_empty())
        .map(|i| &i.body);
    let mut bodies = (program.bodies.values())
        .chain(&program.statements)
        .chain(inits);
    bodies.find_map(|b| in_body(b, tcx))
}

fn in_body(b: &Body, tcx: &Tcx) -> Option<Span> {
    let mut found = None;
    for_each_expr(b, &mut |e| {
        if found.is_none() && rejected(e, tcx) {
            found = Some(e.span);
        }
    });
    found
}

fn rejected(e: &Expr, tcx: &Tcx) -> bool {
    let arms = match &e.kind {
        ExprKind::Match { arms, .. } => &arms[..],
        _ => &[],
    };
    tcx.references_error(e.ty) || arms.iter().any(|a| a.values.contains(&REJECTED_ARM))
}
