//! The implicit constructor of a class that declares none (A:939, D20; M4 plan b.5):
//! the defaults the class declares, each behind a switch on `Overridden(f)`, since a
//! named form's fill leaves out the fields the form gives, then the implicit
//! constructor of its base, if that declares none either.

use enrang_base::intern;
use enrang_diag::DiagCtx;
use enrang_hir::{self as hir, AdtId, CheckedProgram, Tcx};
use enrang_mir::{Body, BodyOwner, LocalKind, Place, Proj, ShimKind};

use crate::BuildCx;
use crate::builder::Builder;
use crate::scope::{ExitTarget, ScopeKind};

/// The implicit constructor of `adt` at its own type parameters, and the arrows of
/// the class's initialisers: `this` is the object to fill.
pub fn build_implicit_ctor(
    tcx: &Tcx,
    program: &CheckedProgram,
    adt: AdtId,
    dcx: &mut DiagCtx,
) -> Vec<Body> {
    let cx = BuildCx { tcx, program };
    let def = tcx.adt(adt).def;
    let span = tcx.def(def).name_span;
    let void = tcx.common().void;
    let owner = hir::BodyOwner::Const(def);
    let hir = hir::Body::empty(owner, void, span);
    let mut b = Builder::new(&cx, &hir);
    let class = tcx.adt_identity(adt);
    b.body.owner = BodyOwner::Shim(ShimKind::ImplicitCtor { class });
    let name = Some(intern("this"));
    let this = b.new_local(tcx.mk_ref(class), LocalKind::Arg, name, span);
    b.body.arg_count = 1;
    b.open(ScopeKind::Body, span);
    let obj = b.body.project(Place::local(this), Proj::Deref);
    b.own_defaults(obj, adt, span);
    let args = tcx.identity_args(tcx.adt(adt).generics);
    if let Some((base, args)) = tcx.base_of(adt, args)
        && !tcx.declares_ctor(base)
    {
        b.synthesised_ctor(obj, tcx.mk_adt(base, &tcx.list(args)), span);
    }
    b.exit(ExitTarget::Return, span);
    b.scopes.clear();
    b.finish();
    for d in b.diags.drain(..) {
        dcx.emit(d);
    }
    let mut out = vec![b.body];
    if let Some(inits) = program.field_inits.get(&adt) {
        out.extend(crate::arrows(&cx, owner, &inits.body, 0));
    }
    out
}
