//! Modules read from their interface files (ARCHITECTURE 6.8): the rules of phase 2
//! that later phases rely on, over code that was stored compiled.
//!
//! The declarations of such a module are typed as any module's are. Its functions have
//! no body to type, so the driver reads what their compiled code does with types, one
//! [`StoredUse`] each, and the same rules are asked of those: where a type may stand
//! (R1 and R2), what a type parameter's bound admits, what satisfies an interface, and,
//! in `views.rs`, which type parameters keep standing for a view or a `string`. What a
//! body does with values, its `unsafe` regions and what it may name are the MIR's, which
//! the driver checks (`enrang_mir::check_stored`).
//!
//! An error found in a stored module is one its importer can't act on, so none is
//! reported as written: [`take_errors`] takes them out, and the driver says what is
//! wrong with the file.

use enrang_base::{FileId, Span};
use enrang_diag::{Code, Diagnostic};
use enrang_hir::{
    BodyOwner, DefId, FnRef, Implicit, LangItem, ModuleId, ParamEnv, ParamId, Tcx, Ty, TyKind,
};

use crate::classes::satisfy;
use crate::cx::Sema;
use crate::load::LoadedModule;
use crate::passes::positions;
use crate::typeck::generic;

/// What the compiled code of a function does with a type.
#[derive(Clone, Debug)]
pub struct StoredUse {
    /// The function, a use in an arrow being its function's.
    pub owner: DefId,
    pub span: Span,
    pub kind: StoredUseKind,
}

#[derive(Copy, Clone, Debug)]
pub enum StoredUseKind {
    /// A local, a capture or a part of a value has the type.
    Holds(Ty),
    /// A cast, a size or a raw operation needs the type to be one of whole values.
    Needs(Ty),
    /// A function is called or named at its type arguments.
    Names(FnRef),
    /// An interface's member is called on a value of the type `on`.
    Calls { member: FnRef, on: Ty },
    /// A value of the first type is used as the second, an interface.
    Converts { from: Ty, to: Ty },
    /// `mem.forget` is called.
    Forgets,
}

/// Reads the code of a stored module, whose declarations are all defined.
pub type StoredCode<'c> =
    dyn FnMut(&mut Tcx, &LoadedModule, ModuleId) -> Result<Vec<StoredUse>, String> + 'c;

/// What is wrong with a stored module: its load index, and the first rule it breaks.
#[derive(Clone, Debug)]
pub struct StoredError {
    pub module: usize,
    pub why: String,
}

/// The uses the code of every stored module makes. A module whose declarations are
/// wrong already is not read.
pub(crate) fn read(
    sema: &mut Sema,
    code: &mut StoredCode<'_>,
    errors: &mut Vec<StoredError>,
) -> Vec<StoredUse> {
    let program = sema.program;
    let mut out = Vec::new();
    for (index, loaded) in program.modules.iter().enumerate() {
        let Some(stored) = &loaded.stored else {
            continue;
        };
        let files = [loaded.file, stored.places];
        let wrong = |d: &Diagnostic| d.severity.fails() && is_in(sema.tcx, files, d);
        if sema.dcx.any(wrong) {
            continue;
        }
        let module = sema.module_id(index);
        match code(sema.tcx, loaded, module) {
            Ok(uses) => out.extend(uses),
            Err(why) => errors.push(StoredError { module: index, why }),
        }
    }
    out
}

/// Whether `d` is at a place in one of `files`.
fn is_in(tcx: &Tcx, files: [FileId; 2], d: &Diagnostic) -> bool {
    let span = d.primary.span;
    !span.is_dummy() && files.contains(&tcx.map().file_of(span.lo).id)
}

/// Takes what phase 2 reported in stored modules out of the diagnostics: the first
/// error of each module, with no warning, which only its source could answer. An error
/// about an interface file that such a module imports stays: it says what to do.
pub(crate) fn take_errors(sema: &mut Sema, errors: &mut Vec<StoredError>) {
    let program = sema.program;
    for (index, loaded) in program.modules.iter().enumerate() {
        let Some(stored) = &loaded.stored else {
            continue;
        };
        let files = [loaded.file, stored.places];
        let tcx = &*sema.tcx;
        let taken = (sema.dcx).extract(|d| !is_of_file(d) && is_in(tcx, files, d));
        let first = taken.into_iter().find(|d| d.severity.fails());
        if let Some(d) = first
            && !errors.iter().any(|e| e.module == index)
        {
            errors.push(StoredError {
                module: index,
                why: d.message,
            });
        }
    }
}

/// Whether `d` says that an interface file can't be used.
pub fn is_of_file(d: &Diagnostic) -> bool {
    matches!(d.code, Code::EN0315 | Code::EN0316)
}

/// The rules over every use (module doc); the view facts are `views.rs`'s.
pub(crate) fn check(sema: &mut Sema, uses: &[StoredUse]) {
    for u in uses {
        let env = env_of(sema.tcx, u.owner);
        match u.kind {
            StoredUseKind::Holds(t) | StoredUseKind::Needs(t) => {
                positions::stored_type(sema, t, u.span);
                generic::check_written(sema, u.span, t, &env);
            }
            StoredUseKind::Names(f) => names(sema, f, &env, u.span),
            StoredUseKind::Calls { member, on } => {
                if let Some(iface) = iface_of(sema.tcx, member).filter(|&i| i != on) {
                    match compared(sema.tcx, on, iface) {
                        None => implements(sema, on, iface, &env, u.span),
                        Some(t) => {
                            let module = sema.tcx.def(u.owner).module;
                            if !satisfy::has_eq(sema.tcx, t, module, &env, 0) {
                                unsatisfied(sema, t, iface, "`equals` is missing", u.span);
                            }
                        }
                    }
                }
            }
            StoredUseKind::Converts { from, to } => {
                let (ty, iface) = (pointee(sema.tcx, from), pointee(sema.tcx, to));
                implements(sema, ty, iface, &env, u.span);
            }
            StoredUseKind::Forgets => {
                sema.decls.forgets.insert(BodyOwner::Fn(u.owner));
            }
        }
    }
}

/// What a call of `Eq`'s `equals` on `on` compares, where no type declares it: `==` on
/// two `T | null` compares two `T` (S:698), and any two `void` are equal.
fn compared(tcx: &Tcx, on: Ty, iface: Ty) -> Option<Ty> {
    let is_eq = matches!(tcx.kind(iface), TyKind::Adt(a, _) if tcx.is_lang_adt(a, LangItem::Eq));
    match tcx.kind(on) {
        TyKind::Nullable(inner) if is_eq => Some(inner),
        TyKind::Void if is_eq => Some(on),
        _ => None,
    }
}

/// The bounds in force in a function's body.
fn env_of(tcx: &Tcx, owner: DefId) -> ParamEnv {
    ParamEnv {
        bounds: (tcx.sig_opt(owner)).map_or_else(Vec::new, |s| s.where_bounds.clone()),
    }
}

/// Every type argument of `f`, whose number the reader checked: where it may stand,
/// then its parameter's bounds.
fn names(sema: &mut Sema, f: FnRef, env: &ParamEnv, span: Span) {
    let Some(sig) = sema.tcx.sig_opt(f.def).cloned() else {
        return;
    };
    let params = sema.tcx.all_params(sig.generics);
    // An interface member's `Self` may follow them.
    let args = sema.tcx.list(f.args).to_vec();
    for (&p, &t) in params.iter().zip(&args) {
        argument(sema, p, t, env, (&params, &args), span);
    }
    // The bounds a method adds to its class's parameters.
    for (p, bounds) in &sig.where_bounds {
        let Some(at) = params.iter().position(|q| q == p) else {
            continue;
        };
        for &b in bounds {
            generic::check_bound(sema, args[at], b, env, (&params, &args), span);
        }
    }
}

/// The type `t` standing for `p`, as a call's inferred or written argument is
/// checked.
fn argument(
    sema: &mut Sema,
    p: ParamId,
    t: Ty,
    env: &ParamEnv,
    subst: (&[ParamId], &[Ty]),
    span: Span,
) {
    let tcx = &*sema.tcx;
    let param = tcx.param(p).clone();
    let boxed = tcx.lang_item_of(param.owner) == Some(LangItem::Boxed) && tcx.is_interface_ty(t);
    let behind_ref = matches!(
        param.implicit,
        Some(Implicit::Interface(_) | Implicit::Shape(_))
    );
    let whole = tcx.is_value_type(t) || matches!(tcx.kind(t), TyKind::Slice(_)) || boxed;
    if !whole && !(behind_ref && !matches!(tcx.kind(t), TyKind::Ref(_) | TyKind::Closure(_))) {
        let shown = tcx.ty_string(t);
        let text = format!("`{}` can't stand for `{shown}`", param.name);
        sema.emit(Diagnostic::new(Code::EN0701, text, span, ""));
        return;
    }
    positions::stored_argument(sema, t, boxed || behind_ref, span);
    generic::check_written(sema, span, t, env);
    for b in param.bounds {
        generic::check_bound(sema, t, b, env, subst, span);
    }
}

/// The interface that declares `member`, at `member`'s type arguments.
fn iface_of(tcx: &Tcx, member: FnRef) -> Option<Ty> {
    let adt = tcx.def(member.def).parent.and_then(|p| tcx.adt_of(p))?;
    let count = tcx.all_params(tcx.adt(adt).generics).len();
    let args = tcx.list(member.args).get(..count)?.to_vec();
    Some(tcx.mk_adt(adt, &args))
}

/// A `ty` is used as `iface`, an interface.
fn implements(sema: &mut Sema, ty: Ty, iface: Ty, env: &ParamEnv, span: Span) {
    if let Err(unmet) = satisfy::satisfy(sema, ty, iface, env, span) {
        unsatisfied(sema, ty, iface, &unmet.reason, span);
    }
}

fn unsatisfied(sema: &mut Sema, ty: Ty, iface: Ty, why: &str, span: Span) {
    let (ty, iface) = (sema.ty_str(ty), sema.ty_str(iface));
    let text = format!("`{ty}` does not satisfy `{iface}`: {why}");
    sema.emit(Diagnostic::new(Code::EN0419, text, span, ""));
}

/// What a reference or a `Box`, or a nullable one, is to.
pub(crate) fn pointee(tcx: &Tcx, t: Ty) -> Ty {
    match tcx.kind(t) {
        TyKind::Ref(inner) | TyKind::Boxed(inner) => inner,
        TyKind::Nullable(inner) => pointee(tcx, inner),
        _ => t,
    }
}
