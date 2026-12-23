//! Phase 5 (ARCHITECTURE 5, 11; M4 plan b.2): a program that passed `check`, made
//! concrete.

use std::collections::BTreeMap;
use std::sync::Arc;

use enrang_base::{FileId, Span};
use enrang_diag::{Code, DiagCtx, Diagnostic, Help};
use enrang_hir::{self as hir, Contract, DefId, Entry, TyKind};
use enrang_mir::{Bodies, Body, BodyOwner, ShimKind};
use enrang_mono::{BodyProvider, MonoError, MonoProgram, Root, monomorphise};

use crate::{CheckError, Checked, Internal, Session};

/// The bodies of a checked program, each elaborated when mono first asks for it.
struct Provider<'a> {
    checked: &'a Checked,
    made: BTreeMap<BodyOwner, Arc<Body>>,
}

impl Provider<'_> {
    /// The bodies no module's phase 3 built, `owner`'s among them, checked as phase 3
    /// checks one: a library function with its arrows, or the implicit constructor of
    /// a library class or of one with type defaults alone.
    fn unbuilt(&self, owner: BodyOwner) -> Result<Bodies, String> {
        let Checked { tcx, program, .. } = self.checked;
        let mut dcx = DiagCtx::default();
        let parent = match owner {
            BodyOwner::Shim(ShimKind::ImplicitCtor { class }) => {
                let TyKind::Adt(adt, _) = tcx.kind(class) else {
                    return Err("an implicit constructor of no class".to_owned());
                };
                let made = enrang_mirbuild::build_implicit_ctor(tcx, program, adt, &mut dcx);
                return Ok(made.into_iter().map(|b| (b.owner, b)).collect());
            }
            BodyOwner::Shim(kind) => return Err(format!("mono asked for the body of {kind:?}")),
            BodyOwner::Fn(d) | BodyOwner::Arrow(hir::BodyOwner::Fn(d), _) => d,
            _ => return Ok(Bodies::new()),
        };
        if !tcx.module(tcx.def(parent).module).library {
            return Ok(Bodies::new());
        }
        let Some(body) = program.bodies.get(&parent) else {
            return Ok(Bodies::new());
        };
        let built = enrang_mirbuild::build(tcx, program, body, &mut dcx);
        Ok(built.into_iter().map(|b| (b.owner, b)).collect())
    }
}

impl BodyProvider for Provider<'_> {
    fn body(&mut self, owner: BodyOwner) -> Result<Option<Arc<Body>>, String> {
        if let Some(body) = self.made.get(&owner) {
            return Ok(Some(Arc::clone(body)));
        }
        let Checked {
            tcx, mir, facts, ..
        } = self.checked;
        if let Some(body) = mir.get(&owner) {
            let body = enrang_borrowck::elaborate_drops(tcx, body.clone(), &facts[&owner]);
            let body = Arc::new(body);
            self.made.insert(owner, Arc::clone(&body));
            return Ok(Some(body));
        }
        let bodies = self.unbuilt(owner)?;
        let owners: Vec<BodyOwner> = bodies.keys().copied().collect();
        crate::verify_built(tcx, &bodies, &owners).map_err(|e| e.0)?;
        // What this could report, the library's own test does.
        let mut quiet = DiagCtx::default();
        let facts: Vec<_> = (bodies.values())
            .map(|b| enrang_borrowck::check(tcx, &bodies, b, &mut quiet))
            .collect();
        for (body, facts) in bodies.into_values().zip(facts) {
            let owner = body.owner;
            let body = enrang_borrowck::elaborate_drops(tcx, body, &facts);
            self.made.insert(owner, Arc::new(body));
        }
        Ok(self.made.get(&owner).cloned())
    }

    fn contract(&self, def: DefId) -> Arc<Contract> {
        enrang_borrowck::contract(&self.checked.tcx, def)
    }
}

/// Phase 5 of `check` and of a compile test (SPEC 13.1): what only a concrete program
/// shows, for a file with something to run. A freestanding target's roots are M9's.
pub fn check_root(session: &mut Session, checked: &Checked) -> Result<(), CheckError> {
    let entry = checked.program.entry;
    if entry == Entry::None || checked.tcx.target().is_freestanding() {
        return Ok(());
    }
    match build(session, checked, Root::Start(entry)) {
        // The program is right, though this compiler can't build it yet.
        Ok(_) | Err(CheckError::Later(..)) => Ok(()),
        Err(e) => Err(e),
    }
}

/// The concrete program `root` reaches in `checked`; what phase 5 reports is in the
/// session.
pub fn build(
    session: &mut Session,
    checked: &Checked,
    root: Root,
) -> Result<MonoProgram, CheckError> {
    if let Root::Start(Entry::None) = root {
        let file = session.map.file(FileId(0));
        let name = file.path.display();
        let text = format!("`{name}` has no top-level statements and no `main`");
        let start = Span {
            lo: file.start,
            hi: file.start,
        };
        let d = Diagnostic::new(Code::EN0310, text, start, "nothing in this file runs");
        let help =
            "write what the program does at the top level, or in `private function main(): void`";
        session.dcx.emit(d.with_help(Help::text(help)));
    }
    session.dcx.finish_phase().map_err(CheckError::Aborted)?;
    let mut provider = Provider {
        checked,
        made: BTreeMap::new(),
    };
    let made = monomorphise(
        &checked.tcx,
        &checked.program,
        &mut provider,
        root,
        Arc::clone(&session.map),
        &mut session.dcx,
    );
    let made = match made {
        Err(MonoError::Internal(text)) => return Err(CheckError::Internal(Internal(text))),
        Err(MonoError::Later(span, text)) => return Err(CheckError::Later(span, text)),
        Err(MonoError::Aborted) => None,
        Ok(program) => Some(program),
    };
    session.dcx.finish_phase().map_err(CheckError::Aborted)?;
    made.ok_or_else(|| CheckError::Internal(Internal("mono stopped with no report".to_owned())))
}
