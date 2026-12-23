//! Phase 3 (ARCHITECTURE 5 and 6; M3 plan g.3): for every user module in topological
//! order, its bodies built by mirbuild and verified, the contracts of its functions
//! inferred, each body borrow-checked in owner order, then the module's own checks
//! (fitting, EN0418, a field initialiser's `this`).
//!
//! The verifier's failure on compiler-built MIR is a bug in the compiler (plan
//! i.4): [`Internal`], which the command line reports with exit status 3.

use std::collections::BTreeMap;

use enrang_borrowck::{BorrowFacts, ContractSet};
use enrang_diag::DiagCtx;
use enrang_hir::{CheckedProgram, ModuleId, Tcx};
use enrang_mir::{Bodies, Body, BodyOwner, verify};

use crate::interface::Store;

/// A bug in the compiler that phase 3 found: its message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Internal(pub String);

/// What phase 3 keeps of a program that passed it.
#[derive(Default)]
pub(crate) struct Phase3 {
    /// Every body, as built.
    pub mir: Bodies,
    /// What checking each body found that elaboration needs.
    pub facts: BTreeMap<BodyOwner, BorrowFacts>,
    /// The witnesses of every module's contracts and flags.
    pub contracts: ContractSet,
    /// The modules in topological order, each with its bodies in owner order.
    pub modules: Vec<(ModuleId, Vec<BodyOwner>)>,
}

/// The bodies of `bodies` in owner order ([`enrang_mir::owner_key`]).
pub(crate) fn in_owner_order<'a>(tcx: &Tcx, bodies: &'a Bodies) -> Vec<&'a Body> {
    let mut list: Vec<&Body> = bodies.values().collect();
    list.sort_by_cached_key(|b| enrang_mir::owner_key(tcx, b.owner));
    list
}

/// Runs phase 3 over every user module, or over every library module; its
/// diagnostics go to `dcx`, and the caller ends the phase.
///
/// A module with no source has its bodies in `store` ([`Store::settle`] says what
/// becomes of what phase 3 finds in one).
///
/// A compile runs it over the user's: what checking them needs of a library function
/// is the contract its marks declare, and [`crate::build`] checks a library body when
/// a program first reaches it. That each library body keeps to its declared contract
/// is the library's own test, which runs this over the library.
pub(crate) fn run(
    tcx: &Tcx,
    program: &CheckedProgram,
    library: bool,
    store: &mut Store,
    dcx: &mut DiagCtx,
) -> Result<Phase3, Internal> {
    let mut out = Phase3::default();
    let modules = program.modules.iter().copied();
    for module in modules.filter(|&m| tcx.module(m).library == library) {
        let mut bodies = enrang_mirbuild::build_program(tcx, program, module, dcx);
        bodies.extend(store.take_bodies(tcx.module(module).path));
        let order = verified_order(tcx, &bodies)?;
        let set = enrang_borrowck::infer_contracts(tcx, &bodies, dcx);
        for owner in &order {
            let facts = enrang_borrowck::check(tcx, &bodies, &bodies[owner], dcx);
            out.facts.insert(*owner, facts);
        }
        enrang_borrowck::check_module(tcx, program, &bodies, module, dcx);
        if !store.settle(tcx, program, module, &bodies, dcx) {
            // What its importers do wrong may be the file's fault.
            return Ok(out);
        }
        out.contracts.witnesses.extend(set.witnesses);
        out.contracts.class_witnesses.extend(set.class_witnesses);
        out.mir.extend(bodies);
        out.modules.push((module, order));
    }
    Ok(out)
}

/// The owners of a module's built `bodies` in owner order, each body verified
/// first ([`verify_built`]): phase 3 checks them in that order, so none is checked
/// unverified.
pub fn verified_order(tcx: &Tcx, bodies: &Bodies) -> Result<Vec<BodyOwner>, Internal> {
    let order: Vec<BodyOwner> = in_owner_order(tcx, bodies)
        .iter()
        .map(|b| b.owner)
        .collect();
    verify_built(tcx, bodies, &order)?;
    Ok(order)
}

/// Each body of `order` verified (plan g.3): compiler-built MIR that fails the
/// verifier is a bug in the compiler, [`Internal`], reported with exit status 3.
pub fn verify_built(tcx: &Tcx, bodies: &Bodies, order: &[BodyOwner]) -> Result<(), Internal> {
    for owner in order {
        if let Err(errors) = verify(tcx, &bodies[owner]) {
            let shown: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            return Err(Internal(format!(
                "the MIR of `{}` fails the verifier: {}",
                owner_name(tcx, *owner),
                shown.join("; ")
            )));
        }
    }
    Ok(())
}

/// A body's owner as an internal error names it.
pub(crate) fn owner_name(tcx: &Tcx, owner: BodyOwner) -> String {
    let source = match (owner.def(tcx), owner.module(tcx)) {
        (Some(d), _) => {
            let data = tcx.def(d);
            let segs: Vec<String> = data.path.segments.iter().map(|s| s.to_string()).collect();
            format!("{}::{}", data.path.module.as_str(), segs.join("::"))
        }
        (None, Some(m)) => format!("{} statements", tcx.module(m).path.as_str()),
        (None, None) => return format!("{owner:?}"),
    };
    match owner {
        BodyOwner::Arrow(_, a) => format!("{source} arrow #{}", a.0),
        BodyOwner::Shim(_) => format!("{source} implicit constructor"),
        _ => source,
    }
}
