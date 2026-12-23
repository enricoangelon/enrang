//! The library through phase 3, which no compile runs over it: a compile takes what a
//! library function's marks declare as its contract, and builds and checks a library
//! body only when the program reaches it (M4 plan b.2, D31). Here every body, on every
//! target, passes the verifier and the borrow checker, and infers the contract its
//! marks declare; the golden `library/contracts.txt` lists every one of them, and an
//! item that several targets have has the same on each (A:2130).

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use enrang_borrowck::{ContractSet, contract, summary};
use enrang_diag::RenderOpts;
use enrang_driver::{Session, check_types, library_phase3};
use enrang_hir::{Contract, DefId, DefKind, Tcx};
use enrang_mir::BodyOwner;
use enrang_target::{TargetOpts, all_targets, resolve};
use enrang_testkit::{Harness, TempDir, golden, in_parallel};

/// The contract a caller of `def` sees. The facts on what a body moves are left out:
/// marks can't state them, and only the help of a user's EN0706 reads them.
fn seen(tcx: &Tcx, def: DefId) -> Contract {
    let mut c = (*contract(tcx, def)).clone();
    c.moves_or_writes.clear();
    c
}

/// Phase 3 of the whole library on `target`: how many contracts it compared, and what
/// `--emit=summary` says of each of its modules.
fn judge(target: &str) -> Result<(usize, BTreeMap<String, String>), String> {
    let dir = TempDir::new("library");
    dir.write("main.en", "");
    let spec = Arc::new(resolve(target, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let typed = check_types(&mut session, dir.path(), Path::new("main.en"), spec);
    let typed = typed.map_err(|e| format!("{e:?}"))?;
    let tcx = &typed.tcx;
    let declared: BTreeMap<DefId, Contract> = (typed.program.bodies.keys())
        .map(|&def| (def, seen(tcx, def)))
        .collect();
    let done = library_phase3(&mut session, &typed).map_err(|e| e.0)?;
    let reported = session.render(&RenderOpts::default());
    if !reported.is_empty() {
        return Err(reported);
    }
    let mut wrong = Vec::new();
    let mut compared = 0;
    for owner in done.mir.keys() {
        let BodyOwner::Fn(def) = *owner else { continue };
        let path = tcx.def(def).path.to_string();
        // The other OS layers hold signatures until their backends come.
        if path.starts_with("os/") && !path.starts_with("os/vm/") {
            continue;
        }
        // No code calls a destructor, so nothing reads its contract, and it takes no mark.
        if tcx.def(def).kind == DefKind::Dtor {
            continue;
        }
        compared += 1;
        let inferred = seen(tcx, def);
        if inferred != declared[&def] {
            wrong.push(format!(
                "{path}\n  its marks declare {:?}\n  its body does {inferred:?}",
                declared[&def]
            ));
        }
    }
    if !wrong.is_empty() {
        return Err(wrong.join("\n"));
    }
    let modules = (tcx.modules())
        .map(|(id, m)| {
            let text = summary::render(tcx, &ContractSet::default(), id);
            (m.path.to_string(), text)
        })
        .collect();
    Ok((compared, modules))
}

/// The contracts of every library module, each module's from the first target that has
/// it, and the items whose contract differs between targets. The layers of `os` are one
/// module to a program, so `os/vm/fs` and `os/linux/fs` hold the same items.
fn contracts() -> Result<(String, Vec<String>), String> {
    let mut listed: BTreeMap<String, String> = BTreeMap::new();
    let mut items: BTreeMap<(String, String), (&str, String)> = BTreeMap::new();
    let mut differ = Vec::new();
    let judged = in_parallel(all_targets(), |t| judge(t).map(|(_, modules)| modules));
    for (&target, modules) in all_targets().iter().zip(judged) {
        for (module, text) in modules? {
            let seen_as = match module.strip_prefix("os/").and_then(|m| m.split_once('/')) {
                Some((_, rest)) => format!("os/{rest}"),
                None => module.clone(),
            };
            for line in text.lines().skip(1) {
                let named = line.split_once("fn ").map_or(line, |(_, head)| head);
                let name = named.split('(').next().unwrap_or(named);
                let key = (seen_as.clone(), name.to_owned());
                let (first, seen) = items.entry(key).or_insert((target, line.to_owned()));
                if seen != line {
                    differ.push(format!("{module}\n  {first}: {seen}\n  {target}: {line}"));
                }
            }
            if text.lines().count() > 1 {
                listed.entry(module).or_insert(text);
            }
        }
    }
    let texts: Vec<String> = listed.into_values().collect();
    Ok((texts.join("\n"), differ))
}

pub fn register(h: &mut Harness) {
    for &target in all_targets() {
        h.case(
            format!("library/{target}: each body passes phase 3 and does what its marks declare"),
            move || {
                let (compared, _) = judge(target)?;
                assert!(compared > 250, "only {compared} bodies");
                Ok::<(), String>(())
            },
        );
    }
    h.case(
        "library/an item has one contract on every target, and the golden lists it",
        || {
            let (text, differ) = contracts()?;
            assert!(differ.is_empty(), "{}", differ.join("\n"));
            golden("pipeline", "library/contracts.txt", &text).map_err(|e| e.to_string())
        },
    );
}
