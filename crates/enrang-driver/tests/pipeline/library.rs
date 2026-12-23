//! The library through phase 3, which no compile runs over it: a compile takes what a
//! library function's marks declare as its contract, and builds and checks a library
//! body only when the program reaches it (M4 plan b.2, D31). Here every body, on every
//! target, passes the verifier and the borrow checker, and infers the contract its
//! marks declare; the golden `library/contracts.txt` lists every one of them, and an
//! item that several targets have has the same on each (A:2130). No `asm` of it asks for
//! more than the target's processor has, which a build checks only of what it reaches
//! (ARCHITECTURE 7.13).

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;

use enrang_borrowck::{ContractSet, contract, summary};
use enrang_codegen::check_levels;
use enrang_diag::RenderOpts;
use enrang_driver::{Session, check_types, library_phase3};
use enrang_hir::{Contract, DefId, DefKind, Tcx};
use enrang_mir::{Body, BodyOwner, StatementKind};
use enrang_target::{TargetOpts, all_targets, resolve};
use enrang_testkit::{Harness, TempDir, golden, in_parallel};

/// The contract a caller of `def` sees. The facts on what a body moves are left out:
/// marks can't state them, and only the help of a user's EN0706 reads them.
fn seen(tcx: &Tcx, def: DefId) -> Contract {
    let mut c = (*contract(tcx, def)).clone();
    c.moves_or_writes.clear();
    c
}

/// What [`judge`] saw of a target's library.
struct Judged {
    /// How many contracts it compared.
    compared: usize,
    /// What `--emit=summary` says of each module.
    modules: BTreeMap<String, String>,
    /// How many `asm`s each module has, of those with any.
    asms: BTreeMap<String, usize>,
}

fn asms_of(body: &Body) -> usize {
    let stmts = body.blocks.iter().flat_map(|b| &b.stmts);
    stmts
        .filter(|s| matches!(s.kind, StatementKind::Asm(_)))
        .count()
}

/// Phase 3 of the whole library on `target`, and the check of levels of its `asm`s.
fn judge(target: &str) -> Result<Judged, String> {
    let dir = TempDir::new("library");
    // The one module with `asm` that no other imports.
    dir.write("main.en", "import { inb } from \"core/port\";\n");
    let spec = Arc::new(resolve(target, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let typed = check_types(&mut session, dir.path(), Path::new("main.en"), spec);
    let typed = typed.map_err(|e| format!("{e:?}"))?;
    let tcx = &typed.tcx;
    let declared: BTreeMap<DefId, Contract> = (typed.program.bodies.keys())
        .map(|&def| (def, seen(tcx, def)))
        .collect();
    let done = library_phase3(&mut session, &typed).map_err(|e| e.0)?;
    // `Atomic64` alone asks for more than an 80386 has with no `asm`, and a program there
    // is told so where it names it.
    let mut with_asm = done.mir.clone();
    with_asm.retain(|_, body| asms_of(body) > 0);
    check_levels(tcx, &with_asm, &mut session.dcx);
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
        let made = ["os/vm/", "os/linux_x64/"];
        if path.starts_with("os/") && !made.iter().any(|m| path.starts_with(m)) {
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
    let mut asms = BTreeMap::new();
    for (owner, body) in &with_asm {
        let def = owner.def(tcx).ok_or("an `asm` in no function")?;
        let module = tcx.def(def).path.module.to_string();
        *asms.entry(module).or_insert(0) += asms_of(body);
    }
    Ok(Judged {
        compared,
        modules,
        asms,
    })
}

/// How many `asm`s the text of each module of the library has, of those with any.
fn written() -> BTreeMap<String, usize> {
    let count = |text: &str| {
        let code = text.lines().filter(|l| !l.trim_start().starts_with("//"));
        code.map(|l| l.matches("asm(`").count()).sum::<usize>()
    };
    (enrang_rtlib::all_modules().iter())
        .map(|&(path, text)| (path.to_owned(), count(text)))
        .filter(|&(_, n)| n > 0)
        .collect()
}

/// The contracts of every library module, each module's from the first target that has
/// it, and the items whose contract differs between targets. The layers of `os` are one
/// module to a program, so `os/vm/fs` and `os/linux/fs` hold the same items.
fn contracts() -> Result<(String, Vec<String>), String> {
    let mut listed: BTreeMap<String, String> = BTreeMap::new();
    let mut items: BTreeMap<(String, String), (&str, String)> = BTreeMap::new();
    let mut differ = Vec::new();
    let judged = in_parallel(all_targets(), |t| judge(t).map(|j| j.modules));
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
    h.case("library/no `asm` escapes the check of levels", || {
        let mut found = BTreeMap::new();
        for judged in in_parallel(all_targets(), |t| judge(t).map(|j| j.asms)) {
            found.extend(judged?);
        }
        assert_eq!(found, written());
        Ok::<(), String>(())
    });
    for &target in all_targets() {
        h.case(
            format!("library/{target}: each body passes phase 3 and does what its marks declare"),
            move || {
                let compared = judge(target)?.compared;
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
