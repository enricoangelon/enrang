//! The VM on hand-written MIR (M4 plan a.5; D:108): what no source program can reach
//! while the compiler is right. The first line of each `.mir` file says how its `main`
//! ends:
//!
//! ```text
//! //! vm: exit 3
//! //! vm: panic integer overflow
//! //! vm: fault use after free
//! ```
//!
//! A panic or a fault is on the line that ends with `//~`; a program that calls the
//! host is in the library, whose lines no report shows. Each runs on both layouts, with
//! the borrow oracle on.

#![forbid(unsafe_code)]

mod caps;
mod memory;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use enrang_base::{FileOrigin, SourceMap, intern};
use enrang_diag::DiagCtx;
use enrang_hir::{CheckedProgram, Contract, DefId, IntrinsicName, ResultPerm, RetSources, Tcx};
use enrang_mir::{Body, BodyOwner, StatementKind, parse_module};
use enrang_mono::{BodyProvider, MonoError, Root, monomorphise};
use enrang_testkit::{Harness, workspace_root};
use enrang_vm::faults::FaultKind;
use enrang_vm::{Io, Limits, RunUntil, Vm, VmConfig, VmEvent, prepare};

/// The bodies of a module as they are.
struct Written<'a> {
    tcx: &'a Tcx,
    bodies: BTreeMap<BodyOwner, Arc<Body>>,
}

impl BodyProvider for Written<'_> {
    fn body(&mut self, owner: BodyOwner) -> Result<Option<Arc<Body>>, String> {
        Ok(self.bodies.get(&owner).cloned())
    }

    fn contract(&self, def: DefId) -> Arc<Contract> {
        let stated = self.tcx.contract_memo(def);
        stated.unwrap_or_else(|| {
            Arc::new(Contract {
                perms: Vec::new(),
                sources: RetSources::NoLoans,
                result: ResultPerm::None,
                through_fields: Vec::new(),
                through_read: Vec::new(),
                stores: Vec::new(),
                moves_or_writes: Vec::new(),
            })
        })
    }
}

/// How `main` of the module `text` ends on `layout`, with the line it ends on. `hit`
/// gets the name of each statement kind and intrinsic of the blocks it entered.
fn run(
    text: &str,
    layout: &str,
    hit: &mut BTreeSet<&'static str>,
) -> Result<(String, Option<usize>), String> {
    // Only `os/vm` calls the host.
    let module = match text.contains("host_call") {
        true => "module \"os/vm/test\";",
        false => "",
    };
    // On the header's line, so that each other keeps its number.
    let text = format!("target \"{layout}\"; {module} {text}");
    let (tcx, bodies) = parse_module(&text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let path = PathBuf::from("module.mir");
    map.add(path, Arc::from(text.as_str()), FileOrigin::User);
    let map = Arc::new(map);
    let bodies: BTreeMap<_, _> = (bodies.into_iter())
        .map(|b| (b.owner, Arc::new(b)))
        .collect();
    let named = |owner: &BodyOwner| match owner {
        BodyOwner::Fn(d) => tcx.def(*d).name() == Some(intern("main")),
        _ => false,
    };
    let main = bodies.keys().copied().find(named).ok_or("no `main`")?;
    let mut provider = Written { tcx: &tcx, bodies };
    let program = CheckedProgram::default();
    let mut dcx = DiagCtx::default();
    let root = Root::Body(main);
    let made = monomorphise(&tcx, &program, &mut provider, root, map, &mut dcx);
    let made = made.map_err(|e| match e {
        MonoError::Internal(text) | MonoError::Later(_, text) => text,
        MonoError::Aborted => "mono reported an error".to_owned(),
    })?;
    let config = VmConfig {
        oracle: true,
        io: Io::Captured { stdin: Vec::new() },
        limits: Limits {
            fuel: Some(1_000_000),
            ..Limits::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(prepare(&made), config);
    let line = |stack: &[enrang_vm::FrameLine]| {
        let at = stack.first()?.at;
        Some(made.map.loc(at.lo).line as usize)
    };
    let ended = vm.run(RunUntil::Exit);
    for (inst, counts) in vm.coverage().iter_enumerated() {
        let blocks = &made.bodies[inst].body.blocks;
        for (block, _) in blocks.iter().zip(counts).filter(|(_, n)| **n > 0) {
            for s in &block.stmts {
                hit.insert(s.kind.name());
                if let StatementKind::Intrinsic { kind, .. } = &s.kind {
                    hit.insert(kind.name().name());
                }
            }
        }
    }
    Ok(match ended {
        VmEvent::Exited(status) => (format!("exit {status}"), None),
        VmEvent::Panicked(p) => (format!("panic {}", p.message), line(&p.stack)),
        VmEvent::Fault(f) if f.fault.kind == FaultKind::Internal => return Err(f.render(&made.map)),
        VmEvent::Fault(f) => (format!("fault {}", f.fault.kind.name()), line(&f.stack)),
        VmEvent::OutOfFuel | VmEvent::Paused => ("no end".to_owned(), None),
    })
}

fn fixture(path: &Path, layout: &str) -> Result<(), String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let stated = text.lines().next().and_then(|l| l.strip_prefix("//! vm: "));
    let stated = stated.ok_or("its first line is no `//! vm: ` header")?;
    let marked = text.lines().position(|l| l.ends_with("//~")).map(|i| i + 1);
    let ended = run(&text, layout, &mut BTreeSet::new())?;
    match ended == (stated.to_owned(), marked) {
        true => Ok(()),
        false => Err(format!(
            "it must end with `{stated}` on line {marked:?}, not `{}` on line {:?}",
            ended.0, ended.1
        )),
    }
}

/// What no run reaches: mono folds the first four and makes the next seven plain
/// arithmetic and casts, a `FieldInit` becomes a store, `Nop` is left out, only `Built`
/// MIR has `Drop`, and only native code runs `asm`.
const NEVER_RUN: [&str; 15] = [
    "SizeOf",
    "AlignOf",
    "OffsetOf",
    "CpuHas",
    "IntAdd",
    "IntSub",
    "IntMul",
    "IntShl",
    "IntShr",
    "IntLess",
    "FloatCast",
    "FieldInit",
    "Nop",
    "Drop",
    "Asm",
];

/// Every fault but these has a program that ends with it: a leak is the runner's to
/// find once a run has ended, and valid MIR reaches no internal fault.
const NOT_WRITTEN: [FaultKind; 2] = [FaultKind::Leak, FaultKind::Internal];

/// The programs that end well enter blocks with every statement kind and intrinsic.
fn all_forms(files: &[PathBuf]) {
    let mut hit = BTreeSet::new();
    for path in files {
        let text = fs::read_to_string(path).expect("a fixture");
        if text.starts_with("//! vm: exit") {
            run(&text, "vm64", &mut hit).expect("its own case says why");
        }
    }
    let intrinsics = IntrinsicName::ALL.iter().map(|n| n.name());
    let all = StatementKind::ALL_NAMES.iter().copied().chain(intrinsics);
    let missing: Vec<&str> = all
        .filter(|n| hit.contains(n) == NEVER_RUN.contains(n))
        .collect();
    assert!(
        missing.is_empty(),
        "never run, or listed and run: {missing:?}"
    );
}

fn all_faults(files: &[PathBuf]) {
    let texts: Vec<String> = (files.iter())
        .map(|f| fs::read_to_string(f).expect("a fixture"))
        .collect();
    for kind in FaultKind::ALL {
        let header = format!("//! vm: fault {}\n", kind.name());
        let written = texts.iter().any(|t| t.starts_with(&header));
        assert_ne!(written, NOT_WRITTEN.contains(&kind), "{}", kind.name());
    }
}

fn main() -> ExitCode {
    let mut h = Harness::new("vm");
    let root = workspace_root().join("crates/enrang-vm/tests/vm");
    let mut all = Vec::new();
    for area in ["detectors", "forms", "host", "oracle"] {
        let files = fs::read_dir(root.join(area)).expect("the fixtures");
        let mut files: Vec<PathBuf> = files.map(|f| f.expect("an entry").path()).collect();
        files.sort();
        for path in files {
            let name = path.file_stem().expect("a name").to_string_lossy();
            for layout in ["vm64", "vm32"] {
                let path = path.clone();
                h.case(format!("{area}/{name}/{layout}"), move || {
                    fixture(&path, layout)
                });
            }
            all.push(path);
        }
    }
    let files = all.clone();
    caps::register(&mut h);
    memory::register(&mut h);
    h.case("every statement kind and intrinsic runs", move || {
        all_forms(&files)
    });
    h.case("every fault has a program that ends with it", move || {
        all_faults(&all)
    });
    h.run()
}
