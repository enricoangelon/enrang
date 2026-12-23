//! The library's own tests, `lib/tests/` (TESTING 9 and 18): each passes on both
//! layouts of the VM, and with the corpus they enter every function of `core`,
//! `alloc` and `os/vm` that has a body.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_diag::RenderOpts;
use enrang_driver::vm::{
    Capabilities, Grant, Io, Limits, RunUntil, Scope, StartAt, Vm, VmAllocator, VmConfig, prepare,
};
use enrang_driver::{Checked, Root, Session, build, check};
use enrang_hir as hir;
use enrang_mir::BodyOwner;
use enrang_mono::{MonoProgram, frame};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, TempDir, corpus_programs, in_parallel, workspace_root};
use enrang_testrun::{Reporter, TestConfig};

/// Library functions that no program on the VM can enter: the compiler writes the code
/// of the first ones, so their bodies say `unreachable()`, and the VM has no ports.
const NEVER: [&str; 5] = [
    "core/cpu::levelOf",
    "core/cpu::vendor",
    "core/fmt::fmtNested",
    "core/mem::__rt_start",
    "core/port::",
];

/// What the compiler calls where a program writes no call: for an allocation, a `+` of
/// strings, a print, a panic and a `?` that changes the error's type.
const HELPERS: [&str; 7] = [
    "::__rt_alloc",
    "::__rt_dealloc",
    "::__str_append",
    "::__str_concat",
    "::Console::",
    "::PanicBuf::",
    "::failureFromDisplay",
];

/// The functions of the library that a run entered, by path.
type Entered = BTreeSet<String>;

struct Made {
    checked: Checked,
    program: MonoProgram,
}

fn make(path: &Path, root: impl Fn(&Checked) -> Root) -> Made {
    let target = Arc::new(resolve("vm64", &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let dir = path.parent().expect("a directory");
    let name = Path::new(path.file_name().expect("a name"));
    let checked = check(&mut session, dir, name, target);
    let failed = |session: &mut Session| {
        let text = session.render(&RenderOpts::default());
        format!("{}:\n{text}", path.display())
    };
    let checked = checked.unwrap_or_else(|_| panic!("{}", failed(&mut session)));
    let root = root(&checked);
    let program = build(&mut session, &checked, root);
    let program = program.unwrap_or_else(|_| panic!("{}", failed(&mut session)));
    Made { checked, program }
}

/// Adds what a run from `start` enters; whether there was such a case. The program may
/// open files of `own` only: some of them try others, to be refused.
fn enter(
    made: &Made,
    start: StartAt,
    allocator: VmAllocator,
    own: &TempDir,
    entered: &mut Entered,
) -> bool {
    let dir = own.path().to_string_lossy().into_owned();
    let grant = |name: &str| Grant {
        allow: Scope::Only(vec![name.to_owned()]),
        deny: Scope::None,
    };
    let config = VmConfig {
        allocator,
        start,
        args: match start {
            StartAt::Entry => vec!["one".to_owned()],
            StartAt::Test { .. } => Vec::new(),
        },
        io: Io::Captured { stdin: Vec::new() },
        caps: Capabilities {
            read: grant(&dir),
            write: grant(&dir),
            env: grant("TMPDIR"),
            clock: false,
        },
        env: vec![("TMPDIR".to_owned(), dir)],
        dir: own.path().to_owned(),
        limits: Limits {
            fuel: Some(200_000_000),
            ..Limits::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(prepare(&made.program), config);
    vm.run(RunUntil::Exit);
    for (id, blocks) in vm.coverage().iter_enumerated() {
        if blocks.iter().all(|&n| n == 0) {
            continue;
        }
        if let BodyOwner::Fn(def) = made.program.instances[id].owner {
            entered.insert(made.checked.tcx.def(def).path.to_string());
        }
    }
    let last = vm.output().frames.last().cloned();
    // The kind of the last frame a test sent, and the byte the kind gives a meaning.
    last.is_none_or(|f| [f[3], f[8]] != [frame::ENDED, frame::NO_CASE])
}

/// Every path of a library function that has a body on the VM's targets.
fn functions(made: &Made) -> Entered {
    let bodies = made.checked.program.bodies.values();
    let own = bodies.filter_map(|body| match body.owner {
        hir::BodyOwner::Fn(def) => Some(made.checked.tcx.def(def)),
        _ => None,
    });
    let own = own.filter(|d| made.checked.tcx.module(d.module).library);
    own.map(|d| d.path.to_string()).collect()
}

/// The functions behind a `@lang` name, the methods of such classes among them, that
/// are in the program, and the calls by which some reach themselves.
fn loops(made: &Made) -> (Entered, Entered) {
    let tcx = &made.checked.tcx;
    let program = &made.program;
    let (mut seen, mut found) = (Entered::new(), Entered::new());
    for (id, inst) in program.instances.iter_enumerated() {
        let BodyOwner::Fn(def) = inst.owner else {
            continue;
        };
        let class = tcx.def(def).parent;
        let named = tcx
            .lang_item_of(def)
            .or_else(|| class.and_then(|c| tcx.lang_item_of(c)));
        if named.is_none() {
            continue;
        }
        seen.insert(tcx.def(def).path.to_string());
        let mut from = BTreeMap::new();
        let mut queue = VecDeque::from([id]);
        while let Some(at) = queue.pop_front() {
            for &to in &program.calls[at] {
                from.entry(to).or_insert_with(|| {
                    queue.push_back(to);
                    at
                });
            }
        }
        if let Some(&last) = from.get(&id) {
            let mut chain = vec![id, last];
            while *chain.last().expect("one") != id {
                chain.push(from[chain.last().expect("one")]);
            }
            let names = chain
                .iter()
                .rev()
                .map(|&i| match program.instances[i].owner {
                    BodyOwner::Fn(d) => tcx.def(d).path.to_string(),
                    other => format!("{other:?}"),
                });
            found.insert(names.collect::<Vec<_>>().join(" -> "));
        }
    }
    (seen, found)
}

/// The files of a directory.
fn files(dir: &str) -> Vec<PathBuf> {
    let found = fs::read_dir(workspace_root().join(dir))
        .expect("a directory")
        .map(|e| e.expect("an entry").path());
    let mut found: Vec<PathBuf> = found.collect();
    found.sort();
    found
}

pub fn register(h: &mut Harness) {
    for row in ["vm64", "vm32"] {
        h.case(&format!("library/its tests pass on {row}"), move || {
            let target = Arc::new(resolve(row, &TargetOpts::default()).expect("a row").0);
            let cfg = TestConfig {
                dir: workspace_root(),
                paths: vec![PathBuf::from("lib/tests")],
                filter: None,
                only_failed: false,
                bail: false,
                target: target.clone(),
                snippets: target,
                oracle: true,
                fuel: Some(200_000_000),
                strict: true,
                reporter: Reporter::Pretty,
                update: false,
                ci: true,
                allow_read: Scope::None,
                allow_write: Scope::None,
                jobs: 4,
                shuffle: None,
                color_blocks: false,
                color: false,
                json: false,
                again: String::new(),
            };
            let report = enrang_testrun::run(&cfg).expect("a report");
            assert!(!report.failed, "{}{}", report.stdout, report.stderr);
        });
    }
    h.case(
        "library/no function the compiler calls by itself reaches itself",
        || {
            let programs = [files("lib/tests"), files("tests/testrun/must-fail")].concat();
            let all: Vec<&PathBuf> = programs.iter().collect();
            let done = in_parallel(&all, |path| loops(&make(path, |_| Root::Tests)));
            let (mut seen, mut found) = (Entered::new(), Entered::new());
            for (helpers, loops) in done {
                seen.extend(helpers);
                found.extend(loops);
            }
            for name in HELPERS {
                assert!(
                    seen.iter().any(|h| h.contains(name)),
                    "no `{name}` in {seen:#?}"
                );
            }
            assert!(found.is_empty(), "{found:#?}");
        },
    );
    h.case(
        "library/its tests and the corpus enter every function",
        || {
            let mut programs = corpus_programs(&workspace_root());
            programs.retain(|p| {
                let p = p.to_string_lossy();
                ["/corpus/io/", "/corpus/panics/", "/corpus/alloc/"]
                    .iter()
                    .any(|d| p.contains(d))
            });
            // The failing tests write what the passing ones have no need to.
            programs.extend(files("lib/tests"));
            programs.extend(files("tests/testrun/must-fail"));
            let all: Vec<&PathBuf> = programs.iter().collect();
            let done = in_parallel(&all, |path| {
                let mut entered = Entered::new();
                let dir = TempDir::new("library");
                let own = path.to_string_lossy().ends_with(".test.en");
                let made = match own {
                    true => make(path, |_| Root::Tests),
                    false => make(path, |checked| Root::Start(checked.program.entry)),
                };
                if !own {
                    for allocator in [VmAllocator::Host, VmAllocator::Enrang] {
                        enter(&made, StartAt::Entry, allocator, &dir, &mut entered);
                    }
                }
                for (index, test) in made.program.tests.iter().enumerate() {
                    let mut case = 0;
                    let host = VmAllocator::Host;
                    while enter(
                        &made,
                        StartAt::Test { index, case },
                        host,
                        &dir,
                        &mut entered,
                    ) && test.each
                    {
                        case += 1;
                    }
                }
                (functions(&made), entered)
            });
            let mut missing: Entered = done.iter().flat_map(|d| d.0.iter().cloned()).collect();
            for (_, entered) in &done {
                missing.retain(|f| !entered.contains(f));
            }
            for name in NEVER {
                let before = missing.len();
                missing.retain(|f| !f.starts_with(name));
                assert!(missing.len() < before, "`{name}` is entered, or is gone");
            }
            assert!(
                missing.is_empty(),
                "{} are not entered:\n{missing:#?}",
                missing.len()
            );
        },
    );
}
