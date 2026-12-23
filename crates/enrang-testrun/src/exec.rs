//! Running one test: each run, and each case of a `test.each`, gets a VM, a heap and
//! a directory of its own (SPEC 12.4; TESTING 4).

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use enrang_base::Span;
use enrang_mono::Native;
use enrang_vm::{
    Capabilities, FrameLine, Grant, Io, Limits, RunUntil, Scope, StartAt, Vm, VmConfig, VmEvent,
    faults,
};

use crate::channel::{self, Message};
use crate::file::{Program, Run, Test, TestFile, TestKind};
use crate::{Outcome, Problem, Status, TestConfig, snippet, verdict};

const FUEL: u64 = 200_000_000;
const MEMORY: u64 = 256 << 20;
/// A case no list has, which asks a `test.each` how many it lists.
const PAST: u64 = i32::MAX as u64;

/// What one run of a test did.
pub struct Ran {
    pub event: VmEvent,
    pub messages: Vec<Message>,
    /// The heap blocks it left: size, and where each was allocated.
    pub leaks: Vec<(u64, Span)>,
    /// Where it stopped, innermost first.
    pub stack: Vec<FrameLine>,
    pub printed: String,
    pub fuel: u64,
    pub limit: u64,
    /// Whether it was still making the list of a `test.each`'s cases.
    pub listing: bool,
}

/// Runs `test`, or each case of it.
pub fn run(cfg: &TestConfig, file: &TestFile, test: &Test) -> Result<Vec<Outcome>, Problem> {
    let plain = |status| Ok(vec![Outcome::new(test.id.clone(), status)]);
    let run = match &test.kind {
        TestKind::Skip => return plain(Status::Skip),
        TestKind::Todo => return plain(Status::Todo),
        TestKind::Compile(s) => return Ok(vec![snippet::run(cfg, file, test, s)?]),
        TestKind::Run(run) => run,
    };
    let program = file.program.as_ref().expect("a program that runs tests");
    if let Some(native) = &run.entry.native {
        let mut out = Outcome::new(test.id.clone(), Status::NativeOnly);
        if cfg.strict {
            verdict::fail(cfg, file, &mut out, verdict::native(test, native));
        } else {
            out.remark = format!(" ({})", reaches(file, native));
        }
        return Ok(vec![out]);
    }
    if !run.entry.each {
        let ran = once(cfg, program, run, 0)?;
        return Ok(vec![judged(cfg, file, (test, run), test.id.clone(), &ran)]);
    }
    let whole = test.cases.is_none();
    let mut ran = once(cfg, program, run, PAST)?;
    let Some(&Message::NoCase(count)) = ran.messages.last() else {
        ran.listing = true;
        return Ok(vec![judged(cfg, file, (test, run), test.id.clone(), &ran)]);
    };
    if count == 0 && whole {
        let mut out = Outcome::new(test.id.clone(), Status::Skip);
        out.remark = " (it lists no cases)".to_owned();
        return Ok(vec![out]);
    }
    let mut out = Vec::new();
    for case in 0..count {
        let id = format!("{}[{case}]", test.id);
        if test.cases.as_ref().is_some_and(|c| !c.picks(&id)) {
            continue;
        }
        let ran = once(cfg, program, run, case as u64)?;
        out.push(judged(cfg, file, (test, run), id, &ran));
        if cfg.bail && out.last().is_some_and(|o| o.status == Status::Fail) {
            break;
        }
    }
    Ok(out)
}

fn judged(
    cfg: &TestConfig,
    file: &TestFile,
    (test, run): (&Test, &Run),
    id: String,
    ran: &Ran,
) -> Outcome {
    let mut out = verdict::judge(cfg, file, (test, run), id, ran);
    if cfg.ci {
        out.remark = grants(cfg, run);
    }
    out
}

fn once(cfg: &TestConfig, program: &Program, run: &Run, case: u64) -> Result<Ran, Problem> {
    let own = OwnDir::make()?;
    let dir = own.0.to_string_lossy().into_owned();
    let limit = run.options.fuel.or(cfg.fuel).unwrap_or(FUEL);
    let config = VmConfig {
        oracle: cfg.oracle,
        limits: Limits {
            max_memory: run.options.memory.unwrap_or(MEMORY),
            fuel: Some(limit),
            ..Limits::default()
        },
        caps: Capabilities {
            read: grant(&cfg.allow_read, run, false, &dir),
            write: grant(&cfg.allow_write, run, true, &dir),
            env: Grant {
                allow: Scope::Only(vec!["TMPDIR".to_owned()]),
                deny: Scope::None,
            },
            clock: false,
        },
        start: StartAt::Test {
            index: run.index,
            case,
        },
        io: Io::Captured { stdin: Vec::new() },
        env: vec![("TMPDIR".to_owned(), dir)],
        dir: cfg.dir.clone(),
        ..VmConfig::default()
    };
    let mut vm = Vm::new(program.prepared.clone(), config);
    let event = vm.run(RunUntil::Exit);
    let output = vm.output();
    let messages = channel::messages(&output.frames, &program.shown).map_err(Problem::Internal)?;
    let mut printed = String::from_utf8_lossy(&output.stdout).into_owned();
    printed.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok(Ran {
        event,
        messages,
        leaks: vm.leaks(),
        stack: vm.stack(),
        printed,
        fuel: vm.fuel_used(),
        limit,
        listing: false,
    })
}

/// What a test may read, or write: its own directory, what its `allow` names, and
/// what the command line grants.
fn grant(given: &Scope, run: &Run, write: bool, own: &str) -> Grant {
    let allow = match given {
        Scope::All => Scope::All,
        _ => {
            let mut paths = own_paths(given, run, write);
            paths.push(own.to_owned());
            Scope::Only(paths)
        }
    };
    Grant {
        allow,
        deny: Scope::None,
    }
}

fn own_paths(given: &Scope, run: &Run, write: bool) -> Vec<String> {
    let mut paths = match given {
        Scope::Only(paths) => paths.clone(),
        _ => Vec::new(),
    };
    for named in run.options.allow.iter().filter(|a| a.write == write) {
        if !paths.contains(&named.path) {
            paths.push(named.path.clone());
        }
    }
    paths
}

/// A test's grants beyond its own directory, as `--ci` prints them.
fn grants(cfg: &TestConfig, run: &Run) -> String {
    let mut out = Vec::new();
    for (word, scope, write) in [
        ("read", &cfg.allow_read, false),
        ("write", &cfg.allow_write, true),
    ] {
        match (scope, own_paths(scope, run, write)) {
            (Scope::All, _) => out.push(format!("{word}: everything")),
            (_, paths) if !paths.is_empty() => out.push(format!("{word}: {}", paths.join(", "))),
            _ => {}
        }
    }
    match out.is_empty() {
        true => String::new(),
        false => format!("  (allowed {})", out.join("; ")),
    }
}

fn reaches(file: &TestFile, native: &Native) -> String {
    let what = match native.code {
        enrang_diag::Code::EN1202 => "a system call",
        enrang_diag::Code::EN1203 => "port I/O",
        enrang_diag::Code::EN1205 => "an interrupt handler",
        _ => "`asm`",
    };
    format!("{what} at {}", faults::at(&file.map, native.span))
}

/// A directory only one run of a test uses, gone with it.
struct OwnDir(PathBuf);

impl OwnDir {
    fn make() -> Result<OwnDir, Problem> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let name = format!("enrang-test-{}-{n}", std::process::id());
            let path = std::env::temp_dir().join(name);
            match fs::create_dir(&path) {
                Ok(()) => return Ok(OwnDir(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => {
                    let text = format!("cannot make `{}` for a test: {e}", path.display());
                    return Err(Problem::Refused(text));
                }
            }
        }
    }
}

impl Drop for OwnDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
