//! Running one test: each run, and each case of a `test.each`, gets a VM or a process,
//! a heap and a directory of its own (SPEC 12.4; TESTING 4).

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use enrang_base::{SourceMap, Span};
use enrang_mono::Native;
use enrang_vm::{
    Capabilities, FrameLine, Grant, Io, Limits, PanicReport, PreparedProgram, RunUntil, Scope,
    StartAt, Vm, VmConfig, VmEvent, VmFault, faults,
};

use crate::channel::{self, Message};
use crate::file::{Built, Program, Run, Test, TestFile, TestKind};
use crate::process::{Executable, How, Reports};
use crate::{Outcome, Problem, Status, TestConfig, snippet, verdict};

const FUEL: u64 = 200_000_000;
const MEMORY: u64 = 256 << 20;
/// A case no list has, which asks a `test.each` how many it lists.
const PAST: u64 = i32::MAX as u64;

/// What one run of a test did.
pub struct Ran {
    pub end: End,
    pub messages: Vec<Message>,
    pub left: Left,
    /// Where it stopped, innermost first; a native run tells it for a panic alone.
    pub stack: Vec<FrameLine>,
    pub printed: String,
    /// What it used of `limit`, in the VM.
    pub fuel: Option<u64>,
    pub limit: u64,
    /// Whether it was still making the list of a `test.each`'s cases.
    pub listing: bool,
}

/// How a run ended.
pub enum End {
    Exited(i32),
    Panicked(PanicReport),
    /// In the VM.
    Fault(VmFault),
    OutOfFuel,
    /// Outside it: what the system ended the process with, and the runner's own clock.
    Signal(i32),
    OutOfTime,
}

/// The heap blocks a run left.
#[derive(Default)]
pub struct Left {
    pub blocks: u64,
    pub bytes: u64,
    /// Of each block, how big it is and where it was made; empty for a native run.
    pub at: Vec<(u64, Span)>,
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
        let ran = once(cfg, file, program, run, 0)?;
        return Ok(vec![judged(cfg, file, (test, run), test.id.clone(), &ran)]);
    }
    let whole = test.cases.is_none();
    let mut ran = once(cfg, file, program, run, PAST)?;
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
        let ran = once(cfg, file, program, run, case as u64)?;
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
    if cfg.ci && file.cell.native.is_none() {
        out.remark = grants(cfg, run);
    }
    out
}

fn once(
    cfg: &TestConfig,
    file: &TestFile,
    program: &Program,
    run: &Run,
    case: u64,
) -> Result<Ran, Problem> {
    let own = OwnDir::make()?;
    let dir = own.0.to_string_lossy().into_owned();
    match &program.built {
        Built::Vm(prepared) => in_vm(cfg, program, prepared, run, case, dir),
        Built::Native(made) => alone(cfg, file, program, made, [run.index as u64, case], &dir),
    }
}

/// Runs a test as a process, which nothing keeps from the rest of the machine.
fn alone(
    cfg: &TestConfig,
    file: &TestFile,
    program: &Program,
    made: &Executable,
    which: [u64; 2],
    dir: &str,
) -> Result<Ran, Problem> {
    let args = which.map(|n| n.to_string());
    let env = [("TMPDIR", dir)];
    let ended = (made.run(&cfg.dir, &args, Some(&env), &[], cfg.time))
        .map_err(|e| Problem::Refused(format!("cannot run a test: {e}")))?;
    let reports = Reports::read(&ended.reports);
    let messages = channel::messages(&reports.frames, &program.shown).map_err(Problem::Internal)?;
    let panic = reports.panic.map(|text| panic_of(&file.map, &text));
    let mut printed = String::from_utf8_lossy(&ended.stdout).into_owned();
    printed.push_str(&String::from_utf8_lossy(&ended.stderr));
    let left = reports.counts.map_or(Left::default(), |c| Left {
        blocks: c.blocks,
        bytes: c.bytes,
        at: Vec::new(),
    });
    Ok(Ran {
        end: match (ended.how, panic) {
            (How::OutOfTime, _) => End::OutOfTime,
            (_, Some(panic)) => End::Panicked(panic),
            (How::Exit(code), None) => End::Exited(code),
            (How::Signal(signal), None) => End::Signal(signal),
        },
        messages,
        left,
        stack: Vec::new(),
        printed,
        fuel: None,
        limit: 0,
        listing: false,
    })
}

/// A panic as a native program tells it (SPEC 9.1), with its places found again.
fn panic_of(map: &SourceMap, text: &str) -> PanicReport {
    let text = text.strip_prefix("panic: ").unwrap_or(text);
    let (message, stack) = text.rsplit_once("\nstack:\n").unwrap_or((text, ""));
    // Its first frame's place, which `stack` has too.
    let message = message.rsplit_once("\n  --> ").map_or(message, |m| m.0);
    let frame = |line: &str| {
        let (function, at) = line.trim().rsplit_once(" (")?;
        Some(FrameLine {
            function: function.to_owned(),
            at: place(map, at.strip_suffix(')')?)?,
        })
    };
    PanicReport {
        message: message.to_owned(),
        stack: stack.lines().filter_map(frame).collect(),
    }
}

/// The place that `file:line:column` names.
fn place(map: &SourceMap, text: &str) -> Option<Span> {
    let (rest, column) = text.rsplit_once(':')?;
    let (path, line) = rest.rsplit_once(':')?;
    let lo = map.find(Path::new(path), line.parse().ok()?, column.parse().ok()?)?;
    Some(Span { lo, hi: lo })
}

fn in_vm(
    cfg: &TestConfig,
    program: &Program,
    prepared: &Arc<PreparedProgram>,
    run: &Run,
    case: u64,
    dir: String,
) -> Result<Ran, Problem> {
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
    let mut vm = Vm::new(Arc::clone(prepared), config);
    let event = vm.run(RunUntil::Exit);
    let output = vm.output();
    let messages = channel::messages(&output.frames, &program.shown).map_err(Problem::Internal)?;
    let mut printed = String::from_utf8_lossy(&output.stdout).into_owned();
    printed.push_str(&String::from_utf8_lossy(&output.stderr));
    let leaks = vm.leaks();
    Ok(Ran {
        end: match event {
            VmEvent::Exited(code) => End::Exited(code),
            VmEvent::Panicked(panic) => End::Panicked(panic),
            VmEvent::Fault(fault) => End::Fault(fault),
            VmEvent::OutOfFuel | VmEvent::Paused => End::OutOfFuel,
        },
        messages,
        left: Left {
            blocks: leaks.len() as u64,
            bytes: leaks.iter().map(|l| l.0).sum(),
            at: leaks,
        },
        stack: vm.stack(),
        printed,
        fuel: Some(vm.fuel_used()),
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
