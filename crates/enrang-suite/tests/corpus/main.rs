//! The conformance corpus (TESTING 12): every program of `corpus/`, and every
//! near-miss of `tests/compile` that states what it prints, runs on each VM cell, and
//! its header says how the run must end. A cell's allocation count must be the other
//! cell's too. Each runs with the borrow oracle on, then on the allocator a kernel
//! uses, which must change nothing.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Mutex};

use enrang_diag::RenderOpts;
use enrang_driver::vm::faults::at;
use enrang_driver::vm::{
    FrameLine, Io, Limits, RunUntil, Vm, VmAllocator, VmConfig, VmEvent, prepare,
};
use enrang_driver::{CheckError, CheckOptions, MonoProgram, Root, Session, build, check_with};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{
    Harness, ProgramHeader, Text, corpus_programs, fixture_header, line_diff, mask_addresses,
    program_header, workspace_root,
};

const CELLS: [&str; 2] = ["vm64", "vm32"];

/// Every program ends long before.
const FUEL: u64 = 100_000_000;

/// How a run ended, as the header states it.
#[derive(Debug, PartialEq, Eq)]
enum End {
    Exit(i32),
    Panic(String),
    Fault(String),
}

struct Ran {
    end: End,
    stdout: String,
    stderr: String,
    made: u64,
    live: u64,
}

/// Compiles the program at `path` for `cell`.
fn compile(path: &Path, library: bool, cell: &str) -> Result<MonoProgram, String> {
    let options = CheckOptions {
        library_entry: library,
        ..CheckOptions::default()
    };
    let target = Arc::new(resolve(cell, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let failed = |session: &mut Session, e: CheckError| match e {
        CheckError::Later(_, what) => format!("not supported yet: {what}"),
        CheckError::Internal(e) => format!("internal error: {}", e.0),
        CheckError::Unreadable { .. } | CheckError::Aborted(_) => {
            session.render(&RenderOpts::default())
        }
    };
    let dir = path.parent().expect("a directory");
    let name = Path::new(path.file_name().expect("a name"));
    let checked = check_with(&mut session, dir, name, target, &options)
        .map_err(|e| failed(&mut session, e))?;
    let entry = checked.program.entry;
    let program = build(&mut session, &checked, Root::Start(entry));
    program.map_err(|e| failed(&mut session, e))
}

fn run(
    program: &MonoProgram,
    header: &ProgramHeader,
    allocator: VmAllocator,
) -> Result<Ran, String> {
    let limits = Limits {
        fuel: Some(FUEL),
        ..Limits::default()
    };
    let config = VmConfig {
        allocator,
        io: Io::Captured { stdin: Vec::new() },
        oracle: true,
        limits: Limits {
            max_memory: header.max_memory.unwrap_or(limits.max_memory),
            ..limits
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(prepare(program), config);
    let place = |stack: &[FrameLine]| match stack.first() {
        Some(frame) => at(&program.map, frame.at),
        None => "?".to_owned(),
    };
    let end = match vm.run(RunUntil::Exit) {
        VmEvent::Exited(status) => End::Exit(status),
        VmEvent::Panicked(p) => End::Panic(format!("\"{}\" at {}", p.message, place(&p.stack))),
        VmEvent::Fault(f) if f.soundness => return Err(f.render(&program.map)),
        VmEvent::Fault(f) => End::Fault(f.fault.kind.name().to_owned()),
        VmEvent::OutOfFuel | VmEvent::Paused => return Err("it ran out of fuel".to_owned()),
    };
    let counters = vm.counters();
    let output = vm.output();
    let text = |bytes| String::from_utf8(bytes).map_err(|_| "it printed no UTF-8".to_owned());
    Ok(Ran {
        end,
        stdout: text(output.stdout)?,
        stderr: text(output.stderr)?,
        made: counters.made,
        live: counters.blocks,
    })
}

/// What the header of the program at `path` says of a run on `cell`, against the run.
fn compare(path: &Path, header: &ProgramHeader, cell: &str, ran: &Ran) -> Result<(), String> {
    let name = path.file_name().expect("a name").to_string_lossy();
    let want = match (&header.panic, &header.fault) {
        (Some(p), _) => End::Panic(format!("\"{}\" at {name}:{}:{}", p.message, p.line, p.col)),
        (None, Some(kind)) => End::Fault(kind.clone()),
        (None, None) => End::Exit(header.status()),
    };
    if ran.end != want {
        return Err(format!(
            "it must end with {want:?}, and ended with {:?}\nstdout:\n{}stderr:\n{}",
            ran.end, ran.stdout, ran.stderr
        ));
    }
    let stated = match &header.stdout {
        Some(Text::Inline(text)) => text.clone(),
        Some(Text::File) => {
            let file = path.with_extension("stdout");
            fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?
        }
        None => String::new(),
    };
    let differs = header.differs.as_deref();
    let (stated, printed) = match differs {
        Some("address") => (mask_addresses(&stated), mask_addresses(&ran.stdout)),
        _ => (stated, ran.stdout.clone()),
    };
    // The stated bytes are the first cell's, when they differ between cells.
    if stated != printed && (differs.is_none_or(|d| d == "address") || cell == CELLS[0]) {
        return Err(format!("stdout differs:\n{}", line_diff(&stated, &printed)));
    }
    if let Some(stderr) = &header.stderr
        && *stderr != ran.stderr
    {
        return Err(format!(
            "stderr differs:\n{}",
            line_diff(stderr, &ran.stderr)
        ));
    }
    if let Some(allocs) = header.allocs
        && allocs != ran.made
    {
        return Err(format!(
            "it must make {allocs} allocations, and made {}",
            ran.made
        ));
    }
    if matches!(ran.end, End::Exit(_)) && ran.live != header.leaks {
        let (want, live) = (header.leaks, ran.live);
        return Err(format!("{live} allocations are live after it, not {want}"));
    }
    Ok(())
}

/// How many allocations each program made on the cells that ran it.
type Counts = Arc<Mutex<BTreeMap<PathBuf, (&'static str, u64)>>>;

fn case(path: &Path, cell: &'static str, counts: &Counts) -> Result<(), String> {
    let text = fs::read_to_string(path).expect("a program");
    let header = program_header(&text)?;
    let library = fixture_header(&text)?.library;
    let program = compile(path, library, cell)?;
    let ran = run(&program, &header, VmAllocator::Host)?;
    compare(path, &header, cell, &ran)?;
    // The two run out of a small memory at different places.
    if header.max_memory.is_none() {
        let own = run(&program, &header, VmAllocator::Enrang)?;
        if (&own.end, &own.stdout) != (&ran.end, &ran.stdout) {
            let (end, stdout) = (own.end, own.stdout);
            return Err(format!(
                "on `--allocator=enrang` it ends with {end:?} and prints:\n{stdout}"
            ));
        }
    }
    let before = counts
        .lock()
        .expect("no case panics holding it")
        .insert(path.to_owned(), (cell, ran.made));
    match before {
        Some((other, made)) if made != ran.made && header.differs.is_none() => Err(format!(
            "it made {made} allocations on {other} and {} on {cell}",
            ran.made
        )),
        _ => Ok(()),
    }
}

fn main() -> ExitCode {
    let mut h = Harness::new("corpus");
    let root = workspace_root();
    let counts = Counts::default();
    for path in corpus_programs(&root) {
        let text = fs::read_to_string(&path).expect("a program");
        let name = path
            .strip_prefix(&root)
            .expect("in the workspace")
            .display();
        let cells = program_header(&text).map(|header| header.cells);
        for cell in CELLS {
            if cells.as_ref().is_ok_and(|cells| !cells.on_vm(cell)) {
                continue;
            }
            let (path, counts) = (path.clone(), Arc::clone(&counts));
            h.case(format!("{name}/{cell}"), move || case(&path, cell, &counts));
        }
    }
    h.run()
}
