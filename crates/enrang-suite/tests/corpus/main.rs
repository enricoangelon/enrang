//! The conformance corpus (TESTING 12): every program of `corpus/`, and every
//! near-miss of `tests/compile` that states what it prints, runs on each cell, and its
//! header says how the run must end. What it allocates, and what it says on stderr with
//! its panic and the stack of that, must be the same on every cell. In the VM each runs
//! with the borrow oracle on, then on the allocator a kernel uses, which must change
//! nothing; as machine code, with the optimizer and without, and with registers given
//! in three ways, which must change nothing either. Each file made is sound, is the one
//! that a build with symbols loads, and has no instruction that some x86-64 processor
//! lacks: the test-only decoder says so of all of them, `objdump` and `as` of the first
//! (TESTING 15.4 and 17).
//!
//! The VM's programs of hand-written MIR run as machine code too (`written.rs`).
//!
//! The programs of [`GenExpr`] run the same way, ten thousand expressions whose values
//! the generator works out itself (TESTING 14).

#![forbid(unsafe_code)]

mod edges;
mod written;

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, LazyLock, Mutex};
use std::time::Duration;

use enrang_diag::RenderOpts;
use enrang_driver::native::{AllocMode, CodegenOptions, Listing, NativeOptions, listed};
use enrang_driver::vm::faults::at;
use enrang_driver::vm::{
    FrameLine, Io, Limits, RunUntil, Vm, VmAllocator, VmConfig, VmEvent, prepare,
};
use enrang_driver::{CheckError, CheckOptions, MonoProgram, Root, Session, build, check_with};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::audit::{self, audit_text, round_trip};
use enrang_testkit::decode::{Features, Operand, RegClass, decode_all};
use enrang_testkit::elf::{Elf, check_executable, compare_loaded, compare_readelf};
use enrang_testkit::{
    EXPRS_PER_PROGRAM, ExprProgram, GenExpr, Harness, ProgramHeader, TempDir, Text,
    corpus_programs, fixture_header, line_diff, mask_addresses, program_header, rng_for, scaled,
    skip_oracle, tool, workspace_root,
};
use enrang_testrun::process::{Executable, How, Reports, signal_name};

const CELLS: [&str; 3] = ["vm64", "vm32", NATIVE];

/// Machine code for `x86_64-linux`.
const NATIVE: &str = "lx64";

/// Every program ends long before.
const FUEL: u64 = 100_000_000;
const TIME: Duration = Duration::from_secs(60);

/// How a run ended, as the header states it.
#[derive(Debug, PartialEq, Eq)]
enum End {
    Exit(i32),
    Panic(String),
    Fault(String),
}

#[derive(Debug, PartialEq, Eq)]
struct Ran {
    end: End,
    stdout: String,
    stderr: String,
    /// The panic it ended with, as SPEC 9.1 writes one.
    report: String,
    made: u64,
    live: u64,
}

/// Compiles the program at `path` for `cell`.
fn compile(path: &Path, library: bool, cell: &str) -> Result<MonoProgram, String> {
    let options = CheckOptions {
        library_entry: library,
        ..CheckOptions::default()
    };
    let row = if cell == NATIVE { "x86_64-linux" } else { cell };
    let target = Arc::new(resolve(row, &TargetOpts::default()).expect("a row").0);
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
    let mut report = String::new();
    let end = match vm.run(RunUntil::Exit) {
        VmEvent::Exited(status) => End::Exit(status),
        VmEvent::Panicked(p) => {
            report = p.render(&program.map);
            End::Panic(format!("\"{}\" at {}", p.message, place(&p.stack)))
        }
        VmEvent::Fault(f) if f.soundness => return Err(f.render(&program.map)),
        VmEvent::Fault(f) => End::Fault(f.fault.kind.name().to_owned()),
        VmEvent::OutOfFuel | VmEvent::Paused => return Err("it ran out of fuel".to_owned()),
    };
    let counters = vm.counters();
    let output = vm.output();
    Ok(Ran {
        end,
        stdout: text(output.stdout)?,
        stderr: text(output.stderr)?,
        report,
        made: counters.made,
        live: counters.blocks,
    })
}

fn text(bytes: Vec<u8>) -> Result<String, String> {
    String::from_utf8(bytes).map_err(|_| "it printed no UTF-8".to_owned())
}

/// Runs the program as a process, in a directory of its own.
fn run_native(program: &MonoProgram, code: CodegenOptions) -> Result<Ran, String> {
    let options = NativeOptions {
        code,
        symbols: false,
    };
    let bytes = written::made(program, &options)?;
    let dir = TempDir::new("corpus");
    let made = Executable::new("program", &bytes).map_err(|e| e.to_string())?;
    let ended = made.run(dir.path(), &[], Some(&[]), &[], TIME);
    let ended = ended.map_err(|e| e.to_string())?;
    let stderr = text(ended.stderr)?;
    let counts = Reports::read(&ended.reports).counts;
    let (end, counts) = match (ended.how, counts) {
        (How::Exit(status), Some(counts)) => (End::Exit(status), counts),
        (How::Exit(status), None) => return Err(format!("status {status}, and no counts")),
        (How::Signal(n), _) => {
            return Err(format!(
                "it was ended by {}\nstderr:\n{stderr}",
                signal_name(n)
            ));
        }
        (How::OutOfTime, _) => return Err("it ran out of time".to_owned()),
    };
    // A panic is the last thing a program says.
    let (stderr, report) = match stderr.rfind("panic: ") {
        Some(start) if end == End::Exit(101) => stderr.split_at(start),
        _ => (stderr.as_str(), ""),
    };
    let end = match report.split_once("\n  --> ") {
        Some((message, rest)) => {
            let message = message.trim_start_matches("panic: ");
            let at = rest.lines().next().unwrap_or("");
            End::Panic(format!("\"{message}\" at {at}"))
        }
        None => end,
    };
    Ok(Ran {
        end,
        stdout: text(ended.stdout)?,
        stderr: stderr.to_owned(),
        report: report.to_owned(),
        made: counts.made,
        live: counts.blocks,
    })
}

/// The features beside its level's whose instructions the `asm` of a program has, for
/// processors that `cpu.has` finds to have them.
fn asked(source: &str) -> Vec<&str> {
    let after = source.split("@requires(\"").skip(1);
    after.filter_map(|s| Some(s.split_once('"')?.0)).collect()
}

/// What must hold of the executable `code` makes of a program, whatever it does. With
/// `ask`, other tools say it too.
fn sound(
    program: &MonoProgram,
    code: CodegenOptions,
    asked: &[&str],
    ask: bool,
) -> Result<(), String> {
    let make = |symbols| written::made(program, &NativeOptions { code, symbols });
    let (plain, named) = (make(false)?, make(true)?);
    check_executable(&plain).map_err(|e| e.join("\n"))?;
    let elf = check_executable(&named).map_err(|e| e.join("\n"))?;
    compare_loaded(&plain, &named)?;
    // The names of the features agree, and every processor of the level has `syscall`.
    let level = format!("{} syscall {}", program.target.allowed, asked.join(" "));
    let allowed = Features::parse(&level)?;
    for section in elf.code() {
        let file = section.file();
        let text = audit::Text {
            bytes: &named[file.start as usize..file.end as usize],
            address: section.addr,
            mode: elf.mode(),
            allowed,
        };
        audit_text(&text).map_err(|found| {
            let found: Vec<String> = found.iter().take(5).map(|f| f.to_string()).collect();
            found.join("\n")
        })?;
    }
    if !ask {
        return Ok(());
    }
    let dir = TempDir::new("audit");
    let path = dir.join("program");
    fs::write(&path, &named).map_err(|e| e.to_string())?;
    compare_readelf(&path, &elf)?;
    let march = [&["generic64"], asked].concat().join("+");
    let rejected = round_trip(&path, &march)?.map_or(Vec::new(), |r| r.rejected);
    if let Some(first) = rejected.first() {
        return Err(format!("`as -march={march}` refuses {first}"));
    }
    let options = NativeOptions {
        code,
        symbols: true,
    };
    let text = listed(program, &options, Listing::Asm).map_err(|e| e.0)?;
    same_as_listed(&text, &named, &elf, &dir)
}

/// The instructions of each function, by its name. What another file has elsewhere is
/// left out, and a branch goes to an instruction by its number.
fn functions(bytes: &[u8], elf: &Elf) -> BTreeMap<String, Vec<String>> {
    let text = elf.section(".text").expect("code");
    let code = &bytes[text.file().start as usize..text.file().end as usize];
    let (first, end) = (text.memory().start, text.memory().end);
    let mut names: Vec<(u64, u64, &str)> = (elf.symbols.iter())
        // Neither what a file only names nor what the linker puts at the ends.
        .filter(|s| s.shndx != 0 && !["", "__text_start"].contains(&s.name.as_str()))
        .filter(|s| (first..end).contains(&s.value))
        .map(|s| (s.value, s.size, s.name.as_str()))
        .collect();
    names.sort();
    let ends = names.iter().skip(1).map(|n| n.0).chain([end]);
    let ends: Vec<u64> = ends.collect();
    let mut out = BTreeMap::new();
    for (&(at, size, name), end) in names.iter().zip(ends) {
        // `as` gives no sizes, and leaves nothing between two functions.
        let end = if size == 0 { end } else { at + size };
        let code = &code[(at - first) as usize..(end - first) as usize];
        let (insts, _) = decode_all(code, at, elf.mode());
        let number = |to: u64| insts.iter().position(|i| i.address == to);
        let lines = insts.iter().map(|i| {
            let elsewhere = |o: &Operand| match o {
                Operand::Target(_) => true,
                Operand::Mem(m) => m.base.is_some_and(|b| b.class == RegClass::Ip),
                _ => false,
            };
            let mut line = format!("{} {}", i.prefix.unwrap_or(""), i.mnemonic);
            for o in &i.operands {
                line += &match (elsewhere(o), i.target().and_then(number)) {
                    (true, Some(n)) if i.mnemonic != "call" => format!(" #{n}"),
                    (true, _) => " elsewhere".to_owned(),
                    (false, _) => format!(" {o}"),
                };
            }
            line
        });
        out.insert(name.to_owned(), lines.collect());
    }
    out
}

/// What `--emit=asm` prints is the program's code: `as` makes the same of it.
fn same_as_listed(text: &str, bytes: &[u8], elf: &Elf, dir: &TempDir) -> Result<(), String> {
    let Some(assembler) = tool("as") else {
        skip_oracle("as", 1, "not found");
        return Ok(());
    };
    let (source, object) = (dir.write("listed.s", text), dir.join("listed.o"));
    let mut command = assembler.command();
    command.arg("--64").arg("-o").arg(&object).arg(source);
    let ran = command.output().map_err(|e| e.to_string())?;
    if !ran.status.success() || !ran.stderr.is_empty() {
        let says = String::from_utf8_lossy(&ran.stderr);
        return Err(format!("`as` does not take the listing: {says}"));
    }
    let made = fs::read(&object).map_err(|e| e.to_string())?;
    let other = Elf::parse(&made)?;
    let (ours, theirs) = (functions(bytes, elf), functions(&made, &other));
    for (name, lines) in &ours {
        let listed = theirs.get(name).ok_or(format!("`{name}` is not listed"))?;
        if lines != listed {
            let diff = line_diff(&lines.join("\n"), &listed.join("\n"));
            return Err(format!("the listing of `{name}` differs:\n{diff}"));
        }
    }
    match theirs.len() == ours.len() {
        true => Ok(()),
        false => Err("the listing has functions the program lacks".to_owned()),
    }
}

/// Machine code made in each way, whose runs must be the same.
fn natively(path: &Path, header: &ProgramHeader, program: &MonoProgram) -> Result<Ran, String> {
    let seed = path
        .to_string_lossy()
        .bytes()
        .fold(7, |h: u64, b| h.wrapping_mul(31).wrapping_add(u64::from(b)));
    let ways = [
        (true, AllocMode::Linear),
        (false, AllocMode::None),
        (true, AllocMode::Chaos(seed)),
    ];
    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let asked = asked(&source);
    let mut first: Option<Ran> = None;
    for (simplify, regalloc) in ways {
        let code = CodegenOptions {
            simplify,
            regalloc,
            alloc_stats: true,
            ..CodegenOptions::default()
        };
        let way = format!("with `--opt={}`, {regalloc:?}", u8::from(simplify));
        sound(program, code, &asked, first.is_none()).map_err(|e| format!("{way}: {e}"))?;
        let mut ran = run_native(program, code).map_err(|e| format!("{way}: {e}"))?;
        // Each way puts the functions elsewhere.
        if header.differs.as_deref() == Some("address") {
            ran.stdout = mask_addresses(&ran.stdout);
        }
        match &first {
            None => first = Some(ran),
            Some(first) if *first != ran => {
                return Err(format!("{way} it does:\n{ran:#?}\nand not:\n{first:#?}"));
            }
            Some(_) => {}
        }
    }
    Ok(first.expect("a way"))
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

/// What each program did on the cell that ran it first, of what must be the same on all.
type Seen = Arc<Mutex<BTreeMap<PathBuf, First>>>;

struct First {
    cell: &'static str,
    made: u64,
    said: String,
}

fn case(path: &Path, cell: &'static str, seen: &Seen) -> Result<(), String> {
    let text = fs::read_to_string(path).expect("a program");
    let header = program_header(&text)?;
    let library = fixture_header(&text)?.library;
    let program = compile(path, library, cell)?;
    let ran = match cell {
        NATIVE => natively(path, &header, &program)?,
        _ => run(&program, &header, VmAllocator::Host)?,
    };
    compare(path, &header, cell, &ran)?;
    // The two run out of a small memory at different places.
    if header.max_memory.is_none() && cell != NATIVE {
        let own = run(&program, &header, VmAllocator::Enrang)?;
        if (&own.end, &own.stdout) != (&ran.end, &ran.stdout) {
            let (end, stdout) = (own.end, own.stdout);
            return Err(format!(
                "on `--allocator=enrang` it ends with {end:?} and prints:\n{stdout}"
            ));
        }
    }
    let said = ran.stderr + &ran.report;
    let mut seen = seen.lock().expect("no case panics holding it");
    match seen.get(path) {
        _ if header.differs.is_some() => Ok(()),
        Some(first) if first.made != ran.made => Err(format!(
            "it made {} allocations on {} and {} on {cell}",
            first.made, first.cell, ran.made
        )),
        Some(first) if first.said != said => Err(format!(
            "it does not say on {cell} what it says on {}:\n{}",
            first.cell,
            line_diff(&first.said, &said)
        )),
        Some(_) => Ok(()),
        None => {
            let made = ran.made;
            seen.insert(path.to_owned(), First { cell, made, said });
            Ok(())
        }
    }
}

/// Whether the program of `header` runs on `cell`: only the VM finds a fault, and has a
/// memory whose size a header can state.
fn runs_on(header: &ProgramHeader, cell: &str) -> bool {
    let of_vm = header.fault.is_some() || header.max_memory.is_some();
    header.cells.has(cell) && !(of_vm && cell == NATIVE)
}

/// How many programs of [`GenExpr`] a run makes at scale 1, and how many one case runs.
const GENERATED: usize = 100;
const A_CASE: usize = 10;

/// All of one generator, which walks through the edges of the conversions.
static PROGRAMS: LazyLock<Vec<ExprProgram>> = LazyLock::new(|| {
    let mut generator = GenExpr::new(rng_for("gen-expr"));
    let program = |_| generator.program(EXPRS_PER_PROGRAM);
    (0..scaled(GENERATED)).map(program).collect()
});

/// The programs from `first` on do what their generator says.
fn generated(first: usize, cell: &'static str) -> Result<(), String> {
    let dir = TempDir::new("gen-expr");
    for (n, made) in PROGRAMS.iter().enumerate().skip(first).take(A_CASE) {
        let path = dir.write(&format!("e{n}.en"), &made.source);
        let failed = |e: String| format!("program {n}: {e}\n{}", made.source);
        let program = compile(&path, false, cell).map_err(failed)?;
        let header = ProgramHeader {
            stdout: Some(Text::Inline(made.stdout.clone())),
            panic: Some(made.panic.clone()),
            exit: Some(made.exit),
            ..ProgramHeader::default()
        };
        let ran = match cell {
            NATIVE => natively(&path, &header, &program),
            _ => run(&program, &header, VmAllocator::Host),
        };
        ran.and_then(|ran| compare(&path, &header, cell, &ran))
            .map_err(failed)?;
    }
    Ok(())
}

fn main() -> ExitCode {
    let mut h = Harness::new("corpus");
    h.goldens("corpus");
    let root = workspace_root();
    let seen = Seen::default();
    for path in corpus_programs(&root) {
        let text = fs::read_to_string(&path).expect("a program");
        let name = path
            .strip_prefix(&root)
            .expect("in the workspace")
            .display();
        let header = program_header(&text);
        for cell in CELLS {
            if header.as_ref().is_ok_and(|h| !runs_on(h, cell)) {
                continue;
            }
            let (path, seen) = (path.clone(), Arc::clone(&seen));
            h.case(format!("{name}/{cell}"), move || case(&path, cell, &seen));
        }
    }
    for first in (0..scaled(GENERATED)).step_by(A_CASE) {
        for cell in CELLS {
            let name = format!("gen_expr/{first}/{cell}");
            h.case(name, move || generated(first, cell));
        }
    }
    written::cases(&mut h, &root);
    edges::cases(&mut h);
    h.run()
}
