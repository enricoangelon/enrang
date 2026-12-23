//! The VM as the judge of the borrow checker (DEV_RUNTIME 2.3; M4 plan g.1): every
//! program that `check` passes and that has an entry is run with the borrow oracle on.
//! What has no `unsafe` of its own must never fault and never leak, and must do the same
//! on both layouts. The programs are the near-misses of `tests/compile`, of which every
//! body is made concrete, the programs of this suite that phase 3 passes, each of them
//! again with a repaired line of `mutants`, GenTypes' programs (TESTING 14), and the
//! examples of SPEC and of the explain pages. The corpus has a suite of its own,
//! GenOwn's programs are `genown`'s, and the attackers' are `attack`'s.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_diag::RenderOpts;
use enrang_driver::vm::{Io, Limits, RunUntil, Vm, VmConfig, VmEvent, prepare};
use enrang_driver::{CheckError, CheckOptions, Entry, Root, Session, build, check_with};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{
    Harness, Reported, TempDir, program_header, reported, rng_for, scaled, seed, typed_program,
    workspace_root,
};

use crate::mutants::{Host, hosts, repaired};
use crate::no_panic::{Text, groups};

/// Every loop of a program ends long before.
const FUEL: u64 = 20_000_000;

pub const LAYOUTS: &[&str] = &["vm64", "vm32"];

/// Programs that `check` passes and the compiler can't build, each with a piece of why. A
/// reference to an object as a smaller object type is one word at a parameter, where the
/// function is compiled per argument type; anywhere else it needs two, as an interface's
/// has. And variables that take all of a frame leave none of it for the values with no
/// name, which are counted when a program is built.
const LATER: &[(&str, &str)] = &[
    (
        "EN0435/a_frame_that_fits.pass.en",
        "the stack frame of `f` is too large",
    ),
    ("EN0435/wd-4.pass.en", "the stack frame of `f` is too large"),
    ("EN0440/c20.pass.en", "outside a function's parameter"),
    (
        "EN0609/h42-shape-2.pass.en",
        "outside a function's parameter",
    ),
    (
        "an object and a class where a shape is due (C20)",
        "outside a function's parameter",
    ),
];

/// How a program ended, and what it printed.
#[derive(Debug, PartialEq, Eq)]
pub struct Ended {
    pub how: String,
    pub stdout: String,
}

/// What the gate makes of a program on one layout.
#[derive(Debug, PartialEq, Eq)]
pub enum Judged {
    /// Phases 1 to 4 reject it.
    Rejected(String),
    /// It has no statement to run, or it is about the processor, which the VM has no part
    /// of.
    NoEntry,
    Ran(Ended),
}

fn rejected(report: String) -> Judged {
    let found = reported(&report);
    let of_the_processor = |r: &Reported| r.code.starts_with("EN09") || r.code == "EN1201";
    match !found.is_empty() && found.iter().all(of_the_processor) {
        true => Judged::NoEntry,
        false => Judged::Rejected(report),
    }
}

/// Compiles the program for `layout`, every body of it if `every` says so, and runs its
/// entry.
fn run(program: &Host, layout: &str, every: bool) -> Result<Judged, String> {
    let dir = TempDir::new("soundness");
    dir.write(&program.file, &program.text);
    for (name, text) in &program.imports {
        dir.write(name, text);
    }
    let options = CheckOptions {
        library_entry: program.library,
        ..CheckOptions::default()
    };
    let target = Arc::new(resolve(layout, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let failed = |session: &mut Session, e: CheckError| match e {
        CheckError::Later(_, what) => format!("not supported yet: {what}"),
        CheckError::Internal(e) => format!("internal error: {}", e.0),
        CheckError::Unreadable { .. } | CheckError::Aborted(_) => {
            session.render(&RenderOpts::default())
        }
    };
    let entry = Path::new(&program.file);
    let checked = match check_with(&mut session, dir.path(), entry, target, &options) {
        Ok(checked) => checked,
        Err(e @ CheckError::Aborted(_)) => return Ok(rejected(failed(&mut session, e))),
        Err(e) => return Err(failed(&mut session, e)),
    };
    let entry = checked.program.entry;
    if every {
        build(&mut session, &checked, Root::All).map_err(|e| failed(&mut session, e))?;
    }
    if matches!(entry, Entry::None) {
        return Ok(Judged::NoEntry);
    }
    let built = match build(&mut session, &checked, Root::Start(entry)) {
        Ok(built) => built,
        Err(e @ CheckError::Aborted(_)) => return Ok(rejected(failed(&mut session, e))),
        Err(e) => return Err(failed(&mut session, e)),
    };
    let config = VmConfig {
        io: Io::Captured { stdin: Vec::new() },
        oracle: true,
        limits: Limits {
            fuel: Some(FUEL),
            ..Limits::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(prepare(&built), config);
    let how = match vm.run(RunUntil::Exit) {
        VmEvent::Exited(status) => {
            let may_leak = ["unsafe", "mem.forget", "exit("];
            let own = !may_leak.iter().any(|word| program.text.contains(word));
            let leaks = vm.leaks();
            if own && !leaks.is_empty() {
                return Err(format!("it leaked {} allocations", leaks.len()));
            }
            format!("exit {status}")
        }
        VmEvent::Panicked(p) => format!("panic: {}", p.message),
        VmEvent::Fault(f) if f.soundness => return Err(f.render(&built.map)),
        VmEvent::Fault(f) => format!("fault: {}", f.fault.kind.name()),
        VmEvent::OutOfFuel | VmEvent::Paused => return Err("it ran out of fuel".to_owned()),
    };
    let stdout = String::from_utf8_lossy(&vm.output().stdout).into_owned();
    Ok(Judged::Ran(Ended { how, stdout }))
}

/// Runs the program on each of `layouts` that its header leaves, where it must do the
/// same.
pub fn judge(program: &Host, layouts: &[&str], every: bool) -> Result<Option<Judged>, String> {
    if let Some(why) = &program.broken {
        return Err(why.clone());
    }
    let on = |layout: &str| match program.target.as_deref() {
        None => true,
        Some(t) if t.starts_with("i386-linux") => layout == "vm32",
        Some(t) if t.starts_with("x86_64") && t.ends_with("linux") => layout == "vm64",
        // Freestanding and Windows programs name what the VM has no part of.
        Some(_) => false,
    };
    let stated = program_header(&program.text)?;
    let mut before = None;
    for layout in layouts {
        if !on(layout) || !stated.cells.has(layout) {
            continue;
        }
        let judged = run(program, layout, every).map_err(|e| format!("{layout}: {e}"))?;
        if let Some(before) = &before
            && stated.differs.is_none()
            && *before != judged
        {
            return Err(format!("the layouts differ: {before:?}, then {judged:?}"));
        }
        before = Some(judged);
    }
    Ok(before)
}

/// Judges each program, which `check` must pass, and says how many ran.
fn all_sound(programs: &[Host], layouts: &[&str], every: bool) -> usize {
    let mut ran = 0;
    let mut wrong = Vec::new();
    for program in programs {
        let later = LATER.iter().find(|(name, _)| program.name.ends_with(name));
        let why = match (judge(program, layouts, every), later) {
            (Err(why), Some((_, piece))) if why.contains(piece) => continue,
            (Ok(_), Some(_)) => "it builds now: take it out of `LATER`".to_owned(),
            (Ok(Some(Judged::Rejected(why))), None) => format!("`check` rejects it:\n{why}"),
            (Ok(judged), None) => {
                ran += usize::from(matches!(judged, Some(Judged::Ran(_))));
                continue;
            }
            (Err(why), _) => why,
        };
        wrong.push(format!("{}: {why}\n{}", program.name, program.text));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    ran
}

/// The near-misses of one code's directory, as paths from the workspace root.
pub fn passing(dir: &Path) -> Vec<String> {
    let files = fs::read_dir(dir).expect("a directory");
    let mut files: Vec<PathBuf> = files.map(|f| f.expect("an entry").path()).collect();
    files.retain(|f| f.to_string_lossy().ends_with(".pass.en"));
    files.sort();
    let root = workspace_root();
    let relative = |f: PathBuf| f.strip_prefix(&root).expect("under it").to_owned();
    (files.into_iter())
        .map(|f| relative(f).to_string_lossy().into_owned())
        .collect()
}

/// The examples of the document or pages `group` names, where many are fragments or
/// show an error: those `check` passes are judged, and there are at least `least`.
fn examples(group: &str, least: usize) {
    let mut programs = Vec::new();
    for (name, inputs) in groups() {
        for input in inputs.into_iter().filter(|_| name == group) {
            if let Text::Memory(text) = input.text {
                programs.push(Host::memory(input.name, text));
            }
        }
    }
    // One allocates more than a 32-bit address reaches.
    let layouts = &["vm64"];
    let shown = |p: &Host| !matches!(judge(p, layouts, false), Ok(Some(Judged::Rejected(_))));
    programs.retain(shown);
    let ran = all_sound(&programs, layouts, false);
    assert!(ran >= least, "only {ran} ran");
}

pub fn register(h: &mut Harness) {
    let root = workspace_root().join("tests/compile");
    let codes = fs::read_dir(&root).expect("the fixtures");
    let mut codes: Vec<PathBuf> = codes.map(|c| c.expect("an entry").path()).collect();
    codes.sort();
    // A few programs a case, so that the threads share the work.
    for dir in codes {
        let code = dir.file_name().expect("a name").to_string_lossy();
        for (part, files) in passing(&dir).chunks(8).enumerate() {
            let files = files.to_vec();
            h.case(format!("soundness/{code}/{part}"), move || {
                let programs: Vec<Host> = files.iter().map(|f| Host::disk(f)).collect();
                all_sound(&programs, LAYOUTS, true);
            });
        }
    }
    let mut own: Vec<Host> = hosts();
    // The attackers' run as `attack`'s own cases.
    own.retain(|host| {
        !["tests/compile/", "attack/"]
            .iter()
            .any(|p| host.name.starts_with(p))
    });
    let audited = crate::audit::accepted().into_iter();
    own.extend(audited.map(|(name, text)| Host::memory(name, text)));
    for (part, programs) in own.chunks(16).enumerate() {
        let programs = programs.to_vec();
        h.case(
            format!("soundness/the suite's programs/{part}"),
            move || {
                assert!(all_sound(&programs, LAYOUTS, false) > 0, "none ran");
            },
        );
    }
    // On both layouts at the full scale (TESTING 14).
    let layouts = &LAYOUTS[..scaled(1).min(2)];
    for (part, programs) in hosts().chunks(16).enumerate() {
        let programs = programs.to_vec();
        h.case(format!("soundness/repaired mutants/{part}"), move || {
            let programs: Vec<Host> = programs.iter().filter_map(repaired).collect();
            all_sound(&programs, layouts, false);
        });
    }
    for part in 0..8 {
        h.case(format!("soundness/GenTypes/{part}"), move || {
            let mut rng = rng_for(&format!("soundness/gen_types/{part}"));
            let programs: Vec<Host> = (0..scaled(12))
                .map(|n| {
                    let name = format!("program {n} of ENRANG_SEED={}", seed());
                    Host::memory(name, typed_program(&mut rng).text(None))
                })
                .collect();
            assert_eq!(all_sound(&programs, LAYOUTS, false), programs.len());
        });
    }
    h.case("soundness/SPEC's examples", || examples("docs/SPEC.md", 10));
    h.case("soundness/the explain pages' examples", || {
        examples("explain", 50);
    });
}
