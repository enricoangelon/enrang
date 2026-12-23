//! `enrang run [file] [-- args]` (ARCHITECTURE 11): builds a program and runs it as a
//! process, or runs it in the VM with `--vm`.
//!
//! The program has the process's own streams, and its exit status: 101 after a panic
//! (SPEC 9.1), 128 more than the signal that ended a process, as in a shell; in the VM
//! 101 after a fault or the last of its fuel too, and 3 after a fault in a program with
//! no `unsafe` of its own, which is a bug of the compiler's.

use std::io::Write;
use std::os::unix::process::ExitStatusExt;
use std::process::Command;
use std::sync::Arc;
use std::time::Duration;

use enrang_diag::{Code, Diagnostic, Help, Milestone};
use enrang_driver::native::NativeOptions;
use enrang_driver::vm::{
    self, Capabilities, FaultKind, Grant, Io, Limits, RunUntil, Scope, Vm, VmAllocator, VmConfig,
    VmEvent, VmFault, faults,
};
use enrang_driver::{CheckOptions, MonoProgram, Session};
use enrang_target::{TargetOpts, resolve};
use enrang_testrun::process::{Executable, How, signal_name, start as start_process};

use crate::Env;
use crate::check::{Run, entry, resolve_target};
use crate::commands::Working;
use crate::flags::{self, Common, Flag, Given};
use crate::manifest;
use crate::native;
use crate::outcome::{EXIT_FAILURE, EXIT_INTERNAL, EXIT_SUCCESS, EXIT_USAGE, Outcome};
use crate::report::complaint;

pub(crate) const RUN: Working = Working {
    name: "run",
    usage: "run [file] [-- args]",
    summary: "Build a program and run it, or run it in the VM with `--vm`",
    since: Milestone::M4,
};

const USAGE: &str = "enrang run [file] [flags] [-- args]";

/// The one that chooses the VM, and those it takes.
const VM_FLAGS: &[Flag] = &[
    Flag("--vm", "Run in the VM, which checks every memory access"),
    Flag(
        "--allow-read[=<paths>]",
        "Let the program read these paths, or all",
    ),
    Flag(
        "--allow-write[=<paths>]",
        "Let it write these paths, or all",
    ),
    Flag(
        "--allow-env[=<names>]",
        "Let it read these environment variables, or all",
    ),
    Flag(
        "--allow-clock",
        "Give it the real time, not one that starts at 0",
    ),
    Flag(
        "--allow-net[=<hosts>]",
        "Let it use the network, once Enrang has an API for that",
    ),
    Flag(
        "--deny-read[=<paths>]",
        "Refuse these paths, whatever is allowed",
    ),
    Flag("--deny-write[=<paths>]", "The same for writing"),
    Flag("--deny-env[=<names>]", "The same for environment variables"),
    Flag("--deny-clock", "Keep the clock that starts at 0"),
    Flag(
        "--deny-net[=<hosts>]",
        "Refuse these hosts, whatever is allowed",
    ),
    Flag("-A", "Allow everything above"),
    Flag("--layout=<layout>", "vm64 or vm32"),
    Flag(
        "--allocator=<which>",
        "host, which catches every misuse, or enrang, the library's own",
    ),
    Flag(
        "--oracle",
        "Check every use of a reference against its borrow",
    ),
    Flag("--fuel=<n>", "Stop after this many MIR statements"),
    Flag(
        "--max-memory=<size>",
        "The memory it may use, 1G unless given",
    ),
    Flag(
        "--max-stack=<size>",
        "The stack it may use, 8M unless given",
    ),
];

const COMMON: &[(&str, &str)] = &[
    (
        "--target=<target>",
        "x86_64-linux; `enrang targets` lists what is to come",
    ),
    ("--cpu=<level>", "A CPU level or an alias"),
    ("--float=<strategy>", "soft, sse2 or x87"),
    ("--color=<when>", "auto, always or never"),
    (
        "--error-format=<format>",
        "human or json, for what compiling reports",
    ),
];

fn help() -> String {
    format!(
        "{}.\n\nUsage: {USAGE}\n\nWith no file, `run` takes the entry of `{}` in this directory. What follows `--`\ngoes to the program, which reaches what any program of yours does.\n\nFlags:\n{}\nIn the VM, with `--vm`, it reaches its standard streams and what these flags grant:\n{}",
        RUN.summary,
        manifest::FILE,
        flags::rows(native::FLAGS, COMMON),
        flags::more_rows(VM_FLAGS),
    )
}

pub(crate) fn command(args: &[String], color: bool, env: &mut Env<'_>) -> Outcome {
    let end = args.iter().position(|arg| arg == "--");
    let (own, rest) = args.split_at(end.unwrap_or(args.len()));
    if let Some(help) = flags::help(own, USAGE, help) {
        return help;
    }
    let program_args = rest.iter().skip(1).cloned().collect();
    run(own, program_args, color, env).unwrap_or_else(|failed| failed)
}

fn run(
    args: &[String],
    program_args: Vec<String>,
    color: bool,
    env: &mut Env<'_>,
) -> Result<Outcome, Outcome> {
    let all: Vec<Flag> = (VM_FLAGS.iter().chain(native::FLAGS)).copied().collect();
    let (given, rest) = flags::split(args, "run", USAGE, &all, &[])?;
    let names: Vec<&str> = all.iter().map(Flag::name).collect();
    let (mut common, files) = flags::parse(&rest, "run", USAGE, &names)?;
    common.trace = given.value("--trace").map(str::to_owned);
    if common.emit.is_some() {
        return Err(complaint(
            "`--emit` is a flag of `enrang check` and `enrang build`",
            None,
            Some(USAGE),
        ));
    }
    let file = match files.as_slice() {
        [] => None,
        [file] => Some(*file),
        _ => {
            let help = "the program's own arguments go after `--`";
            return Err(complaint(
                "`enrang run` takes one file",
                Some(help),
                Some(USAGE),
            ));
        }
    };
    refuse_other(&given, &common)?;
    let how = match given.has("--vm") {
        true => Engine::Vm(Box::new(config(&given)?)),
        false => Engine::Native(native::options(&given)?),
    };
    let manifest = manifest::read(env.dir)?;
    let mut run = Run {
        session: Session::new(),
        json: common.json,
        color: common.color.paints(color),
    };
    for diag in flags::deferred_diagnostics(&common.deferred) {
        run.session.dcx.emit(diag);
    }
    let target = match given.one_of("--layout", LAYOUTS)? {
        _ if !given.has("--vm") => resolve_target(&common, manifest.as_ref(), &mut run.session),
        row => {
            let row = row.unwrap_or(LAYOUTS[0]);
            let (row, _) = resolve(row, &TargetOpts::default()).expect("a row of the VM");
            Some(Arc::new(row))
        }
    };
    let (Ok(()), Some(target)) = (run.session.dcx.finish_phase(), target) else {
        return Err(run.finish(EXIT_USAGE));
    };
    let file = entry(file, "run", manifest.as_ref(), env.dir, &mut run.session);
    let (Ok(()), Some(file)) = (run.session.dcx.finish_phase(), file) else {
        return Err(run.finish(EXIT_USAGE));
    };
    let (run, _, program) =
        native::program(run, "run", env.dir, &file, target, &CheckOptions::default())?;
    match how {
        Engine::Vm(config) => {
            let config = VmConfig {
                args: program_args,
                dir: env.dir.to_path_buf(),
                ..*config
            };
            Ok(in_vm(run, &program, config, env, given.has("--allow-net")))
        }
        Engine::Native(options) => {
            let (run, bytes) = native::machine_code(run, &program, &options)?;
            let name = file.file_stem().unwrap_or_default().to_string_lossy();
            Ok(process(run, &name, &bytes, &program_args, env))
        }
    }
}

enum Engine {
    Vm(Box<VmConfig>),
    Native(NativeOptions),
}

const LAYOUTS: &[&str] = &["vm64", "vm32"];

/// Refuses the flags of the way of running that was not chosen, which would do nothing.
fn refuse_other(given: &Given, common: &Common) -> Result<(), Outcome> {
    let vm = given.has("--vm");
    let native = [
        ("--target", common.target.is_some()),
        ("--cpu", common.cpu.is_some()),
        ("--float", common.float.is_some()),
    ];
    let native = (native.into_iter().filter(|f| f.1).map(|f| f.0)).chain(
        native::FLAGS
            .iter()
            .map(Flag::name)
            .filter(|f| given.has(f)),
    );
    let of_vm = VM_FLAGS.iter().map(Flag::name).filter(|f| given.has(f));
    let other = match vm {
        true => native.collect::<Vec<_>>(),
        false => of_vm.collect(),
    };
    let Some(flag) = other.first() else {
        return Ok(());
    };
    let (text, help) = match (vm, *flag) {
        (true, "--target" | "--cpu" | "--float") => (
            format!("`{flag}` has no meaning in the VM"),
            "with `--vm` the layout is chosen by `--layout=vm64` or `--layout=vm32`",
        ),
        (true, _) => (
            format!("`{flag}` has no meaning in the VM"),
            "it is for native code, which `enrang run` makes without `--vm`",
        ),
        (false, _) => (
            format!("`{flag}` works only in the VM"),
            "add `--vm`; a native program reaches what any program of yours does",
        ),
    };
    Err(complaint(&text, Some(help), Some(USAGE)))
}

/// Runs an executable as a process: with this one's own streams, or, when the command
/// line is itself a test's, with streams kept for its [`Outcome`].
fn process(mut run: Run, name: &str, bytes: &[u8], args: &[String], env: &mut Env<'_>) -> Outcome {
    let mut stderr = run.render();
    let made = match Executable::new(name, bytes) {
        Ok(made) => made,
        Err(error) => return unstarted(stderr, &error),
    };
    let (how, stdout) = if env.live {
        // Before anything the program prints; with no stderr there is nobody to tell.
        let _ = std::io::stderr().write_all(stderr.as_bytes());
        stderr.clear();
        let started = start_process(Command::new(made.path()).args(args).current_dir(env.dir));
        // Gone while the program runs, so that nothing which ends this process leaves it.
        drop(made);
        let status = match started.and_then(|mut child| child.wait()) {
            Ok(status) => status,
            Err(error) => return unstarted(stderr, &error),
        };
        let how = match status.code() {
            Some(code) => How::Exit(code),
            None => How::Signal(status.signal().unwrap_or_default()),
        };
        (how, String::new())
    } else {
        let mut stdin = Vec::new();
        let _ = env.stdin.read_to_end(&mut stdin);
        match made.run(env.dir, args, None, &stdin, Duration::MAX) {
            Ok(ended) => {
                stderr.push_str(&String::from_utf8_lossy(&ended.stderr));
                (
                    ended.how,
                    String::from_utf8_lossy(&ended.stdout).into_owned(),
                )
            }
            Err(error) => return unstarted(stderr, &error),
        }
    };
    let code = match how {
        How::Exit(code) => code as u8,
        How::Signal(signal) => {
            let text = format!("error: the program was ended by {}\n", signal_name(signal));
            stderr.push_str(&text);
            128u8.wrapping_add(signal as u8)
        }
        How::OutOfTime => EXIT_FAILURE,
    };
    Outcome {
        stdout,
        stderr,
        code,
    }
}

fn unstarted(mut stderr: String, error: &std::io::Error) -> Outcome {
    stderr.push_str(&format!(
        "error: cannot run the program: {}\n",
        error.kind()
    ));
    Outcome::fail(stderr, EXIT_FAILURE)
}

/// What the flags say of the VM and of what the program may reach.
fn config(given: &Given) -> Result<VmConfig, Outcome> {
    let all = given.has("-A");
    let grant = |what: &str| Grant {
        allow: match all {
            true => Scope::All,
            false => given.scope(&format!("--allow-{what}")),
        },
        deny: given.scope(&format!("--deny-{what}")),
    };
    let caps = Capabilities {
        read: grant("read"),
        write: grant("write"),
        env: grant("env"),
        clock: (all || given.has("--allow-clock")) && !given.has("--deny-clock"),
    };
    let usual = Limits::default();
    // What the process was given, and only when the program may see some of it.
    let env = match &caps.env.allow {
        Scope::None => Vec::new(),
        _ => std::env::vars_os()
            .filter_map(|(k, v)| Some((k.into_string().ok()?, v.to_string_lossy().into_owned())))
            .collect(),
    };
    Ok(VmConfig {
        allocator: match given.one_of("--allocator", &["host", "enrang"])? {
            Some("enrang") => VmAllocator::Enrang,
            _ => VmAllocator::Host,
        },
        oracle: given.has("--oracle"),
        limits: Limits {
            max_memory: given.size("--max-memory")?.unwrap_or(usual.max_memory),
            max_stack: given.size("--max-stack")?.unwrap_or(usual.max_stack),
            fuel: given.number("--fuel")?,
        },
        caps,
        env,
        ..VmConfig::default()
    })
}

/// Runs `program`: with the process's own streams, or, when the command line is
/// itself a test's, with streams kept for its [`Outcome`].
fn in_vm(
    mut run: Run,
    program: &MonoProgram,
    mut config: VmConfig,
    env: &mut Env<'_>,
    net: bool,
) -> Outcome {
    let limit = config.limits.fuel;
    if !env.live {
        let mut stdin = Vec::new();
        let _ = env.stdin.read_to_end(&mut stdin);
        config.io = Io::Captured { stdin };
    }
    let mut stderr = run.render();
    if net {
        stderr.push_str("note: Enrang has no network API yet, so `--allow-net` allows nothing\n");
    }
    if env.live {
        // Before anything the program prints; with no stderr there is nobody to tell.
        let _ = std::io::stderr().write_all(stderr.as_bytes());
        stderr.clear();
    }
    let mut vm = Vm::new(vm::prepare(program), config);
    let event = vm.run(RunUntil::Exit);
    let output = vm.output();
    stderr.push_str(&String::from_utf8_lossy(&output.stderr));
    let map = Arc::clone(&run.session.map);
    let mut code = match event {
        // As a process's status, its low 8 bits.
        VmEvent::Exited(code) => code as u8,
        VmEvent::Panicked(panic) => {
            stderr.push_str(&panic.render(&map));
            EXIT_PANIC
        }
        VmEvent::Fault(fault) => {
            if fault.fault.kind == FaultKind::WildPointer {
                run.session.dcx.emit(wild_pointer(&fault, &run));
                stderr.push_str(&run.render());
            } else {
                stderr.push_str(&fault.render(&map));
            }
            if fault.soundness {
                EXIT_INTERNAL
            } else {
                EXIT_PANIC
            }
        }
        VmEvent::OutOfFuel | VmEvent::Paused => {
            let n = limit.unwrap_or_default();
            let stack = vm.stack();
            let (at, trace) = (faults::arrow(&map, &stack), faults::trace(&map, &stack));
            let text = format!("error: the program ran out of fuel after {n} statements");
            stderr.push_str(&format!("{text}\n{at}{trace}"));
            EXIT_PANIC
        }
    };
    if let Some(lost) = output.lost {
        stderr.push_str(&format!("error: {lost}\n"));
        if code == EXIT_SUCCESS {
            code = EXIT_FAILURE;
        }
    }
    Outcome {
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr,
        code,
    }
}

/// A program's status after a panic (SPEC 9.1), and after what else stops it.
const EXIT_PANIC: u8 = 101;

/// EN1204: an address made from a number, which only real hardware has something at.
fn wild_pointer(f: &VmFault, run: &Run) -> Diagnostic {
    let text = "this program cannot run in the VM: it uses an address made from a number";
    let mut d = match f.stack.first() {
        Some(first) => {
            Diagnostic::new(Code::EN1204, text, first.at, "this touches physical memory")
        }
        None => Diagnostic::spanless(Code::EN1204, text),
    };
    d = d.note(f.fault.message.clone());
    if f.stack.len() > 1 {
        let lines = faults::stack_lines(&run.session.map, &f.stack);
        d = d.note(format!("stack:\n{}", lines.join("\n")));
    }
    d.with_help(Help::text("only a native build can use hardware addresses"))
}
