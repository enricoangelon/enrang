//! `enrang build [file]` (ARCHITECTURE 11): a program as an executable file, under
//! `out/` unless `-o` says where.

use std::fs;
use std::io;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use enrang_diag::{Code, Diagnostic, Milestone, did_you_mean, shown};
use enrang_driver::emit::mono;
use enrang_driver::native::{Listing, listed};
use enrang_driver::{CheckOptions, Emit, Internal, Session, emit::emit};

use crate::Env;
use crate::check::{Run, entry, resolve_target};
use crate::commands::Working;
use crate::flags::{self, Flag, LaterFlag};
use crate::manifest::{self, FILE};
use crate::native;
use crate::outcome::{EXIT_SUCCESS, EXIT_USAGE, Outcome};
use crate::report::{complaint, noted_complaint};

pub(crate) const BUILD: Working = Working {
    name: "build",
    usage: "build [file]",
    summary: "Compile a program to an executable file",
    since: Milestone::M5,
};

const USAGE: &str = "enrang build [file] [flags]";

const OWN: &[Flag] = &[
    Flag(
        "-o <path>",
        "Where to write it, `out/` and the program's name unless given",
    ),
    Flag(
        "--format=<format>",
        "elf, pe, flat or efi; each target has one of its own",
    ),
    Flag(
        "--symbols",
        "Add the functions' names, for other tools to read",
    ),
];

const KERNELS: &str = "M9 builds what runs with no system below it";

const LATER_FLAGS: &[LaterFlag] = &[
    LaterFlag("--image", Milestone::M9, KERNELS),
    LaterFlag("--base", Milestone::M9, KERNELS),
    LaterFlag("--stack-size", Milestone::M9, KERNELS),
    LaterFlag("--no-stack-limit", Milestone::M9, KERNELS),
];

const COMMON: &[(&str, &str)] = &[
    (
        "--target=<target>",
        "x86_64-linux; `enrang targets` lists what is to come",
    ),
    ("--cpu=<level>", "A CPU level or an alias"),
    ("--float=<strategy>", "soft, sse2 or x87"),
    ("--color=<when>", "auto, always or never"),
    ("--error-format=<format>", "human or json"),
    (
        "--emit=<what>",
        "Print mir, summary, mono, lir or asm instead, and write no file",
    ),
];

fn help() -> String {
    let own: Vec<Flag> = OWN.iter().chain(native::FLAGS).copied().collect();
    format!(
        "{}.\n\nUsage: {USAGE}\n\nWith no file, `build` takes the entry of `{FILE}` in this directory, and its `name`\nfor the file it writes.\n\nFlags:\n{}",
        BUILD.summary,
        flags::rows(&own, COMMON),
    )
}

pub(crate) fn command(args: &[String], color: bool, env: &mut Env<'_>) -> Outcome {
    if let Some(help) = flags::help(args, USAGE, help) {
        return help;
    }
    run(args, color, env).unwrap_or_else(|failed| failed)
}

/// What `--emit=` prints.
enum Print {
    Checked(Emit),
    Mono,
    Listed(Listing),
}

fn run(args: &[String], color: bool, env: &mut Env<'_>) -> Result<Outcome, Outcome> {
    let all: Vec<Flag> = (OWN.iter().chain(native::FLAGS).chain([&native::STATS]))
        .copied()
        .collect();
    let (given, rest) = flags::split(args, "build", USAGE, &all, LATER_FLAGS)?;
    let names: Vec<&str> = (OWN.iter().chain(native::FLAGS)).map(Flag::name).collect();
    let (mut common, files) = flags::parse(&rest, "build", USAGE, &names)?;
    common.format = given.value("--format").map(str::to_owned);
    common.trace = given.value("--trace").map(str::to_owned);
    let file = match files.as_slice() {
        [] => None,
        [file] => Some(*file),
        _ => {
            return Err(complaint(
                "`enrang build` takes one file",
                None,
                Some(USAGE),
            ));
        }
    };
    let print = common.emit.as_deref().map(printed).transpose()?;
    let options = native::options(&given)?;
    let manifest = manifest::read(env.dir)?;
    let mut run = Run {
        session: Session::new(),
        json: common.json,
        color: common.color.paints(color),
    };
    for diag in flags::deferred_diagnostics(&common.deferred) {
        run.session.dcx.emit(diag);
    }
    let target = resolve_target(&common, manifest.as_ref(), &mut run.session);
    let (Ok(()), Some(target)) = (run.session.dcx.finish_phase(), target) else {
        return Err(run.finish(EXIT_USAGE));
    };
    let found = entry(file, "build", manifest.as_ref(), env.dir, &mut run.session);
    let Some(source) = found else {
        return Err(run.finish(EXIT_USAGE));
    };
    let to = match given.value("-o") {
        Some(path) => PathBuf::from(path),
        None => {
            let name = manifest.as_ref().filter(|_| file.is_none());
            let name = name.and_then(|m| m.name.clone());
            let stem = || source.file_stem().unwrap_or_default().to_string_lossy();
            Path::new("out").join(name.unwrap_or_else(|| stem().into_owned()))
        }
    };
    let check = CheckOptions {
        project: manifest.is_some().then(|| env.dir.to_path_buf()),
        ..CheckOptions::default()
    };
    let (run, checked, program) = native::program(run, "build", env.dir, &source, target, &check)?;
    if let Some(print) = print {
        let text = match print {
            Print::Checked(what) => emit(&checked, what),
            Print::Mono => Ok(mono(&checked, &program)),
            Print::Listed(of) => listed(&program, &options, of),
        };
        let text = text.map_err(|Internal(message)| Outcome::internal(&message))?;
        let mut outcome = run.finish(EXIT_SUCCESS);
        outcome.stdout = text;
        return Ok(outcome);
    }
    let (mut run, bytes) = native::machine_code(run, &program, &options)?;
    if let Err(error) = write(&env.dir.join(&to), &bytes, given.has("-o")) {
        let path = shown(&to.to_string_lossy());
        let text = format!("cannot write to `{path}`: {}", error.kind());
        run.session
            .dcx
            .emit(Diagnostic::spanless(Code::EN1306, text));
        return Err(run.finish(EXIT_USAGE));
    }
    Ok(run.finish(EXIT_SUCCESS))
}

fn printed(value: &str) -> Result<Print, Outcome> {
    let known = ["mir", "summary", "mono", "lir", "asm"];
    match value {
        "mono" => Ok(Print::Mono),
        "lir" => Ok(Print::Listed(Listing::Lir)),
        "asm" => Ok(Print::Listed(Listing::Asm)),
        _ => Emit::from_name(value).map(Print::Checked).ok_or_else(|| {
            let help = did_you_mean(value, &known);
            let help = help.map(|close| format!("did you mean `--emit={close}`?"));
            noted_complaint(
                &format!(
                    "`--emit={}` is not a value `enrang build` takes",
                    shown(value)
                ),
                help.as_deref(),
                Some(&format!("`enrang build` emits {}", flags::listed(&known))),
                Some(USAGE),
            )
        }),
    }
}

/// Puts the finished file in the place of an old one all at once, since a program that
/// runs cannot be written over.
fn write(to: &Path, bytes: &[u8], given: bool) -> io::Result<()> {
    if to.is_dir() {
        return Err(io::ErrorKind::IsADirectory.into());
    }
    let dir = to.parent().unwrap_or(Path::new(""));
    if !given {
        fs::create_dir_all(dir).map_err(|error| match error.kind() {
            io::ErrorKind::AlreadyExists => io::ErrorKind::NotADirectory.into(),
            _ => error,
        })?;
    }
    let name = to.file_name().ok_or(io::ErrorKind::InvalidInput)?;
    let new = format!(".{}.{}", name.to_string_lossy(), std::process::id());
    let new = dir.join(new);
    let made = fs::write(&new, bytes)
        .and_then(|()| fs::set_permissions(&new, fs::Permissions::from_mode(0o755)))
        .and_then(|()| fs::rename(&new, to));
    if made.is_err() {
        let _ = fs::remove_file(&new);
    }
    made
}
