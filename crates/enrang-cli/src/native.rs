//! What `build`, `run` and `test` share of native output (ARCHITECTURE 11): the flags of
//! the code generator, which targets have one, and a program compiled to an executable.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_diag::Milestone;
use enrang_driver::native::{AllocMode, NativeOptions, executable};
use enrang_driver::{CheckOptions, Checked, MonoProgram, ParseMode, Root, build, check_with};
use enrang_target::TargetSpec;

use crate::check::{Run, stopped};
use crate::flags::{Flag, Given};
use crate::outcome::Outcome;
use crate::report::later_feature;

pub(crate) const FLAGS: &[Flag] = &[
    Flag(
        "--trace=<how much>",
        "What a panic tells of the stack: full, fn for names alone, or none",
    ),
    Flag("--opt=<level>", "0 or 1, which is the usual one"),
    Flag(
        "--regalloc=<how>",
        "linear, or none and chaos:<seed>, which test the compiler",
    ),
];

/// A flag of the tests' own, which no help lists: the program tells on its third
/// stream what it allocated (TESTING 14).
pub(crate) const STATS: Flag = Flag("--alloc-stats", "");

pub(crate) fn options(given: &Given) -> Result<NativeOptions, Outcome> {
    let mut options = NativeOptions::default();
    let code = &mut options.code;
    code.simplify = given.one_of("--opt", &["0", "1"])? != Some("0");
    let modes = "`linear`, `none`, or `chaos:<seed>` with a whole number";
    if let Some(mode) = given.read("--regalloc", modes, AllocMode::parse)? {
        code.regalloc = mode;
    }
    code.alloc_stats = given.has("--alloc-stats");
    options.symbols = given.has("--symbols");
    Ok(options)
}

/// When the first program for `target` can be built, and what that milestone does; `None`
/// if it is now.
pub(crate) fn arrives(target: &str) -> Option<(Milestone, &'static str)> {
    Some(match target {
        "x86_64-linux" | "vm64" | "vm32" => return None,
        "x86_64-windows" => (Milestone::M7, "M7 builds for Windows"),
        "i386-linux" => (Milestone::M8, "M8 builds 32-bit code, from the 80386 on"),
        "i386-none" => (Milestone::M9, "M9 builds kernels, and what they start from"),
        _ => (Milestone::M10, "M10 builds 64-bit kernels"),
    })
}

/// Refuses a target that no milestone so far builds or runs programs for.
pub(crate) fn supported(command: &str, target: &TargetSpec) -> Result<(), Outcome> {
    let Some((since, what)) = arrives(target.name) else {
        return Ok(());
    };
    let what_for = format!("{command} --target={}", target.name);
    Err(later_feature(&what_for, since, what))
}

/// `file` checked, and then made concrete from its entry if `command` can go on with
/// `target`: what is wrong with a program is told for the targets to come too.
pub(crate) fn program(
    mut run: Run,
    command: &str,
    dir: &Path,
    file: &PathBuf,
    target: Arc<TargetSpec>,
    options: &CheckOptions,
) -> Result<(Run, Checked, MonoProgram), Outcome> {
    let options = CheckOptions {
        mode: ParseMode::Build,
        ..options.clone()
    };
    let made = check_with(&mut run.session, dir, file, Arc::clone(&target), &options);
    let checked = match made {
        Ok(checked) => checked,
        Err(error) => return Err(stopped(run, error)),
    };
    supported(command, &target)?;
    let root = Root::Start(checked.program.entry);
    match build(&mut run.session, &checked, root) {
        Ok(program) => Ok((run, checked, program)),
        Err(error) => Err(stopped(run, error)),
    }
}

pub(crate) fn machine_code(
    mut run: Run,
    program: &MonoProgram,
    options: &NativeOptions,
) -> Result<(Run, Vec<u8>), Outcome> {
    match executable(program, options, &mut run.session.dcx) {
        Ok(bytes) => Ok((run, bytes)),
        Err(error) => Err(stopped(run, error)),
    }
}
