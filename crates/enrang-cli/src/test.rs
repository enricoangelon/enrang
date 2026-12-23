//! `enrang test [paths]` (ARCHITECTURE 11; TESTING 4): runs tests in the VM, or as
//! native programs for `--target`, or in every way this machine has for `--matrix`.

use std::path::PathBuf;
use std::sync::Arc;
use std::thread::available_parallelism;
use std::time::Duration;

use enrang_diag::Milestone;
use enrang_driver::Session;
use enrang_driver::native::{CodegenOptions, NativeOptions};
use enrang_target::{TargetOpts, TargetSpec, host_target, resolve};
use enrang_testrun::{Cell, Problem, Reporter, TestConfig, shell_word};

use crate::Env;
use crate::check::{Run, resolve_target};
use crate::commands::Working;
use crate::flags::{self, Common, Flag, Given, LaterFlag};
use crate::manifest;
use crate::native;
use crate::outcome::{EXIT_FAILURE, EXIT_SUCCESS, EXIT_USAGE, Outcome};
use crate::report::{complaint, unreadable};

pub(crate) const TEST: Working = Working {
    name: "test",
    usage: "test [paths]",
    summary: "Run tests in the VM, or natively for a `--target`",
    since: Milestone::M4,
};

const USAGE: &str = "enrang test [paths] [flags]";

const FLAGS: &[Flag] = &[
    Flag(
        "-t <pattern>",
        "Run the tests whose ID holds this text, `*` standing for any other",
    ),
    Flag("--only-failed", "Run the tests that failed in the last run"),
    Flag("--bail", "Stop at the first failure"),
    Flag("-u", "Update the snapshots"),
    Flag(
        "--ci",
        "Refuse `test.only`, write no new snapshot, print grants and no time",
    ),
    Flag("--strict", "Fail the tests that only a native run can run"),
    Flag("--reporter=<format>", "pretty, dots, json or junit"),
    Flag(
        "--fuel=<n>",
        "The MIR statements a test may run, 200000000 unless it says",
    ),
    Flag(
        "--allow-read[=<paths>]",
        "Let tests read these paths, or all",
    ),
    Flag(
        "--allow-write[=<paths>]",
        "Let tests write these paths, or all",
    ),
    Flag(
        "--matrix",
        "Run the tests in every way this machine has, in the VM and natively",
    ),
    Flag("--layout=<layout>", "vm64 or vm32, of the VM"),
    Flag(
        "--oracle",
        "Check every use of a reference against its borrow",
    ),
    Flag(
        "--jobs=<n>",
        "Threads to use, one for each core unless given",
    ),
    Flag("--shuffle=<seed>", "Run the tests in another order"),
];

const LATER_FLAGS: &[LaterFlag] = &[LaterFlag(
    "--watch",
    Milestone::M6,
    "M6 runs tests again when a file changes, with the dev session",
)];

const COMMON: &[(&str, &str)] = &[
    (
        "--target=<target>",
        "Run them as programs for this target; `enrang targets` lists them",
    ),
    ("--cpu=<level>", "The same, for a CPU level or an alias"),
    ("--float=<strategy>", "The same, for soft, sse2 or x87"),
    ("--color=<when>", "auto, always or never"),
    (
        "--error-format=<format>",
        "human or json, for what compiling reports",
    ),
];

fn help() -> String {
    format!(
        "{}.\n\nUsage: {USAGE}\n\nA path is a `.test.en` file, a module that has one, or a directory; with none, the\nwhole project is searched. Each test runs alone. In the VM it reaches nothing outside\nit but what its `allow` or the flags below grant.\n\nFlags:\n{}",
        TEST.summary,
        flags::rows(FLAGS, COMMON),
    )
}

pub(crate) fn command(args: &[String], color: bool, env: &Env<'_>) -> Outcome {
    if let Some(help) = flags::help(args, USAGE, help) {
        return help;
    }
    test(args, color, env).unwrap_or_else(|failed| failed)
}

/// The flags that decide how a test ends, beside those that choose where it runs.
const DECIDE: &[&str] = &[
    "--strict",
    "--fuel",
    "--allow-read",
    "--allow-write",
    "--oracle",
];

const LAYOUTS: &[&str] = &["vm64", "vm32"];

/// How long a native test may run (TESTING 4).
const TIME: Duration = Duration::from_secs(10);

fn test(args: &[String], color: bool, env: &Env<'_>) -> Result<Outcome, Outcome> {
    let (given, rest) = flags::split(args, "test", USAGE, FLAGS, LATER_FLAGS)?;
    let names: Vec<&str> = FLAGS.iter().map(Flag::name).collect();
    let (common, paths) = flags::parse(&rest, "test", USAGE, &names)?;
    if common.emit.is_some() {
        return Err(complaint(
            "`--emit` is a flag of `enrang check` and `enrang build`",
            None,
            Some(USAGE),
        ));
    }
    let manifest = manifest::read(env.dir)?;
    let mut run = Run {
        session: Session::new(),
        json: common.json,
        color: common.color.paints(color),
    };
    for diag in flags::deferred_diagnostics(&common.deferred) {
        run.session.dcx.emit(diag);
    }
    let snippets = resolve_target(&common, manifest.as_ref(), &mut run.session);
    for path in &paths {
        if let Err(error) = std::fs::metadata(env.dir.join(path)) {
            run.session.dcx.emit(unreadable(path.as_ref(), &error));
        }
    }
    let (Ok(()), Some(snippets)) = (run.session.dcx.finish_phase(), snippets) else {
        return Err(run.finish(EXIT_USAGE));
    };
    let cells = cells(&given, &common, &snippets)?;
    let formats = Reporter::ALL.map(|r| r.0);
    let format = given.one_of("--reporter", &formats)?;
    let reporter = Reporter::ALL.iter().find(|r| Some(r.0) == format);
    let cores = available_parallelism().map_or(1, usize::from);
    let jobs = given.number("--jobs")?;
    let config = TestConfig {
        dir: env.dir.to_path_buf(),
        paths: paths.iter().map(PathBuf::from).collect(),
        filter: given.value("-t").map(str::to_owned),
        only_failed: given.has("--only-failed"),
        bail: given.has("--bail"),
        cells,
        snippets,
        oracle: given.has("--oracle"),
        fuel: given.number("--fuel")?,
        time: TIME,
        strict: given.has("--strict"),
        reporter: reporter.map_or(Reporter::Pretty, |r| r.1),
        update: given.has("-u"),
        ci: given.has("--ci"),
        allow_read: given.scope("--allow-read"),
        allow_write: given.scope("--allow-write"),
        jobs: jobs.map_or(cores, |n| n.clamp(1, 1024) as usize),
        shuffle: given.number("--shuffle")?,
        color_blocks: common.color.paints(env.stdout_is_terminal),
        color: run.color,
        json: run.json,
        again: given.again(DECIDE),
    };
    match enrang_testrun::run(&config) {
        Ok(report) => Ok(Outcome {
            stdout: report.stdout,
            stderr: report.stderr,
            code: if report.failed {
                EXIT_FAILURE
            } else {
                EXIT_SUCCESS
            },
        }),
        Err(Problem::Refused(text)) => Err(complaint(&text, None, Some(USAGE))),
        Err(Problem::Internal(text)) => Err(Outcome::internal(&text)),
    }
}

/// Where the tests run: in the VM unless the command line names a target, or asks for
/// every way this machine has.
fn cells(given: &Given, common: &Common, target: &Arc<TargetSpec>) -> Result<Vec<Cell>, Outcome> {
    let chosen = [
        ("--target", &common.target),
        ("--cpu", &common.cpu),
        ("--float", &common.float),
    ];
    let chosen = chosen.map(|(name, value)| Some((name, value.as_deref()?)));
    let chosen: Vec<(&str, &str)> = chosen.into_iter().flatten().collect();
    let layout = given.one_of("--layout", LAYOUTS)?;
    let refused = |text: &str, help: &str| Err(complaint(text, Some(help), Some(USAGE)));
    if given.has("--matrix") {
        let one = chosen.first().map(|c| c.0);
        if let Some(one) = one.or(layout.map(|_| "--layout")) {
            let text = format!("`--matrix` and `{one}` cannot be given together");
            return refused(
                &text,
                "`--matrix` runs the tests in every way this machine has",
            );
        }
        let mut all: Vec<Cell> = LAYOUTS.iter().map(|row| vm_cell(row)).collect();
        let (host, _) = resolve(host_target(), &TargetOpts::default()).expect("the host's row");
        all.push(native_cell(Arc::new(host), &[("--target", host_target())]));
        return Ok(all);
    }
    if chosen.is_empty() {
        return Ok(vec![vm_cell(layout.unwrap_or(LAYOUTS[0]))]);
    }
    let of_vm = [
        "--layout",
        "--oracle",
        "--fuel",
        "--allow-read",
        "--allow-write",
    ];
    if let Some(flag) = of_vm.into_iter().find(|f| given.has(f)) {
        let text = format!(
            "`{flag}` works only in the VM, and `{}` leaves it",
            chosen[0].0
        );
        return refused(&text, "give one of them alone");
    }
    native::supported("test", target)?;
    Ok(vec![native_cell(Arc::clone(target), &chosen)])
}

fn vm_cell(row: &str) -> Cell {
    let (target, _) = resolve(row, &TargetOpts::default()).expect("a row of the VM");
    let usual = row == LAYOUTS[0];
    Cell {
        target: Arc::new(target),
        native: None,
        flags: if usual {
            String::new()
        } else {
            format!(" --layout={row}")
        },
    }
}

fn native_cell(target: Arc<TargetSpec>, flags: &[(&str, &str)]) -> Cell {
    let code = CodegenOptions {
        // For leaks.
        alloc_stats: true,
        ..CodegenOptions::default()
    };
    let flag = |(name, value): &(&str, &str)| format!(" {name}={}", shell_word(value));
    Cell {
        target,
        native: Some(NativeOptions {
            code,
            symbols: false,
        }),
        flags: flags.iter().map(flag).collect(),
    }
}
