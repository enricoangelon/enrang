//! `enrang test [paths]` (ARCHITECTURE 11; TESTING 4): M4 runs tests in the VM, and
//! M5 runs them natively.

use std::path::PathBuf;
use std::sync::Arc;
use std::thread::available_parallelism;

use enrang_diag::Milestone;
use enrang_driver::Session;
use enrang_target::{TargetOpts, resolve};
use enrang_testrun::{Problem, Reporter, TestConfig, shell_word};

use crate::Env;
use crate::check::{Run, resolve_target};
use crate::commands::Working;
use crate::flags::{self, Flag, LaterFlag};
use crate::manifest;
use crate::outcome::{EXIT_FAILURE, EXIT_SUCCESS, EXIT_USAGE, Outcome};
use crate::report::{complaint, unreadable};

pub(crate) const TEST: Working = Working {
    name: "test",
    usage: "test [paths]",
    summary: "Run tests in the VM; M5 runs them natively too",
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
    Flag("--layout=<layout>", "vm64 or vm32"),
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

const NATIVE: &str = "M5 runs tests natively too; today they run in the VM";

const LATER_FLAGS: &[LaterFlag] = &[
    LaterFlag("--target", Milestone::M5, NATIVE),
    LaterFlag("--cpu", Milestone::M5, NATIVE),
    LaterFlag("--float", Milestone::M5, NATIVE),
    LaterFlag("--matrix", Milestone::M5, NATIVE),
    LaterFlag("--isolate", Milestone::M5, NATIVE),
    LaterFlag(
        "--watch",
        Milestone::M6,
        "M6 runs tests again when a file changes, with the dev session",
    ),
];

const COMMON: &[(&str, &str)] = &[
    ("--color=<when>", "auto, always or never"),
    (
        "--error-format=<format>",
        "human or json, for what compiling reports",
    ),
];

fn help() -> String {
    format!(
        "{}.\n\nUsage: {USAGE}\n\nA path is a `.test.en` file, a module that has one, or a directory; with none, the\nwhole project is searched. Each test runs alone, and reaches nothing outside it but\nwhat its `allow` or the flags below grant.\n\nFlags:\n{}",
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

/// The flags that decide how a test ends, beside those of the compile tests' target.
const DECIDE: &[&str] = &[
    "--strict",
    "--fuel",
    "--allow-read",
    "--allow-write",
    "--layout",
    "--oracle",
];

fn test(args: &[String], color: bool, env: &Env<'_>) -> Result<Outcome, Outcome> {
    let (given, rest) = flags::split(args, "test", USAGE, FLAGS, LATER_FLAGS)?;
    let names: Vec<&str> = FLAGS.iter().map(Flag::name).collect();
    let (common, paths) = flags::parse(&rest, "test", USAGE, &names)?;
    if common.emit.is_some() {
        return Err(complaint(
            "`--emit` is a flag of `enrang check`",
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
    let row = given
        .one_of("--layout", &["vm64", "vm32"])?
        .unwrap_or("vm64");
    let (target, _) = resolve(row, &TargetOpts::default()).expect("a row of the VM");
    let formats = Reporter::ALL.map(|r| r.0);
    let format = given.one_of("--reporter", &formats)?;
    let reporter = Reporter::ALL.iter().find(|r| Some(r.0) == format);
    let cores = available_parallelism().map_or(1, usize::from);
    let jobs = given.number("--jobs")?;
    let mut again = given.again(DECIDE);
    let common_flags = [
        ("--target", &common.target),
        ("--cpu", &common.cpu),
        ("--float", &common.float),
    ];
    for (name, value) in common_flags {
        if let Some(value) = value {
            again.push_str(&format!(" {name}={}", shell_word(value)));
        }
    }
    let config = TestConfig {
        dir: env.dir.to_path_buf(),
        paths: paths.iter().map(PathBuf::from).collect(),
        filter: given.value("-t").map(str::to_owned),
        only_failed: given.has("--only-failed"),
        bail: given.has("--bail"),
        target: Arc::new(target),
        snippets,
        oracle: given.has("--oracle"),
        fuel: given.number("--fuel")?,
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
        again,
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
