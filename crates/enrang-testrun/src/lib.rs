//! `enrang test` (SPEC 12; TESTING part I; M4 plan e): finds the test files, compiles
//! each once, runs each test in a VM or a process of its own, and reports how it went.
//!
//! [`work`] spreads the files and their tests over threads. [`exec`] runs one test, as
//! a [`process`] on a native target, and hands what it did, read by [`channel`], to
//! [`verdict`], which says why it failed;
//! [`snippet`] does as much for a compile test. [`report`] writes the results in the
//! order the files and tests stand in, whatever order they ran in.

#![forbid(unsafe_code)]

mod channel;
mod discover;
mod exec;
mod file;
pub mod process;
mod report;
mod snapshots;
mod snippet;
mod value;
mod verdict;
mod work;

pub use verdict::shell_word;

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use enrang_diag::Code;
use enrang_driver::native::NativeOptions;
use enrang_target::TargetSpec;
use enrang_vm::Scope;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Reporter {
    Pretty,
    Dots,
    Json,
    Junit,
}

impl Reporter {
    pub const ALL: [(&'static str, Reporter); 4] = [
        ("pretty", Reporter::Pretty),
        ("dots", Reporter::Dots),
        ("json", Reporter::Json),
        ("junit", Reporter::Junit),
    ];
}

/// What a run of `enrang test` was asked for (TESTING 4).
#[derive(Clone, Debug)]
pub struct TestConfig {
    /// The project's directory, which paths and the tests' own are relative to.
    pub dir: PathBuf,
    /// Files and directories; the whole project when there is none.
    pub paths: Vec<PathBuf>,
    /// `-t`.
    pub filter: Option<String>,
    pub only_failed: bool,
    pub bail: bool,
    /// Where they run: in each of these, one after the other.
    pub cells: Vec<Cell>,
    /// The target of a compile test that names none.
    pub snippets: Arc<TargetSpec>,
    pub oracle: bool,
    pub fuel: Option<u64>,
    /// How long a test may run outside the VM, which counts its `fuel` instead.
    pub time: Duration,
    pub strict: bool,
    pub reporter: Reporter,
    /// `-u`.
    pub update: bool,
    pub ci: bool,
    pub allow_read: Scope,
    pub allow_write: Scope,
    pub jobs: usize,
    pub shuffle: Option<u64>,
    /// Whether to paint the `fail[...]` blocks, and what compiling reports.
    pub color_blocks: bool,
    pub color: bool,
    /// Whether what compiling reports is JSON.
    pub json: bool,
    /// The flags given that decide how a test ends, for the command that reruns it.
    pub again: String,
}

/// A target to run tests for.
#[derive(Clone, Debug)]
pub struct Cell {
    pub target: Arc<TargetSpec>,
    /// How to build them, for a target that is not one of the VM's.
    pub native: Option<NativeOptions>,
    /// The flags that choose it, for the command that reruns a test.
    pub flags: String,
}

/// What a run prints, and whether anything failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub stdout: String,
    pub stderr: String,
    pub failed: bool,
}

/// Why a run has no results.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Problem {
    /// There is nothing to run, or nowhere to run it.
    Refused(String),
    /// A bug in the compiler.
    Internal(String),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Status {
    Pass,
    Fail,
    Skip,
    Todo,
    NativeOnly,
}

/// How one test, or one case of a `test.each`, went.
#[derive(Clone, Debug)]
struct Outcome {
    id: String,
    status: Status,
    code: Option<Code>,
    fuel: Option<u64>,
    /// After the test's name: what a `native-only` test reaches, and its grants
    /// under `--ci`.
    remark: String,
    /// The `fail[...]` block.
    block: String,
    /// The snapshots it took, once it passed.
    snapshots: Vec<snapshots::Taken>,
}

impl Outcome {
    fn new(id: String, status: Status) -> Outcome {
        Outcome {
            id,
            status,
            code: None,
            fuel: None,
            remark: String::new(),
            block: String::new(),
            snapshots: Vec::new(),
        }
    }
}

/// How a test file went.
struct FileOutcome {
    path: String,
    /// The name of the target it was built for.
    cell: &'static str,
    /// What compiling it reported.
    stderr: String,
    trouble: Option<Trouble>,
    /// Whether it compiled and has no tests.
    empty: bool,
    tests: Vec<Outcome>,
}

/// Why a file failed that its tests don't show.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Trouble {
    NotRun,
    NoSnapshots,
}

impl Trouble {
    /// After the file's name.
    fn shown(self) -> &'static str {
        match self {
            Trouble::NotRun => "  NOT RUN",
            Trouble::NoSnapshots => "  SNAPSHOTS NOT WRITTEN",
        }
    }
}

impl FileOutcome {
    fn ran(&self) -> bool {
        self.trouble != Some(Trouble::NotRun)
    }

    fn failed(&self) -> bool {
        self.trouble.is_some() || self.tests.iter().any(|t| t.status == Status::Fail)
    }
}

/// Runs the tests `cfg` names.
pub fn run(cfg: &TestConfig) -> Result<Report, Problem> {
    let started = Instant::now();
    let (mut files, given) = discover::files(cfg).map_err(Problem::Refused)?;
    let failed = cfg.only_failed.then(|| discover::last_failed(&cfg.dir));
    let failed = failed.flatten();
    if let Some(failed) = &failed {
        files.retain(|f| failed.iter().any(|(path, _)| *path == f.path));
    }
    let mut done = Vec::new();
    for cell in &cfg.cells {
        done.extend(work::run(cfg, cell, &files, failed.as_deref())?);
        if cfg.bail && done.iter().any(FileOutcome::failed) {
            break;
        }
    }
    if !done.iter().any(FileOutcome::failed) {
        for path in given {
            let own = done
                .iter()
                .filter(|f| Path::new(&f.path).starts_with(&path));
            let mut own = own.peekable();
            if own.peek().is_some() && own.all(|f| f.empty) {
                return Err(Problem::Refused(discover::none(&path)));
            }
        }
    }
    discover::record_failed(cfg, &done);
    done.retain(|f| f.trouble.is_some() || !f.tests.is_empty());
    let failed_before = failed.as_ref().is_some_and(|f| !f.is_empty());
    if let Some(filter) = &cfg.filter
        && done.is_empty()
        && (failed.is_none() || failed_before)
    {
        let which = if failed_before { " that failed" } else { "" };
        let text = format!("no test{which} has `{filter}` in its ID");
        return Err(Problem::Refused(text));
    }
    let time = (!cfg.ci).then(|| started.elapsed());
    let mut report = report::render(cfg, &done, time);
    if cfg.cells.iter().any(|c| c.native.is_some()) && !cfg.ci {
        let text = "note: a native test reaches what any program of yours does\n";
        report.stderr.push_str(text);
    }
    if failed.is_some() && done.is_empty() {
        report.stderr = match failed_before {
            true => "note: the tests that failed in the last run are gone\n",
            false => "note: no test failed in the last run\n",
        }
        .to_owned();
    }
    Ok(report)
}
