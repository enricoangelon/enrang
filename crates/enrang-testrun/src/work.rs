//! The threads of a run: each takes the next job, and a file that compiled puts a job
//! for each of its tests before the files still to compile, so that few compiled files
//! are kept at once.

use std::any::Any;
use std::collections::{BTreeMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;

use crate::discover::Found;
use crate::file::{Picks, TestFile};
use crate::snapshots::{self, Store};
use crate::{Cell, FileOutcome, Outcome, Problem, Status, TestConfig, Trouble, exec, file};

/// Room for the compiler's recursion, of which only what is used is ever taken.
const STACK: usize = 256 << 20;

enum Job {
    Compile(usize),
    /// A file, and one of its tests.
    Run(usize, Arc<TestFile>, usize),
}

/// A file as far as it has come.
#[derive(Default)]
struct State {
    /// Whether its turn came before the run stopped.
    begun: bool,
    stderr: String,
    /// What a file that compiled needs once its tests are done.
    ready: Option<Ready>,
    /// By the test's place in the file.
    tests: BTreeMap<usize, Vec<Outcome>>,
}

struct Ready {
    store: Store,
    source: Arc<str>,
    ids: Vec<String>,
}

#[derive(Default)]
struct Shared {
    jobs: VecDeque<Job>,
    running: usize,
    files: Vec<State>,
    /// Why the run stopped early.
    stopped: Option<Stopped>,
}

enum Stopped {
    /// `--bail`.
    Failed,
    Problem(Problem),
    Panic(Box<dyn Any + Send>),
}

/// Runs `files` in `cell`; `failed` are the tests `--only-failed` runs.
pub fn run(
    cfg: &TestConfig,
    cell: &Cell,
    files: &[Found],
    failed: Option<&[(String, String)]>,
) -> Result<Vec<FileOutcome>, Problem> {
    let mut order: Vec<usize> = (0..files.len()).collect();
    shuffle(cfg.shuffle, &mut order);
    let shared = Mutex::new(Shared {
        jobs: order.into_iter().map(Job::Compile).collect(),
        files: files.iter().map(|_| State::default()).collect(),
        ..Shared::default()
    });
    let pool = Pool {
        cfg,
        cell,
        files,
        failed,
        shared,
        wake: Condvar::new(),
    };
    let jobs = if cfg.bail { 1 } else { cfg.jobs.max(1) };
    thread::scope(|scope| {
        for _ in 0..jobs {
            let worker = thread::Builder::new().stack_size(STACK);
            let started = worker.spawn_scoped(scope, || pool.work());
            started.expect("a thread to run tests on");
        }
    });
    let shared = pool
        .shared
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    match shared.stopped {
        Some(Stopped::Problem(p)) => return Err(p),
        Some(Stopped::Panic(p)) => resume_unwind(p),
        Some(Stopped::Failed) | None => {}
    }
    let done = files
        .iter()
        .zip(shared.files)
        .filter(|(_, state)| state.begun);
    Ok(done.map(|(f, state)| finish(cfg, cell, f, state)).collect())
}

struct Pool<'a> {
    cfg: &'a TestConfig,
    cell: &'a Cell,
    files: &'a [Found],
    failed: Option<&'a [(String, String)]>,
    shared: Mutex<Shared>,
    wake: Condvar,
}

impl Pool<'_> {
    fn work(&self) {
        // A job runs with the lock free, so no panic leaves it half used.
        let mut shared = self.shared.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if shared.stopped.is_some() {
                return;
            }
            let Some(job) = shared.jobs.pop_front() else {
                if shared.running == 0 {
                    return;
                }
                let woken = self.wake.wait(shared);
                shared = woken.unwrap_or_else(PoisonError::into_inner);
                continue;
            };
            shared.running += 1;
            drop(shared);
            let done = catch_unwind(AssertUnwindSafe(|| self.one(job)));
            shared = self.shared.lock().unwrap_or_else(PoisonError::into_inner);
            shared.running -= 1;
            match done {
                Ok(Ok(done)) => self.record(&mut shared, done),
                Ok(Err(problem)) => shared.stopped = Some(Stopped::Problem(problem)),
                Err(panic) => shared.stopped = Some(Stopped::Panic(panic)),
            }
            self.wake.notify_all();
        }
    }

    fn one(&self, job: Job) -> Result<Done, Problem> {
        match job {
            Job::Compile(at) => {
                let found = &self.files[at];
                let picks = Picks {
                    filter: self.cfg.filter.clone(),
                    failed: self.failed.and_then(|all| of_file(all, &found.path)),
                };
                let made = file::compile(self.cfg, self.cell, found, &picks)?;
                Ok(Done::Compiled(at, made))
            }
            Job::Run(at, file, test) => {
                let done = exec::run(self.cfg, &file, &file.tests[test])?;
                Ok(Done::Ran(at, test, done))
            }
        }
    }

    fn record(&self, shared: &mut Shared, done: Done) {
        let failed = match done {
            Done::Compiled(at, made) => {
                shared.files[at].begun = true;
                shared.files[at].stderr = made.stderr;
                let failed = made.file.is_none();
                if let Some(file) = made.file {
                    shared.files[at].ready = Some(Ready {
                        store: file.store.clone(),
                        source: Arc::clone(&file.source),
                        ids: file.ids.clone(),
                    });
                    let mut order: Vec<usize> = (0..file.tests.len()).collect();
                    shuffle(self.cfg.shuffle, &mut order);
                    let file = Arc::new(file);
                    for test in order.into_iter().rev() {
                        shared
                            .jobs
                            .push_front(Job::Run(at, Arc::clone(&file), test));
                    }
                }
                failed
            }
            Done::Ran(at, test, outcomes) => {
                let failed = outcomes.iter().any(|t| t.status == Status::Fail);
                shared.files[at].tests.insert(test, outcomes);
                failed
            }
        };
        if failed && self.cfg.bail {
            shared.stopped = Some(Stopped::Failed);
        }
    }
}

enum Done {
    Compiled(usize, file::Compiled),
    Ran(usize, usize, Vec<Outcome>),
}

/// The tests of the file at `path` that failed last time; `None` for all of a file
/// that did not compile.
fn of_file(all: &[(String, String)], path: &str) -> Option<Vec<String>> {
    let own = all.iter().filter(|f| f.0 == path);
    let ids: Vec<String> = own.map(|f| f.1.clone()).collect();
    (!ids.iter().any(String::is_empty)).then_some(ids)
}

fn finish(cfg: &TestConfig, cell: &Cell, found: &Found, state: State) -> FileOutcome {
    let mut out = FileOutcome {
        path: found.path.clone(),
        cell: cell.target.name,
        stderr: state.stderr,
        trouble: state.ready.is_none().then_some(Trouble::NotRun),
        empty: state.ready.as_ref().is_some_and(|r| r.ids.is_empty()),
        tests: state.tests.into_values().flatten().collect(),
    };
    if let Some(ready) = state.ready {
        let path = cfg.dir.join(&found.path);
        let done = (ready.store.finish(cfg, &ready.ids, &out.tests))
            .and_then(|()| snapshots::rewrite(&path, &ready.source, &out.tests));
        if let Err(e) = done {
            let text = format!("error: cannot write the snapshots of `{}`: {e}\n", out.path);
            out.stderr.push_str(&text);
            out.trouble = Some(Trouble::NoSnapshots);
        }
    }
    out
}

/// Puts `order` in another one, the same for the same seed.
fn shuffle(seed: Option<u64>, order: &mut [usize]) {
    let Some(mut state) = seed else {
        return;
    };
    for i in (1..order.len()).rev() {
        // SplitMix64.
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        order.swap(i, (z % (i as u64 + 1)) as usize);
    }
}
