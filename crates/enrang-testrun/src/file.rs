//! One test file, compiled once for all its tests.

use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use enrang_base::{SourceMap, Span};
use enrang_diag::{Code, Diagnostic, RenderOpts};
use enrang_driver::native::executable;
use enrang_driver::{
    CheckError, CheckOptions, Checked, Internal, ParseMode, Root, Session, TestItem, TestItemKind,
    TestMode, TestOptions,
};
use enrang_mono::{Shown, Site, TestEntry};
use enrang_vm::PreparedProgram;

use crate::discover::{Found, Kind, finds};
use crate::process::Executable;
use crate::snapshots::Store;
use crate::snippet::Snippet;
use crate::{Cell, Problem, TestConfig};

pub struct TestFile {
    pub path: String,
    pub cell: Cell,
    pub map: Arc<SourceMap>,
    /// The file's own text.
    pub source: Arc<str>,
    /// Every test it has.
    pub ids: Vec<String>,
    /// Those to run.
    pub tests: Vec<Test>,
    /// `None` when every test is a compile test.
    pub program: Option<Program>,
    pub store: Store,
}

pub struct Program {
    pub built: Built,
    pub sites: Vec<Site>,
    pub shown: Vec<Shown>,
}

/// A program ready to run.
pub enum Built {
    Vm(Arc<PreparedProgram>),
    Native(Executable),
}

pub struct Test {
    pub id: String,
    /// Where it is written.
    pub name: Span,
    pub kind: TestKind,
    /// Which cases of a `test.each` to run, when not all.
    pub cases: Option<Picks>,
}

pub enum TestKind {
    Run(Run),
    Compile(Snippet),
    Skip,
    Todo,
}

/// A test to run.
pub struct Run {
    /// Its number in the program.
    pub index: usize,
    pub entry: TestEntry,
    /// The text a `test.panics` expects in the panic's message.
    pub panics: Option<String>,
    pub options: TestOptions,
}

/// A file ready to run, or why it is not; and what compiling it reported.
pub struct Compiled {
    pub stderr: String,
    pub file: Option<TestFile>,
}

/// Which tests of a file to run: those `-t` finds, and those that failed last time.
#[derive(Clone, Debug, Default)]
pub struct Picks {
    pub filter: Option<String>,
    pub failed: Option<Vec<String>>,
}

impl Picks {
    fn both(&self, filter: impl Fn(&str) -> bool, failed: impl Fn(&[String]) -> bool) -> bool {
        self.filter.as_deref().is_none_or(filter) && self.failed.as_deref().is_none_or(failed)
    }

    pub fn picks(&self, id: &str) -> bool {
        self.both(|t| finds(t, id), |f| f.iter().any(|x| x == id))
    }

    /// Whether some case of the `test.each` named `id` may be picked.
    fn picks_a_case(&self, id: &str) -> bool {
        let row = |n: &str| format!("{id}[{n}]");
        // The number such a case has is made of the last digits of the pattern.
        let filter = |t: &str| {
            t.char_indices().any(|(at, _)| {
                let digits: String = t[at..].chars().filter(char::is_ascii_digit).collect();
                finds(t, &row(if digits.is_empty() { "0" } else { &digits }))
            })
        };
        self.both(filter, |f| f.iter().any(|x| of_test(x, id)))
    }

    /// The same, but of the tests that failed last time all of the file's when one is
    /// gone: it may have another name now.
    fn among(&self, ids: &[String]) -> Picks {
        let there = |x: &String| ids.iter().any(|id| of_test(x, id));
        Picks {
            filter: self.filter.clone(),
            failed: self.failed.clone().filter(|f| f.iter().all(there)),
        }
    }
}

/// Whether `id` is that of `test`, or of one of its cases.
pub fn of_test(id: &str, test: &str) -> bool {
    let case = id.strip_prefix(test);
    case.is_some_and(|c| c.is_empty() || c.starts_with('[') && c.ends_with(']'))
}

/// Compiles the file at `found`. What it reports goes with the result; a bug of the
/// compiler's ends the run.
pub fn compile(
    cfg: &TestConfig,
    cell: &Cell,
    found: &Found,
    picks: &Picks,
) -> Result<Compiled, Problem> {
    let mut session = Session::new();
    let made = match found.kind {
        Kind::Tests => tests(cfg, cell, &mut session, &found.path, picks),
        Kind::Snippet => alone(cfg, cell, &mut session, &found.path, picks),
    };
    let mut stderr = match cfg.json {
        true => session.render_json(),
        false => session.render(&RenderOpts { color: cfg.color }),
    };
    let file = match made {
        Ok(file) => Some(file),
        Err(CheckError::Aborted(_)) => None,
        Err(CheckError::Internal(Internal(text))) => return Err(Problem::Internal(text)),
        Err(CheckError::Unreadable { path, error }) => {
            let path = path.display();
            stderr.push_str(&format!("error: cannot read `{path}`: {error}\n"));
            None
        }
        Err(CheckError::Later(span, text)) => {
            let at = enrang_vm::faults::at(&session.map, span);
            stderr.push_str(&format!("error: not supported yet: {text}\n  --> {at}\n"));
            None
        }
    };
    Ok(Compiled { stderr, file })
}

fn tests(
    cfg: &TestConfig,
    cell: &Cell,
    session: &mut Session,
    path: &str,
    picks: &Picks,
) -> Result<TestFile, CheckError> {
    let target = Arc::clone(&cell.target);
    let options = CheckOptions {
        mode: ParseMode::Test,
        ..CheckOptions::default()
    };
    let checked = enrang_driver::check_with(session, &cfg.dir, Path::new(path), target, &options)?;
    refuse(cfg, session, &checked);
    session.dcx.finish_phase().map_err(CheckError::Aborted)?;
    let map = Arc::clone(&session.map);
    let program = enrang_driver::build(session, &checked, Root::Tests)?;
    let only = checked.program.tests.iter().any(is_only);
    let ids: Vec<String> = checked.program.tests.iter().map(|t| t.id.clone()).collect();
    let picks = picks.among(&ids);
    let own = checked.program.tests.first().map(|t| t.span.lo);
    let mut file = TestFile {
        path: path.to_owned(),
        cell: cell.clone(),
        source: own.map_or(Arc::from(""), |at| Arc::clone(&map.file_of(at).text)),
        ids,
        map,
        tests: Vec::new(),
        store: Store::read(&cfg.dir, path)?,
        program: None,
    };
    for (item, test) in checked.program.tests.iter().enumerate() {
        let each = matches!(&test.kind, TestItemKind::Test { cases: Some(_), .. });
        let whole = picks.picks(&test.id);
        if !whole && !(each && picks.picks_a_case(&test.id)) {
            continue;
        }
        let entry = program.tests.iter().position(|t| t.item == item);
        let kind = match (&test.kind, entry) {
            (TestItemKind::Test { mode, .. }, _) if *mode == Some(TestMode::Todo) => TestKind::Todo,
            (TestItemKind::Test { mode, .. }, _) if *mode == Some(TestMode::Skip) => TestKind::Skip,
            _ if only && !is_only(test) => TestKind::Skip,
            (
                TestItemKind::Test {
                    panic_substring,
                    options,
                    ..
                },
                Some(index),
            ) => TestKind::Run(Run {
                index,
                entry: program.tests[index].clone(),
                panics: panic_substring.clone(),
                options: options.clone(),
            }),
            (TestItemKind::Test { .. }, None) => {
                let text = format!("the test `{}` was never built", test.id);
                return Err(CheckError::Internal(Internal(text)));
            }
            (
                TestItemKind::Compile {
                    kind,
                    snippet,
                    literal,
                    snapshot,
                    fixes,
                },
                _,
            ) => TestKind::Compile(Snippet {
                kind: *kind,
                text: Arc::from(snippet.as_str()),
                literal: *literal,
                // After the opening "raw`".
                start: literal.lo + 4,
                snapshot: *snapshot,
                fixes: *fixes,
            }),
        };
        file.tests.push(Test {
            id: test.id.clone(),
            name: test.name,
            kind,
            cases: (!whole).then(|| picks.clone()),
        });
    }
    let built = match &cell.native {
        None => Built::Vm(enrang_vm::prepare(&program)),
        Some(options) => {
            let bytes = executable(&program, options, &mut session.dcx)?;
            let made = Executable::new("tests", &bytes);
            Built::Native(made.map_err(|error| CheckError::Unreadable {
                path: std::env::temp_dir(),
                error,
            })?)
        }
    };
    file.program = Some(Program {
        built,
        sites: program.sites,
        shown: program.shown,
    });
    Ok(file)
}

fn is_only(test: &TestItem) -> bool {
    matches!(&test.kind, TestItemKind::Test { mode, .. } if *mode == Some(TestMode::Only))
}

/// EN1106, a `test.only` under `--ci`, and EN1111, an `allow` of a path outside the
/// project.
fn refuse(cfg: &TestConfig, session: &mut Session, checked: &Checked) {
    for test in &checked.program.tests {
        if cfg.ci && is_only(test) {
            let text = "`test.only` under `--ci`";
            let d = Diagnostic::new(
                Code::EN1106,
                text,
                test.name,
                "it would skip the other tests",
            )
            .note("a change that keeps `test.only` would pass with most tests never run");
            session.dcx.emit(d);
        }
        let TestItemKind::Test { options, .. } = &test.kind else {
            continue;
        };
        for given in &options.allow {
            if !inside(&cfg.dir, &given.path) {
                let text = "`allow` names a path outside the project root";
                let flag = if given.write {
                    "--allow-write="
                } else {
                    "--allow-read="
                };
                let d = Diagnostic::new(Code::EN1111, text, given.span, "outside the project")
                    .note(format!(
                        "a test can't widen what it may reach; the command line can, with `{flag}`"
                    ));
                session.dcx.emit(d);
            }
        }
    }
}

/// Whether `path` stays inside `dir`, links followed, with no `..`.
fn inside(dir: &Path, path: &str) -> bool {
    let path = Path::new(path);
    if path.components().any(|c| c == Component::ParentDir) {
        return false;
    }
    let Ok(root) = dir.join(".").canonicalize() else {
        return false;
    };
    // What does not exist yet is made inside the last directory that does.
    let full = root.join(path);
    let there = full.ancestors().find_map(|p| p.canonicalize().ok());
    there.is_some_and(|p| p.starts_with(&root))
}

/// The one compile test of a `x.fail.en` file, named after it.
fn alone(
    cfg: &TestConfig,
    cell: &Cell,
    session: &mut Session,
    path: &str,
    picks: &Picks,
) -> Result<TestFile, CheckError> {
    let given = PathBuf::from(path);
    let loaded = session.load(&cfg.dir, &given);
    let id = loaded.map_err(|error| CheckError::Unreadable { path: given, error })?;
    session.dcx.finish_phase().map_err(CheckError::Aborted)?;
    let map = Arc::clone(&session.map);
    let source = map.file(id);
    let first = source.text.lines().next().unwrap_or("").len() as u32;
    let snippet = Snippet {
        kind: enrang_driver::CompileKind::Fails,
        text: Arc::clone(&source.text),
        literal: Span {
            lo: source.start,
            hi: source.start + first,
        },
        start: source.start,
        snapshot: false,
        fixes: false,
    };
    let name = path.rsplit('/').next().unwrap_or(path);
    let test = Test {
        id: name.trim_end_matches(".fail.en").to_owned(),
        name: snippet.literal,
        kind: TestKind::Compile(snippet),
        cases: None,
    };
    Ok(TestFile {
        path: path.to_owned(),
        cell: cell.clone(),
        source: Arc::clone(&source.text),
        ids: vec![test.id.clone()],
        tests: Vec::from_iter(picks.picks(&test.id).then_some(test)),
        program: None,
        store: Store::default(),
        map,
    })
}
