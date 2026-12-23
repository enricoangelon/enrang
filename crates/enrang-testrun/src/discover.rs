//! Which files hold tests, which of their tests to run, and which failed last time.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::{FileOutcome, Status, TestConfig};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `x.test.en`.
    Tests,
    /// `x.fail.en`, one compile test (SPEC 12.3).
    Snippet,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Found {
    /// As reports show it, relative to the project.
    pub path: String,
    pub kind: Kind,
}

/// The test files of `cfg.paths`: a directory's in the order of their names, and a
/// module's own for a module. With them, the directories and files these were found in.
pub fn files(cfg: &TestConfig) -> Result<(Vec<Found>, Vec<PathBuf>), String> {
    let (mut found, mut given) = (Vec::new(), Vec::new());
    let everything = [PathBuf::new()];
    let paths = match cfg.paths.is_empty() {
        true => &everything[..],
        false => &cfg.paths,
    };
    for path in paths {
        let path = relative(&cfg.dir, path);
        if cfg.dir.join(&path).is_dir() {
            let before = found.len();
            walk(&cfg.dir, &path, &mut found);
            if found.len() == before {
                return Err(none(&path));
            }
            given.push(path);
        } else {
            let file = named(&cfg.dir, &path)?;
            given.push(PathBuf::from(&file.path));
            found.push(file);
        }
    }
    let mut seen = BTreeSet::new();
    found.retain(|f| seen.insert(f.path.clone()));
    Ok((found, given))
}

/// Why a run of the tests of `path` is refused when it has none.
pub fn none(path: &Path) -> String {
    match path.as_os_str().is_empty() {
        true => "there are no tests here".to_owned(),
        false => format!("`{}` has no tests", path.display()),
    }
}

/// `path` as the walk would find it from `dir`, when it is inside.
fn relative(dir: &Path, path: &Path) -> PathBuf {
    let path: PathBuf = (path.components())
        .filter(|c| *c != Component::CurDir)
        .collect();
    if path.is_relative() && path.components().all(|c| c != Component::ParentDir) {
        return path;
    }
    let real = dir.join(&path).canonicalize().ok();
    let inside = real.zip(dir.canonicalize().ok());
    let inside = inside.and_then(|(path, dir)| Some(path.strip_prefix(dir).ok()?.to_owned()));
    inside.unwrap_or(path)
}

fn kind_of(path: &Path) -> Option<Kind> {
    let name = path.file_name()?.to_str()?;
    let is = |end: &str| name.len() > end.len() && name.ends_with(end);
    match (is(".test.en"), is(".fail.en")) {
        (true, _) => Some(Kind::Tests),
        (_, true) => Some(Kind::Snippet),
        _ => None,
    }
}

fn found(path: &Path, kind: Kind) -> Found {
    Found {
        path: path.to_string_lossy().into_owned(),
        kind,
    }
}

fn named(dir: &Path, path: &Path) -> Result<Found, String> {
    if let Some(kind) = kind_of(path) {
        return Ok(found(path, kind));
    }
    let shown = path.display();
    match enrang_driver::test_part_of(path) {
        Some(part) if dir.join(&part).is_file() => Ok(found(&part, Kind::Tests)),
        Some(part) => {
            let part = part.display();
            Err(format!("`{shown}` has no tests: there is no `{part}`"))
        }
        None => Err(format!("`{shown}` is not a `.test.en` file")),
    }
}

/// The test files under `at`, but in no hidden directory, and in no build's own.
fn walk(dir: &Path, at: &Path, out: &mut Vec<Found>) {
    let entries = fs::read_dir(dir.join(at)).into_iter().flatten().flatten();
    // A linked directory is not walked, since it may lead back here.
    let is_dir = |e: &fs::DirEntry| e.file_type().is_ok_and(|t| t.is_dir());
    let mut names: Vec<_> = entries.map(|e| (e.file_name(), is_dir(&e))).collect();
    names.sort();
    for (name, is_dir) in names {
        let path = at.join(&name);
        if !is_dir {
            out.extend(kind_of(&path).map(|kind| found(&path, kind)));
        } else if !name.to_string_lossy().starts_with('.') && path != Path::new("out") {
            walk(dir, &path, out);
        }
    }
}

/// Whether `-t`'s `pattern` finds `id`: a piece of it, where `*` stands for anything.
pub fn finds(pattern: &str, id: &str) -> bool {
    let mut rest = id;
    pattern.split('*').all(|piece| match rest.find(piece) {
        Some(at) => {
            rest = &rest[at + piece.len()..];
            true
        }
        None => false,
    })
}

fn record(dir: &Path) -> PathBuf {
    dir.join("out").join(".last-failed")
}

/// The file and the ID of each test that failed in the last run, with no ID for a
/// file that did not compile; `None` when no run is on record.
pub fn last_failed(dir: &Path) -> Option<Vec<(String, String)>> {
    let text = fs::read_to_string(record(dir)).ok()?;
    let pairs = text.lines().filter_map(|line| line.rsplit_once('\t'));
    Some(pairs.map(|(f, id)| (f.to_owned(), id.to_owned())).collect())
}

/// Writes down what failed, and keeps what failed before and was not run now. A project
/// that can't be written to has no record, which is no failure of its tests.
pub fn record_failed(cfg: &TestConfig, files: &[FileOutcome]) {
    let dir = &cfg.dir;
    let asked = |id: &str| cfg.filter.as_ref().is_none_or(|t| finds(t, id));
    let mut before = last_failed(dir).unwrap_or_default();
    before.retain(|(path, id)| {
        let Some(file) = files.iter().find(|f| f.path == *path) else {
            return dir.join(path).exists();
        };
        match file.tests.iter().find(|t| t.id == *id) {
            Some(t) => t.status == Status::Skip,
            None => file.ran() && (cfg.bail || !asked(id)),
        }
    });
    let mut text = String::new();
    for (path, id) in before {
        text.push_str(&format!("{path}\t{id}\n"));
    }
    for file in files {
        if !file.ran() {
            text.push_str(&format!("{}\t\n", file.path));
        }
        for test in file.tests.iter().filter(|t| t.status == Status::Fail) {
            text.push_str(&format!("{}\t{}\n", file.path, test.id));
        }
    }
    let path = record(dir);
    if text.is_empty() && !path.exists() {
        return;
    }
    let _ = fs::create_dir_all(dir.join("out"));
    let _ = fs::write(path, text);
}
