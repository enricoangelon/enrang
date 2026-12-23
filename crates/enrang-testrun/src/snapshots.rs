//! Snapshots (SPEC 12.4; TESTING 8): those of `src/x.test.en` in
//! `src/__snapshots__/x.test.en.snap`, by test ID and number, and those written in
//! the test itself.

use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_base::{SourceMap, Span};
use enrang_driver::CheckError;
use enrang_mono::Site;

use crate::file::of_test;
use crate::value::Value;
use crate::{Outcome, Status, TestConfig};

const HEAD: &str = "// enrang snapshots 1";
const MARK: &str = "===";

/// The entries on record, by test ID and number.
#[derive(Clone, Debug, Default)]
pub struct Store {
    path: PathBuf,
    entries: BTreeMap<(String, usize), String>,
}

/// A snapshot a run took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Taken {
    pub place: Place,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Entry {
        id: String,
        number: usize,
    },
    /// The literal at these bytes of the test file, whose line has this indent.
    Inline {
        from: usize,
        to: usize,
        indent: usize,
    },
}

impl Taken {
    pub fn inline(site: &Site, value: &Value, map: &SourceMap) -> Taken {
        let Span { lo, hi } = site.args[0];
        let file = map.file_of(lo);
        let line = map.line_text(file.id, map.loc(lo).line);
        let place = Place::Inline {
            from: (lo.0 - file.start.0) as usize,
            to: (hi.0 - file.start.0) as usize,
            indent: line.len() - line.trim_start().len(),
        };
        let text = dedent(&lines_of(&value.lines().join("\n")));
        Taken { place, text }
    }

    pub fn entry(id: &str, number: usize, text: &str) -> Taken {
        let id = id.to_owned();
        let place = Place::Entry { id, number };
        let text = lines_of(text);
        Taken { place, text }
    }

    pub fn is_inline(&self) -> bool {
        matches!(self.place, Place::Inline { .. })
    }

    /// Whether it can be written where it goes: no `raw` literal holds a backtick.
    pub fn fits(&self) -> bool {
        !self.is_inline() || !self.text.contains('`')
    }

    fn is(&self, of: &str, n: usize) -> bool {
        matches!(&self.place, Place::Entry { id, number } if id == of && *number == n)
    }
}

/// `text` with each line's end the one that a file on any system can keep.
fn lines_of(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// `text` with no first and last line when blank, and without the indent its lines
/// share.
fn dedent(text: &str) -> String {
    let mut lines: Vec<&str> = text.lines().collect();
    if lines.first().is_some_and(|l| l.trim().is_empty()) {
        lines.remove(0);
    }
    if lines.last().is_some_and(|l| l.trim().is_empty()) {
        lines.pop();
    }
    let indents = lines.iter().filter(|l| !l.trim().is_empty());
    let shared = indents.map(|l| l.len() - l.trim_start().len()).min();
    let shared = shared.unwrap_or(0);
    let cut: Vec<&str> = lines
        .iter()
        .map(|l| l.get(shared..).unwrap_or(""))
        .collect();
    cut.join("\n")
}

impl Store {
    /// The store of the test file at `file`; empty when there is none.
    pub fn read(dir: &Path, file: &str) -> Result<Store, CheckError> {
        let file = Path::new(file);
        let name = file.file_name().unwrap_or_default().to_string_lossy();
        let own = dir.join(file).with_file_name("__snapshots__");
        let path = own.join(format!("{name}.snap"));
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == ErrorKind::NotFound => String::new(),
            Err(error) => return Err(CheckError::Unreadable { path, error }),
        };
        let mut entries = BTreeMap::new();
        let mut lines = text.lines();
        while let Some(line) = lines.next() {
            let head = line
                .strip_prefix(MARK)
                .and_then(|l| l.trim().rsplit_once(" #"));
            let Some((id, Ok(number))) = head.map(|(id, n)| (id, n.parse())) else {
                continue;
            };
            let own = lines.by_ref().take_while(|l| *l != MARK);
            let own: Vec<&str> = own.map(|l| l.strip_prefix('\\').unwrap_or(l)).collect();
            entries.insert((id.to_owned(), number), own.join("\n"));
        }
        Ok(Store { path, entries })
    }

    /// What is on record for `taken`; `inline` is the text of its literal.
    pub fn known(&self, taken: &Taken, inline: Option<&str>) -> Option<String> {
        match &taken.place {
            Place::Entry { id, number } => self.entries.get(&(id.clone(), *number)).cloned(),
            Place::Inline { .. } => Some(dedent(inline.unwrap_or(""))),
        }
    }

    /// Records what the tests that passed took. `ids` are all the tests the file has:
    /// under `-u` an entry of any other goes.
    pub fn finish(
        mut self,
        cfg: &TestConfig,
        ids: &[String],
        tests: &[Outcome],
    ) -> std::io::Result<()> {
        let before = self.entries.clone();
        let passed: Vec<&Outcome> = tests.iter().filter(|t| t.status == Status::Pass).collect();
        if cfg.update {
            self.entries.retain(|(id, number), _| {
                let there = ids.iter().any(|x| of_test(id, x));
                let took = |t: &&Outcome| t.snapshots.iter().any(|s| s.is(id, *number));
                there && passed.iter().find(|t| t.id == *id).is_none_or(took)
            });
        }
        for taken in passed.iter().flat_map(|t| &t.snapshots) {
            if let Place::Entry { id, number } = &taken.place {
                let key = (id.clone(), *number);
                self.entries.insert(key, taken.text.clone());
            }
        }
        if self.entries == before {
            return Ok(());
        }
        if self.entries.is_empty() {
            return fs::remove_file(&self.path);
        }
        let mut text = format!("{HEAD}\n");
        for ((id, number), value) in &self.entries {
            text.push_str(&format!("\n{MARK} {id} #{number}\n"));
            for line in value.split('\n') {
                let escape = line.starts_with(MARK) || line.starts_with('\\');
                text.push_str(&format!("{}{line}\n", if escape { "\\" } else { "" }));
            }
            text.push_str(&format!("{MARK}\n"));
        }
        fs::create_dir_all(self.path.parent().expect("a file in a directory"))?;
        fs::write(&self.path, text)
    }
}

/// Rewrites, under `-u`, the literals of the test file at `path` whose value is
/// another now: the inline snapshots of `tests`. `source` is what was compiled.
pub fn rewrite(path: &Path, source: &Arc<str>, tests: &[Outcome]) -> std::io::Result<()> {
    let mut edits = BTreeMap::new();
    for taken in tests.iter().flat_map(|t| &t.snapshots) {
        if let Place::Inline { from, to, indent } = taken.place {
            edits
                .entry(from)
                .or_insert((to, literal(&taken.text, indent)));
        }
    }
    let mut text = source.to_string();
    for (&from, (to, new)) in edits.iter().rev() {
        text.replace_range(from..*to, new);
    }
    if edits.is_empty() {
        return Ok(());
    }
    if fs::read_to_string(path)? != **source {
        return Err(std::io::Error::other("it changed while its tests ran"));
    }
    fs::write(path, text)
}

fn literal(text: &str, indent: usize) -> String {
    if !text.contains('\n') {
        return format!("raw`{text}`");
    }
    let (own, inner) = (" ".repeat(indent), " ".repeat(indent + 2));
    let lines = text.lines().map(|l| match l.is_empty() {
        true => "\n".to_owned(),
        false => format!("{inner}{l}\n"),
    });
    format!("raw`\n{}{own}`", lines.collect::<String>())
}
