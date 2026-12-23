//! The header of a program that is run and compared (TESTING 12): a corpus program,
//! or a near-miss of the compile tests that states what it prints.
//!
//! ```text
//! //! stdout: woof\nbeep          one line; `file` for the bytes of `<name>.stdout`
//! //! stderr: error: disk, full   compared only when stated
//! //! exit: 1                     0 when not stated, 101 after a panic
//! //! panic: "integer overflow" at 7:15
//! //! fault: wild pointer         a VM cell's fault, for a program with `unsafe`
//! //! allocs: 12                  how many allocations it makes
//! //! leaks: 1                    how many are live after it returns; 0 when not stated
//! //! differs: sizeOf<usize>      why the cells may print different bytes
//! //! cells: vm                   all | hosted | vm | the one cell it runs on
//! //! max-memory: 16MB
//! //! row: F13                    the row of TESTING 18 it is the program of
//! ```

use std::fs;
use std::path::{Path, PathBuf};

/// Where a program's expected output is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Text {
    Inline(String),
    /// In a file beside it, `<name>.stdout`.
    File,
}

/// The cells a program runs on (TESTING 12).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Cells {
    #[default]
    All,
    Hosted,
    Vm,
    One(String),
}

impl Cells {
    /// Whether the program runs on the cell `name`, a VM's or a hosted one: the VM's OS
    /// layer has every function that a hosted one has.
    pub fn has(&self, name: &str) -> bool {
        match self {
            Cells::All | Cells::Hosted => true,
            Cells::Vm => name.starts_with("vm"),
            Cells::One(cell) => cell == name,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpectedPanic {
    pub message: String,
    pub line: usize,
    pub col: usize,
}

/// What a program's header states.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProgramHeader {
    pub stdout: Option<Text>,
    pub stderr: Option<String>,
    pub exit: Option<i32>,
    pub panic: Option<ExpectedPanic>,
    pub fault: Option<String>,
    pub allocs: Option<u64>,
    pub leaks: u64,
    pub differs: Option<String>,
    pub cells: Cells,
    pub max_memory: Option<u64>,
    pub rows: Vec<String>,
}

impl ProgramHeader {
    /// Whether the header says how a run of the program ends.
    pub fn states_a_run(&self) -> bool {
        self.stdout.is_some() || self.panic.is_some() || self.fault.is_some()
    }

    /// The exit status the program ends with.
    pub fn status(&self) -> i32 {
        self.exit.unwrap_or(match self.panic {
            Some(_) => 101,
            None => 0,
        })
    }
}

/// `text` with its escapes `\n`, `\t`, `\\` and `\e` (the escape character) read.
fn unescape(text: &str) -> Result<String, String> {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        out.push(match chars.next() {
            Some('n') => '\n',
            Some('t') => '\t',
            Some('e') => '\u{1b}',
            Some('\\') => '\\',
            other => return Err(format!("unknown escape `\\{}`", other.unwrap_or(' '))),
        });
    }
    Ok(out)
}

/// The text of one output line, or of several with `\n` between them; no text is no
/// output.
fn lines(text: &str) -> Result<String, String> {
    let mut out = unescape(text)?;
    if !out.is_empty() {
        out.push('\n');
    }
    Ok(out)
}

/// `"<message>" at <line>:<col>`.
fn panic(text: &str) -> Option<ExpectedPanic> {
    let (message, at) = text.strip_prefix('"')?.rsplit_once("\" at ")?;
    let (line, col) = at.split_once(':')?;
    Some(ExpectedPanic {
        message: unescape(message).ok()?,
        line: line.parse().ok()?,
        col: col.parse().ok()?,
    })
}

/// A size as `--max-memory` takes it, `16MB` or `64KB`.
fn size(text: &str) -> Option<u64> {
    let (number, unit) = match text.strip_suffix("MB") {
        Some(number) => (number, 1 << 20),
        None => (text.strip_suffix("KB")?, 1 << 10),
    };
    number.parse::<u64>().ok()?.checked_mul(unit)
}

/// What the leading comment lines of `text` state. The keys other readers own,
/// `covers`, `target` and `library`, are passed over; any other unknown one, and one
/// that comes twice, is an error.
pub fn program_header(text: &str) -> Result<ProgramHeader, String> {
    let mut header = ProgramHeader::default();
    let mut seen: Vec<&str> = Vec::new();
    let leading = text.lines().take_while(|line| line.starts_with("//"));
    for line in leading.filter_map(|line| line.strip_prefix("//! ")) {
        let (key, value) = match line.split_once(':') {
            Some((key, value)) => (key, value.strip_prefix(' ').unwrap_or(value)),
            None => (line, ""),
        };
        if matches!(key, "covers" | "target" | "library") {
            continue;
        }
        if key == "row" {
            header.rows.push(value.to_owned());
            continue;
        }
        if seen.contains(&key) {
            return Err(format!("says `//! {key}:` twice"));
        }
        seen.push(key);
        let wrong = || format!("`//! {key}: {value}` is not a value of `{key}`");
        match key {
            "stdout" if value == "file" => header.stdout = Some(Text::File),
            "stdout" => header.stdout = Some(Text::Inline(lines(value)?)),
            "stderr" => header.stderr = Some(lines(value)?),
            "exit" => header.exit = Some(value.parse().map_err(|_| wrong())?),
            "panic" => header.panic = Some(panic(value).ok_or_else(wrong)?),
            "fault" if !value.is_empty() => header.fault = Some(value.to_owned()),
            "allocs" => header.allocs = Some(value.parse().map_err(|_| wrong())?),
            "leaks" => header.leaks = value.parse().map_err(|_| wrong())?,
            "differs" if !value.is_empty() => header.differs = Some(value.to_owned()),
            "cells" => {
                header.cells = match value {
                    "all" => Cells::All,
                    "hosted" => Cells::Hosted,
                    "vm" => Cells::Vm,
                    "vm64" | "vm32" | "lx64" => Cells::One(value.to_owned()),
                    _ => return Err(wrong()),
                };
            }
            "max-memory" => header.max_memory = Some(size(value).ok_or_else(wrong)?),
            "fault" | "differs" => return Err(wrong()),
            _ => return Err(format!("has an unknown header `//! {key}`")),
        }
    }
    if header.panic.is_some() && header.fault.is_some() {
        return Err("states a panic and a fault".to_owned());
    }
    Ok(header)
}

/// `stdout` with each address as raw pointers, `fn` values and closures print it, `0x`
/// and lowercase digits, replaced by `0x_`, for a program that `differs: address`
/// (TESTING 12).
pub fn mask_addresses(stdout: &str) -> String {
    let mut out = String::with_capacity(stdout.len());
    let mut rest = stdout;
    while let Some(at) = rest.find("0x") {
        let digits = &rest[at + 2..];
        let end = digits
            .find(|c: char| !matches!(c, '0'..='9' | 'a'..='f'))
            .unwrap_or(digits.len());
        out.push_str(&rest[..at + 2]);
        if end > 0 {
            out.push('_');
        }
        rest = &digits[end..];
    }
    out + rest
}

/// Every `.en` file under `dir`, in the order of their paths.
fn sources(dir: &Path, found: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(dir).expect("a directory");
    let mut entries: Vec<PathBuf> = entries.map(|e| e.expect("an entry").path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            sources(&path, found);
        } else if path.extension().is_some_and(|e| e == "en") {
            found.push(path);
        }
    }
}

/// The programs of the workspace at `root` that the corpus suite runs: those of
/// `corpus/`, and the near-misses of `tests/compile` whose header states a run, or is
/// broken. The twins are Rust, and those two groups of regressions are not programs that run.
pub fn corpus_programs(root: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    sources(&root.join("corpus"), &mut found);
    let skipped = ["twins", "regress/syntax", "regress/mutants"];
    let skipped = skipped.map(|area| root.join("corpus").join(area));
    found.retain(|path| !skipped.iter().any(|area| path.starts_with(area)));
    let mut fixtures = Vec::new();
    sources(&root.join("tests/compile"), &mut fixtures);
    fixtures.retain(|path| {
        path.to_string_lossy().ends_with(".pass.en") && {
            let text = fs::read_to_string(path).expect("a fixture");
            program_header(&text).map_or(true, |header| header.states_a_run())
        }
    });
    found.extend(fixtures);
    found
}
