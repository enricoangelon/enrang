//! Scenarios: `build`, `run` and `test` over whole directories (M4 plan e.5 and e.9).
//!
//! - `tests/testrun/must-fail/<name>.test.en`: tests that each have to fail, with the
//!   exact report as a golden (TESTING 4.3).
//! - `tests/<suite>/<topic>/<name>/`, for `build`, `run` and `testrun`: a directory that is
//!   copied to a fresh place, where the lines of its `cmd` run one after the other. The
//!   golden holds what each line did.
//!
//! A line of `cmd` is `enrang <args> => <status>`, `./<program> <args> => <status>`, which
//! runs a program that was built, `ls <dir>`, `cat <file>`, `cp <from> <to>` or `rm <file>`. Statuses are written by hand, so blessing never changes which outcome a
//! command has. What a line prints is kept as it is, but for milliseconds, addresses and
//! fuel: those say nothing of the scenario, and change with the library.
//!
//! The command line is the caller's: this crate knows no other.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::golden::workspace_root;
use crate::temp::TempDir;

/// The directories of `tests/` that hold scenarios, and of `tests/golden/` that hold what
/// they do.
pub const SCENARIO_SUITES: [&str; 3] = ["build", "run", "testrun"];

const MUST_FAIL: &str = "must-fail";

/// What a run of the command line did.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Ran {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
}

impl Ran {
    /// What a transcript holds below its command line.
    pub fn body(&self) -> String {
        format!(
            "[exit {}]\n[stdout]\n{}[stderr]\n{}",
            self.code, self.stdout, self.stderr
        )
    }
}

/// The command line in a directory, given its arguments.
pub type CommandLine<'a> = dyn Fn(&Path, &[String]) -> Ran + 'a;

/// A scenario, whose golden is `tests/golden/<suite>/<name>.txt`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Scenario {
    pub suite: &'static str,
    pub name: String,
    from: PathBuf,
}

/// Every scenario, in the order of its suite and its name.
pub fn scenarios() -> Vec<Scenario> {
    let mut out = Vec::new();
    for suite in SCENARIO_SUITES {
        let root = workspace_root().join("tests").join(suite);
        for topic in names(&root) {
            for name in names(&root.join(&topic)) {
                let from = root.join(&topic).join(&name);
                let name = format!("{topic}/{}", name.trim_end_matches(".test.en"));
                out.push(Scenario { suite, name, from });
            }
        }
    }
    out
}

impl Scenario {
    /// What it does, as its golden has it.
    ///
    /// # Panics
    ///
    /// If a command ends with another status than the scenario says, or the two layouts
    /// of a must-fail file report differently.
    pub fn play(&self, enrang: &CommandLine<'_>) -> String {
        if !self.name.starts_with(MUST_FAIL) {
            return play(&self.from, enrang);
        }
        let text = fails(&self.from, "vm64", enrang);
        let small = fails(&self.from, "vm32", enrang)
            .replace(" --layout=vm32", "")
            .replace("ran on vm32", "ran on vm64");
        assert_eq!(text, small, "the layouts differ");
        text
    }
}

fn names(dir: &Path) -> Vec<String> {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let name = |e: io::Result<fs::DirEntry>| e.expect("an entry").file_name().into_string();
    let mut names: Vec<String> = entries.map(|e| name(e).expect("a UTF-8 name")).collect();
    names.retain(|n| n != "out" && !n.starts_with('.'));
    names.sort();
    names
}

/// `text` with the number after each `before` that has `after` behind it as `N`.
fn hide(text: &str, before: &str, after: &str, is: fn(char) -> bool) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(before) {
        let (head, tail) = rest.split_at(at + before.len());
        out.push_str(head);
        let end = tail.find(|c| !is(c)).unwrap_or(tail.len());
        rest = &tail[end..];
        // An address of five digits is one the program wrote, not one it was given.
        out.push_str(
            match end > 0 && rest.starts_with(after) && (before != " at 0x" || end > 5) {
                true => "N",
                false => &tail[..end],
            },
        );
    }
    out + rest
}

/// `text` without what differs from run to run, and with each escape character shown.
pub fn steady(text: &str) -> String {
    let text = text.replace('\x1b', "\\e");
    let digit = |c: char| c.is_ascii_digit();
    let hex = |c: char| c.is_ascii_hexdigit();
    let text = hide(&text, "Time  ", " ms", digit);
    let text = hide(&text, "\"fuel\":", "", digit);
    let text = hide(&text, " used ", " of ", digit);
    hide(&text, " at 0x", "", hex)
}

/// Copies the files of `from`, but for `out` and hidden ones, into `to`.
pub fn copy_files(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for name in names(from) {
        let (from, to) = (from.join(&name), to.join(&name));
        match from.is_dir() {
            true => copy_files(&from, &to),
            false => drop(fs::copy(&from, &to).expect("a copy")),
        }
    }
}

/// What the lines of the `cmd` of the scenario in `from` do, in a fresh copy of it.
fn play(from: &Path, enrang: &CommandLine<'_>) -> String {
    let dir = TempDir::new("scenario");
    copy_files(from, dir.path());
    let cmd = dir.path().join("cmd");
    let lines = fs::read_to_string(&cmd).expect("a scenario has a `cmd`");
    fs::remove_file(cmd).expect("the copy goes");
    let mut out = String::new();
    for line in lines.lines().filter(|l| !l.is_empty()) {
        let words: Vec<&str> = line.split(' ').collect();
        let at = |i: usize| dir.path().join(words[i]);
        match words[0] {
            name if name == "enrang" || name.starts_with("./") => {
                let (command, status) = line
                    .rsplit_once(" => ")
                    .unwrap_or_else(|| panic!("`{line}` says no status"));
                let args = arguments(&command[name.len()..]);
                let (ran, text) = match name {
                    "enrang" => {
                        let ran = enrang(dir.path(), &args);
                        let text = transcript(&args, &ran);
                        (ran, text)
                    }
                    _ => {
                        let ran = program(&dir.path().join(name), dir.path(), &args);
                        let text = format!("$ {command}\n{}", ran.body());
                        (ran, text)
                    }
                };
                assert_eq!(ran.code.to_string(), status, "the status of:\n{text}");
                out.push_str(&steady(&text));
            }
            "ls" => out.push_str(&format!("$ {line}\n{}\n", all_names(&at(1)).join("\n"))),
            "cat" => {
                let text = fs::read_to_string(at(1)).unwrap_or_else(|e| format!("{e}\n"));
                out.push_str(&format!("$ {line}\n{text}"));
            }
            "cp" => {
                fs::copy(at(1), at(2)).expect("a copy");
                out.push_str(&format!("$ {line}\n"));
            }
            "rm" => {
                fs::remove_file(at(1)).expect("the file goes");
                out.push_str(&format!("$ {line}\n"));
            }
            _ => panic!("a scenario has no command `{line}`"),
        }
    }
    out
}

/// The names in a directory, hidden ones too.
fn all_names(dir: &Path) -> Vec<String> {
    let entries = fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let mut names: Vec<String> = (entries.map(|e| e.expect("an entry")))
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    names
}

/// What a program that was built does.
fn program(path: &Path, dir: &Path, args: &[String]) -> Ran {
    let done = Command::new(path).args(args).current_dir(dir).output();
    let done = done.unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    Ran {
        stdout: String::from_utf8_lossy(&done.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&done.stderr).into_owned(),
        code: done.status.code().unwrap_or(-1),
    }
}

/// The words of `text`, where `'…'` is one.
fn arguments(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for (i, part) in text.split('\'').enumerate() {
        match i % 2 {
            0 => out.extend(part.split(' ').filter(|w| !w.is_empty()).map(str::to_owned)),
            _ => out.push(part.to_owned()),
        }
    }
    out
}

/// The report of a must-fail file on `layout`.
fn fails(from: &Path, layout: &str, enrang: &CommandLine<'_>) -> String {
    let dir = TempDir::new("must-fail");
    let name = from.file_name().expect("a name").to_string_lossy();
    fs::copy(from, dir.join(&name)).expect("a copy");
    let mut args = ["test", "--ci", &name].map(str::to_owned).to_vec();
    if layout != "vm64" {
        args.push(format!("--layout={layout}"));
    }
    let ran = enrang(dir.path(), &args);
    assert_eq!((ran.code, &*ran.stderr), (1, ""), "{}", ran.stdout);
    steady(&transcript(&args, &ran))
}

/// A golden's whole text: the command, then what it did. Nothing about it is
/// normalised, and an output with no final newline shows on the next marker's line.
pub fn transcript(args: &[String], ran: &Ran) -> String {
    let mut text = String::from("$ enrang");
    for arg in args {
        text.push(' ');
        text.push_str(&quote(arg));
    }
    text + "\n" + &ran.body()
}

/// Shell quoting, so that a golden's first line is a command one can paste, and one
/// `enrang-suite` can run again.
fn quote(arg: &str) -> String {
    let plain = |c: char| c.is_ascii_alphanumeric() || "_-./=:+,@%".contains(c);
    if !arg.is_empty() && arg.chars().all(plain) {
        return arg.to_owned();
    }
    assert!(
        !arg.contains(['\'', '\\']),
        "no golden needs a quote or a backslash in an argument: {arg:?}"
    );
    if arg.chars().any(char::is_control) {
        let escaped: String = arg
            .chars()
            .map(|c| {
                if c.is_control() {
                    format!("\\x{:02x}", u32::from(c))
                } else {
                    c.to_string()
                }
            })
            .collect();
        return format!("$'{escaped}'");
    }
    format!("'{arg}'")
}
