//! The soundness attackers' programs (M4 plan g.4): each is aimed at a rule of the
//! borrow checker, so that it would fault, leak or print the wrong thing if the rule
//! were wrong. `attacks/` holds them by theme, each under a `=== name` line and
//! followed by what is due: `--- EN0706@4`, the errors `check` gives and their lines,
//! or `--- exit 0` and what the program prints, on both layouts and with the borrow
//! oracle on.

use std::fmt::Write as _;
use std::fs;

use enrang_testkit::{Harness, reported, workspace_root};

use crate::mutants::Host;
use crate::soundness::{Judged, LAYOUTS, judge};

const THEMES: &[&str] = &["borrowing", "drops", "flow", "library", "memory", "parts"];

struct Attack {
    /// Its theme and its name.
    name: String,
    source: String,
    due: String,
}

fn attacks() -> Vec<Attack> {
    let dir = workspace_root().join("crates/enrang-driver/tests/pipeline/attacks");
    let mut out = Vec::new();
    for theme in THEMES {
        let text = fs::read_to_string(dir.join(theme).with_extension("txt")).expect("a theme");
        for program in text.trim_end().split("\n\n=== ") {
            let program = program.strip_prefix("=== ").unwrap_or(program);
            let (name, rest) = program.split_once('\n').expect("a source");
            let (source, due) = rest.split_once("\n--- ").expect("what is due");
            out.push(Attack {
                name: format!("attack/{theme}/{name}"),
                source: format!("{source}\n"),
                due: due.trim_end().to_owned(),
            });
        }
    }
    out
}

/// The programs `check` passes, by case name.
pub fn accepted() -> Vec<(String, String)> {
    (attacks().into_iter())
        .filter(|attack| !attack.due.starts_with("EN"))
        .map(|attack| (attack.name, attack.source))
        .collect()
}

/// What became of the program, as its file says what is due.
fn outcome(source: &str) -> String {
    let program = Host::memory("main.en".to_owned(), source.to_owned());
    match judge(&program, LAYOUTS, false) {
        Err(why) => why,
        Ok(Some(Judged::Ran(ended))) => {
            let text = format!("{}\n{}", ended.how, ended.stdout);
            text.trim_end().to_owned()
        }
        Ok(Some(Judged::Rejected(report))) => {
            let mut text = String::new();
            for error in reported(&report) {
                let space = if text.is_empty() { "" } else { " " };
                let line = error.line().expect("a place");
                let _ = write!(text, "{space}{}@{line}", error.code);
            }
            text
        }
        Ok(other) => format!("{other:?}"),
    }
}

pub fn register(h: &mut Harness) {
    for attack in attacks() {
        h.case(attack.name, move || {
            assert_eq!(outcome(&attack.source), attack.due, "{}", attack.source);
        });
    }
}
