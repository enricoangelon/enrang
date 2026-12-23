//! The evidence ledger (TESTING 21): `evidence/ledger.json`, which `enrang targets
//! --evidence` prints. It is written only when asked, on a tree with no change since
//! its commit, by running every program of the corpus on this machine:
//!
//! ```text
//! ENRANG_LEDGER=1 cargo test -p enrang-suite --test meta ledger/
//! ```
//!
//! That reaches C2 for the level `x86-64`, and C4 for `Newer` on the machine SPEC 10.6
//! names. C1 waits for the single-stepper of M8, C3 for the emulators of M9.

use std::env;
use std::fs;
use std::process::Command;

use enrang_cli::support_table;
use enrang_diag::{CURRENT_MILESTONE, Milestone};
use enrang_testkit::{Harness, skip, workspace_root};

use crate::support::read;

const LEDGER: &str = "evidence/ledger.json";

/// The chip of the machine that SPEC 10.6 names.
const DEVELOPMENT: &str = "i5-12400F";

fn git(args: &[&str]) -> Option<String> {
    let mut git = Command::new("git");
    let ran = git.args(args).current_dir(workspace_root()).output().ok()?;
    let text = String::from_utf8_lossy(&ran.stdout).trim().to_owned();
    ran.status.success().then_some(text)
}

/// How many cases the corpus suite passed; it must have run them all.
fn corpus_cases() -> usize {
    let suite = [
        "test",
        "--offline",
        "-p",
        "enrang-suite",
        "--test",
        "corpus",
    ];
    let ran = Command::new(env!("CARGO"))
        .args(suite)
        .current_dir(workspace_root())
        .output()
        .expect("cargo runs");
    let text = String::from_utf8_lossy(&ran.stdout).into_owned();
    assert!(ran.status.success(), "the corpus fails: {text}");
    passed(&text).unwrap_or_else(|| panic!("not every case ran: {text}"))
}

/// The number of passed cases in a summary where nothing was skipped or left out.
fn passed(output: &str) -> Option<usize> {
    let summary = output
        .lines()
        .rev()
        .find(|l| l.starts_with("test result: "))?;
    let whole = ["ok.", " 0 failed;", " 0 filtered out;", " 0 tests skipped"];
    let whole = whole.iter().all(|part| summary.contains(part));
    let count = summary
        .strip_prefix("test result: ok. ")?
        .split(' ')
        .next()?;
    whole.then(|| count.parse().ok()).flatten()
}

fn chip() -> String {
    let info = fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let model = info.lines().find_map(|l| l.strip_prefix("model name"));
    let model = model.map(|l| l.trim_start_matches([' ', '\t', ':']));
    model.unwrap_or("an unknown chip").to_owned()
}

/// The ledger of a run of `cases` cases at `commit`, on `chip`.
fn ledger(cases: usize, chip: &str, commit: &str) -> String {
    let entry = |class: &str, family: &str, proof: &str| {
        format!(
            "  {{\n    \"class\": \"{class}\",\n    \"level\": \"x86-64\",\n{family}    \"proof\": \"{proof}\",\n    \"commit\": \"{commit}\"\n  }}"
        )
    };
    let proof = format!("the corpus ran as it does in the VM, {cases} cases on {chip}");
    let mut entries = vec![entry("C2", "", &proof)];
    if chip.contains(DEVELOPMENT) {
        let family = "    \"family\": \"Newer\",\n";
        entries.push(entry("C4", family, "the same run, under Linux"));
    }
    format!("[\n{}\n]\n", entries.join(",\n"))
}

pub fn register(h: &mut Harness) {
    h.case(
        "ledger/it claims no class whose proof is not there yet",
        || {
            let text = read(LEDGER);
            support_table(&text).expect("a ledger");
            for (class, since) in [("C1", Milestone::M8), ("C3", Milestone::M9)] {
                let claimed = text.contains(&format!("\"class\": \"{class}\""));
                assert!(!claimed || CURRENT_MILESTONE >= since, "{class}");
            }
        },
    );
    h.case("ledger/its commits are of this repository", || {
        if git(&["rev-parse", "HEAD"]).is_none() {
            skip("git", 1, "or no history here");
            return;
        }
        for entry in read(LEDGER).split("\"commit\": \"").skip(1) {
            let commit = entry.split('"').next().expect("a value");
            let there = git(&["cat-file", "-e", &format!("{commit}^{{commit}}")]);
            assert!(there.is_some(), "no commit {commit}");
        }
    });
    h.case("ledger/what a run writes is what the command reads", || {
        let table = support_table(&ledger(600, "i5-12400F", "0123456789abcdef")).expect("a ledger");
        assert!(table.contains("\nC2 at x86-64: the corpus ran as it does in the VM, 600 cases on i5-12400F, at commit 0123456789ab\nC4 at x86-64 for Newer: "), "{table}");
        let table = support_table(&ledger(600, "a K8", "0")).expect("a ledger");
        assert!(!table.contains("C4 at"), "{table}");
    });
    h.case("ledger/only a whole run that passes counts", || {
        let whole = "test a ... ok\n\ntest result: ok. 600 passed; 0 failed; 0 filtered out; 600 total; 0 tests skipped\n";
        assert_eq!(passed(whole), Some(600));
        for (from, to) in [
            ("0 filtered", "5 filtered"),
            ("0 failed", "1 failed"),
            ("ok. 600", "FAILED. 600"),
            ("0 tests", "10 tests"),
            ("test result", "result"),
        ] {
            assert_eq!(passed(&whole.replace(from, to)), None, "{to}");
        }
    });
    if env::var("ENRANG_LEDGER").as_deref() == Ok("1") {
        h.case("ledger/written", || {
            let parts = ["Cargo.lock", "crates", "lib", "corpus", "tests"];
            let changed = git(&[&["status", "--porcelain", "--"], &parts[..]].concat());
            assert_eq!(changed.as_deref(), Some(""), "the tree has changes");
            let commit = git(&["rev-parse", "HEAD"]).expect("a commit");
            let text = ledger(corpus_cases(), &chip(), &commit);
            fs::write(workspace_root().join(LEDGER), text).expect("the ledger");
        });
    }
}
