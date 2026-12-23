//! TESTING 18's gates on lists no enum holds: each flag of a command and each matcher of
//! Jest's that EN1104 names has a golden, and what only some of the library may contain.

use std::collections::BTreeSet;

use enrang_testkit::{Harness, workspace_root};

use crate::support::{files_under, read, run_here};

/// Where transcripts of the command line are.
const TRANSCRIPTS: [&str; 4] = [
    "tests/golden/build",
    "tests/golden/cli",
    "tests/golden/run",
    "tests/golden/testrun",
];

/// The table of Jest's matchers, and the golden that shows its messages.
const JEST: &str = "crates/enrang-sema/src/typeck/expect.rs";
const JEST_GOLDEN: &str = "tests/golden/compile/EN1104/jest_matchers.txt";

/// The names of the flags a help page lists: each line of them starts with one, and
/// `-h, --help` has two; a short page has them in its usage, as `[--evidence]`.
fn flags_of(help: &str) -> BTreeSet<String> {
    let usage = help.lines().filter_map(|l| l.strip_prefix("Usage: "));
    let brief = usage.flat_map(|l| l.split(' ')).filter_map(|w| {
        let flag = w.strip_prefix('[')?.strip_suffix(']')?;
        flag.starts_with("--").then(|| flag.to_owned())
    });
    let rows = help.lines().filter(|l| l.starts_with("  -"));
    let listed = rows.flat_map(|row| {
        let form = row.trim_start().split("  ").next().unwrap_or("");
        form.split(", ").map(|f| {
            let end = f.find(['=', '[', ' ']).unwrap_or(f.len());
            f[..end].to_owned()
        })
    });
    brief.chain(listed).collect()
}

/// The words of every command line of a transcript, each with its command's name.
fn used() -> BTreeSet<(String, String)> {
    let mut used = BTreeSet::new();
    for dir in TRANSCRIPTS {
        for name in files_under(&workspace_root().join(dir)) {
            let text = read(&format!("{dir}/{name}"));
            for line in text.lines().filter_map(|l| l.strip_prefix("$ enrang ")) {
                let mut words = line.split(' ');
                let command = words.next().unwrap_or("").to_owned();
                for word in words.take_while(|w| *w != "--") {
                    let end = word.find('=').unwrap_or(word.len());
                    used.insert((command.clone(), word[..end].to_owned()));
                }
            }
        }
    }
    used
}

/// The library's files that hold `piece` in code, as paths under `lib/`.
fn holding(piece: &str) -> Vec<String> {
    let files = files_under(&workspace_root().join("lib"));
    let holds = |name: &String| {
        let text = read(&format!("lib/{name}"));
        let mut lines = text.lines().map(str::trim_start);
        lines.any(|l| !l.starts_with("//") && l.contains(piece))
    };
    files.into_iter().filter(holds).collect()
}

pub fn register(h: &mut Harness) {
    h.case("listed/each flag of a command has a transcript", || {
        let used = used();
        let mut missing = Vec::new();
        // `explain` has none.
        for command in ["check", "run", "test", "fmt", "init", "targets"] {
            let args = [command.to_owned(), "--help".to_owned()];
            let help = run_here(&workspace_root(), &args);
            assert_eq!(help.code, 0, "{command}: {}", help.stderr);
            let flags = flags_of(&help.stdout);
            assert!(!flags.is_empty(), "{command}");
            let shown = |f: &String| used.contains(&(command.to_owned(), f.clone()));
            let bare = flags.iter().filter(|f| !shown(f));
            missing.extend(bare.map(|f| format!("{command} {f}")));
        }
        assert!(missing.is_empty(), "no golden of {}", missing.join(", "));
    });
    h.case("listed/a help page's flags are read whole", || {
        let page = "Usage: x [--brief] [file]\n\nFlags:\n  --allow-read[=<paths>]  Let it\n  -t <pattern>  Only\n  \
                    --layout=<layout>  --not this\n  -h, --help  Print\n";
        let flags = flags_of(page);
        let flags: Vec<&str> = flags.iter().map(String::as_str).collect();
        assert_eq!(flags, ["--allow-read", "--brief", "--help", "--layout", "-h", "-t"]);
    });
    h.case(
        "listed/each matcher of Jest's has its hint in a golden",
        || {
            let source = read(JEST);
            let table = source.split("const JEST: ").nth(1).expect("the table");
            let table = table.split("\n];").next().expect("its end");
            let quoted = table.split('"').skip(1).step_by(2);
            let is_name = |q: &&str| q.starts_with("to") && q.chars().all(char::is_alphanumeric);
            let golden = read(JEST_GOLDEN);
            let mut count = 0;
            for name in quoted.filter(is_name) {
                // `toBe` and `toBeNull` are what a hint points to.
                let ours = ["toBe", "toBeNull"].contains(&name);
                let head = format!("`{name}` is a matcher of Jest's");
                assert!(ours || golden.contains(&head), "no golden of `{name}`");
                count += usize::from(!ours);
            }
            assert!(count >= 12, "{count} names");
        },
    );
    h.case("listed/only `os/vm` calls the host", || {
        let files = holding("@hostCall");
        assert!(!files.is_empty());
        for file in files {
            assert!(file.starts_with("os/vm/"), "{file}");
        }
    });
    h.case(
        "listed/no `asm` of `core` or `alloc` is outside `core/port` and `core/cpu`",
        || {
            let files = holding("asm(");
            assert!(files.contains(&"core/port.en".to_owned()));
            for file in files.iter().filter(|f| !f.starts_with("os/")) {
                assert!(
                    ["core/port.en", "core/cpu.en"].contains(&file.as_str()),
                    "{file}"
                );
            }
        },
    );
}
