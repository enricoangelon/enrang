//! The programs of TESTING 23's M4 row that the documents hold: SPEC 15's samples and
//! the tour (S1-S8, S10, S11), byte-exact on both layouts of the VM, and TESTING 9's
//! failing test; and the size and the named programs of the corpus.
//!
//! `run` and `test` arrive with M4, so until the milestone is M4 the command line runs
//! in process at M4; the case gate of `cases.rs` runs them as processes from then on.
//! At M4 `run` works only with `--vm`, which SPEC's `enrang run s01.en` leaves out.

use std::fs;

use enrang_diag::Milestone;
use enrang_testkit::{
    Case, Harness, TempDir, Text, corpus_programs, line_diff, program_header, workspace_root,
};

use crate::cases::{case_since, spec_cases};
use crate::gating::Run;
use crate::support::{Place, read, run_here};

const LAYOUTS: [&str; 2] = ["vm64", "vm32"];

/// How many programs TESTING 23 wants in the corpus.
const PROGRAMS: usize = 300;

/// The programs TESTING 18 lists for `for...of` and spread: words of the list, and
/// the program they ask for.
const LISTED: &[(&str, &str)] = &[
    (
        "an index loop that grows its array",
        "forof/index-loop-grows",
    ),
    ("a `pop()` worklist", "forof/pop-worklist"),
    ("`q = []; break;`", "forof/assign-then-break"),
    ("`q.push(1); break;`", "forof/push-then-break"),
    ("assignment after the loop", "forof/assign-after-loop"),
    ("looping over `q.clone()`", "forof/assign-while-over-clone"),
    (
        "`[...q]` while assigning `q`",
        "forof/assign-while-over-spread",
    ),
    (
        "element writes through the loop variable",
        "forof/element-writes",
    ),
    (
        "an element kept from an earlier turn",
        "forof/kept-from-an-earlier-turn",
    ),
    ("zero-sized elements with `break`", "forof/zero-sized-break"),
    ("under `ds.pop()`", "forof/drops-under-pop"),
    (
        "`ds.truncate(0)` in an index loop",
        "forof/drops-under-truncate",
    ),
    (
        "under `*x = v` in a `for...of`",
        "forof/drops-under-element-write",
    ),
    ("spread order", "spread/order"),
    ("deep clone independence", "spread/deep-clone"),
    ("`break` over `[...q]`", "spread/break-over-copy"),
    ("`a = [...a]`", "spread/assign-itself"),
    ("a panic mid-clone", "spread/panic-mid-clone"),
    ("`out of memory` at `--max-memory`", "alloc/out-of-memory"),
];

/// What `cmd` prints and its status, with `files` in its directory.
fn enrang(files: &[(&str, &str)], args: &[String]) -> (String, String, i32) {
    let dir = TempDir::new("programs");
    for (name, text) in files {
        dir.write(name, text);
    }
    let ran = run_here(dir.path(), args);
    (ran.stdout, ran.stderr, ran.code)
}

/// The arguments of `cmd` on `layout`: `run` needs `--vm` at M4, and both take the
/// layout.
fn arguments(cmd: &str, layout: &str) -> Vec<String> {
    let mut words = cmd.split_whitespace().skip(1).map(str::to_owned);
    let command = words.next().expect("a command");
    let vm = (command == "run").then(|| "--vm".to_owned());
    let layout = format!("--layout={layout}");
    let start = [Some(command), vm, Some(layout)];
    start.into_iter().flatten().chain(words).collect()
}

fn exact(case: &Case, layout: &str) {
    let files: Vec<(&str, &str)> = case
        .files
        .iter()
        .map(|f| (f.name.as_str(), f.contents.as_str()))
        .collect();
    let (stdout, stderr, code) = enrang(&files, &arguments(&case.cmd, layout));
    assert_eq!(
        stdout, case.stdout.text,
        "stdout, with this stderr:\n{stderr}"
    );
    assert_eq!(stderr, case.stderr.text);
    assert_eq!(code, case.exit);
}

/// Whether the corpus program at `path`, a file of its own, ends as its header says
/// on each layout it runs on.
pub fn ends_as_stated(path: &str, run: &Run<'_>) -> bool {
    let text = read(path);
    let Ok(header) = program_header(&text) else {
        return false;
    };
    let name = path.rsplit('/').next().unwrap_or(path);
    let stdout = match &header.stdout {
        Some(Text::Inline(text)) => text.clone(),
        Some(Text::File) => read(&path.replace(".en", ".stdout")),
        None => String::new(),
    };
    let stderr = match (&header.panic, &header.stderr) {
        (Some(panic), _) => format!(
            "panic: {}\n  --> {name}:{}:{}\n",
            panic.message, panic.line, panic.col
        ),
        (None, stated) => stated.clone().unwrap_or_default(),
    };
    let place = Place::Files(vec![(name.to_owned(), text.into_bytes())]);
    header.fault.is_none()
        && LAYOUTS.iter().filter(|l| header.cells.on_vm(l)).all(|l| {
            let args = arguments(&format!("enrang run {name}"), l);
            let ran = run(&place, &args);
            ran.code == header.status() && ran.stdout == stdout && ran.stderr.starts_with(&stderr)
        })
}

/// The text of the first code block of `text` after `before`.
fn block_after<'a>(text: &'a str, before: &str) -> &'a str {
    let at = text.find(before).unwrap_or_else(|| panic!("no {before:?}"));
    let rest = &text[at..];
    let start = rest.find("\n```").expect("a block") + 4;
    let start = start + rest[start..].find('\n').expect("its first line") + 1;
    let end = rest[start..].find("```").expect("its end");
    &rest[start..start + end]
}

/// The section of `doc` that starts with `heading`.
fn section<'a>(doc: &'a str, heading: &str) -> &'a str {
    let at = doc
        .find(heading)
        .unwrap_or_else(|| panic!("no {heading:?}"));
    let end = doc[at + 3..]
        .find("\n## ")
        .map_or(doc.len(), |e| at + 3 + e);
    &doc[at..end]
}

pub fn register(h: &mut Harness) {
    for (id, _) in case_since().iter().filter(|(_, m)| *m == Milestone::M4) {
        for layout in LAYOUTS {
            let id = id.clone();
            h.case(
                format!("row/M4: SPEC's {id} is byte-exact on {layout}"),
                move || {
                    let case = spec_cases().iter().find(|c| c.id == id);
                    exact(case.expect("a case of SPEC"), layout);
                },
            );
        }
    }
    h.case(
        "row/M4: SPEC's `math.en` alone prints what S10 says",
        || {
            let case = spec_cases().iter().find(|c| c.id == "S10").expect("S10");
            let files: Vec<(&str, &str)> = case
                .files
                .iter()
                .map(|f| (f.name.as_str(), f.contents.as_str()))
                .collect();
            let spec = read("docs/SPEC.md");
            assert!(spec.contains("`enrang run src/math.en`, stdout: `12`."));
            for layout in LAYOUTS {
                let ran = enrang(&files, &arguments("enrang run src/math.en", layout));
                assert_eq!(ran, ("12\n".to_owned(), String::new(), 0), "{layout}");
            }
        },
    );
    h.case(
        "row/M4: TESTING 9's failing test reports what it says",
        || {
            let doc = read("docs/TESTING.md");
            let text = section(&doc, "## 9. A real failing test");
            let files = ["src/stack.en", "src/stack.test.en"]
                .map(|name| (name, block_after(text, &format!("`{name}`:"))));
            let report = block_after(text, "stdout, exit status 1:");
            let args = ["test", "--ci", "src/stack.test.en"].map(str::to_owned);
            assert!(text.contains(&format!("`enrang {}`, stdout", args.join(" "))));
            let (stdout, stderr, code) = enrang(&files, &args);
            assert_eq!(line_diff(report, &stdout), "", "stderr:\n{stderr}");
            assert_eq!((stderr.as_str(), code), ("", 1));
        },
    );
    h.case(
        "row/M4: the corpus holds 300 programs that run on vm64 and vm32",
        || {
            let runs = |path: &std::path::PathBuf| {
                let text = fs::read_to_string(path).expect("a program");
                let header = program_header(&text);
                header.is_ok_and(|h| LAYOUTS.iter().all(|cell| h.cells.on_vm(cell)))
            };
            let programs = corpus_programs(&workspace_root());
            let count = programs.iter().filter(|p| runs(p)).count();
            assert!(count >= PROGRAMS, "{count} programs");
        },
    );
    h.case(
        "row/M4: the corpus has TESTING 18's programs for `for...of` and spread",
        || {
            let doc = read("docs/TESTING.md");
            let start = "**Corpus programs for the same rules,**";
            let list = doc
                .lines()
                .find(|l| l.starts_with(start))
                .expect("the list");
            for (words, program) in LISTED {
                assert!(list.contains(words), "TESTING no longer lists {words:?}");
                let path = workspace_root().join(format!("corpus/{program}.en"));
                assert!(path.is_file(), "no {}", path.display());
            }
        },
    );
}
