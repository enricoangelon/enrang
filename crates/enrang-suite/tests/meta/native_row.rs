//! TESTING 23's M5 row, item by item, mapped to the cases that enforce it as `row.rs`
//! maps M2's and M3's, and the items no other module looks at. What the suites of the
//! encoder and of the corpus prove is checked for being there.

use std::fs;
use std::path::Path;
use std::process::Command;

use enrang_diag::Milestone;
use enrang_testkit::elf::check_executable;
use enrang_testkit::{
    EXPRS_PER_PROGRAM, Harness, TempDir, corpus_programs, program_header, workspace_root,
};

use crate::cases::case_since;
use crate::row::row_items;
use crate::support::{CLI, finished, read};

/// Each item of the row, exactly as written, with the cases that enforce it.
const ITEMS: &[(&str, &[&str])] = &[
    (
        "All forms through byte oracle and level oracle, all exceptions recorded, no stale row",
        &["row/M5: the encoder's suite asks `as` for the bytes and the level of every form"],
    ),
    (
        "500 corpus programs VM equals `lx64`",
        &[
            "row/M5: the corpus holds 500 programs that run on the VM and on lx64",
            "row/M5: the corpus compares each way a program can run",
        ],
    ),
    (
        "10k `GenExpr` differential",
        &["row/M5: the corpus runs ten thousand expressions"],
    ),
    (
        "`none`, `linear`, `chaos` agree",
        &["row/M5: the corpus compares each way a program can run"],
    ),
    (
        "output audit on the corpus",
        &["row/M5: the corpus reads back every executable it makes"],
    ),
    (
        "hello ELF64 at most 12 KB",
        &[
            "row/M5: the hello is SPEC's",
            "row/M5: hello is small, needs no other program and is the same each time",
        ],
    ),
    (
        "empty-`PATH` build",
        &["row/M5: hello is small, needs no other program and is the same each time"],
    ),
    (
        "G15 byte-exact",
        &[
            "row/M5: SPEC's G15 is due by now",
            "cases/every reached case is byte-exact as a process",
        ],
    ),
    (
        "`readelf` and own parser agree",
        &["row/M5: the corpus reads back every executable it makes"],
    ),
];

const ENCODER: &str = "crates/enrang-x86/tests/x86";
const CORPUS: &str = "crates/enrang-suite/tests/corpus/main.rs";

/// SPEC 11's budget for SPEC's own hello, which is this line.
const HELLO_MAX: usize = 12 * 1024;
const HELLO: &str = "console.log(\"Hello, Enrang\");\n";

/// No budget, but a sign of waste: the project of `enrang init` puts a string together,
/// so it brings the heap.
const PROJECT_MAX: usize = 16 * 1024;

fn holds(file: &str, pieces: &[&str]) {
    let text = read(file);
    for piece in pieces {
        assert!(text.contains(piece), "{file} has no `{piece}`");
    }
}

/// Builds SPEC's hello and the project of `enrang init` in `dir`, with no environment.
fn hello(dir: &Path) -> [Vec<u8>; 2] {
    let run = |at: &Path, args: &[&str]| {
        let ran = finished(Command::new(CLI).args(args).env_clear().current_dir(at));
        assert_eq!((ran.code, ran.stderr.as_str()), (0, ""), "{args:?}");
    };
    fs::write(dir.join("line.en"), HELLO).expect("a source");
    run(dir, &["build", "line.en"]);
    run(dir, &["init", "hello"]);
    run(&dir.join("hello"), &["build"]);
    MADE.map(|(file, ..)| fs::read(dir.join(file)).expect("an executable"))
}

/// Each executable that `hello` makes, its largest size and what it prints.
const MADE: [(&str, usize, &str); 2] = [
    ("out/line", HELLO_MAX, "Hello, Enrang\n"),
    ("hello/out/hello", PROJECT_MAX, "Hello, world!\n"),
];

pub fn register(h: &mut Harness) {
    h.case(
        "row/M5: the encoder's suite asks `as` for the bytes and the level of every form",
        || {
            let of = |file: &str, pieces: &[&str]| holds(&format!("{ENCODER}/{file}"), pieces);
            of(
                "main.rs",
                &["bytes::register(&mut h);", "levels::register(&mut h);"],
            );
            of(
                "bytes.rs",
                &["/no form is missing\"", "and does not have {stale:?}"],
            );
            of(
                "levels.rs",
                &[
                    "tests/oracle_exceptions.txt",
                    "so do we: line {} is stale",
                    "is stale: it names no form",
                ],
            );
        },
    );
    h.case(
        "row/M5: the corpus holds 500 programs that run on the VM and on lx64",
        || {
            let both = |path: &std::path::PathBuf| {
                let text = fs::read_to_string(path).expect("a program");
                let header = program_header(&text).expect("a header");
                let of_vm = header.fault.is_some() || header.max_memory.is_some();
                let on = |cell: &str| header.cells.has(cell);
                on("vm64") && on("lx64") && !of_vm && header.differs.is_none()
            };
            let programs = corpus_programs(&workspace_root());
            let count = programs.iter().filter(|p| both(p)).count();
            assert!(count >= 500, "{count} programs");
        },
    );
    h.case(
        "row/M5: the corpus compares each way a program can run",
        || {
            holds(
                CORPUS,
                &[
                    "(true, AllocMode::Linear)",
                    "(false, AllocMode::None)",
                    "(true, AllocMode::Chaos(seed))",
                    "Some(first) if *first != ran",
                    "Some(first) if first.made != ran.made",
                    "Some(first) if first.said != said",
                    "line_diff(&stated, &printed)",
                ],
            )
        },
    );
    h.case("row/M5: the corpus runs ten thousand expressions", || {
        let text = read(CORPUS);
        let made = text.split("const GENERATED: usize = ").nth(1);
        let made = made.and_then(|t| t.split(';').next()?.parse::<usize>().ok());
        let made = made.expect("how many programs it makes");
        assert!(made * EXPRS_PER_PROGRAM >= 10_000, "{made} programs");
    });
    h.case(
        "row/M5: the corpus reads back every executable it makes",
        || {
            holds(
                CORPUS,
                &[
                    "sound(program, code, &asked, first.is_none())",
                    "check_executable(&plain)",
                    "check_executable(&named)",
                    "compare_loaded(&plain, &named)",
                    "audit_text(&text)",
                    "compare_readelf(&path, &elf)",
                    "round_trip(&path, &march)",
                ],
            )
        },
    );
    h.case("row/M5: the hello is SPEC's", || {
        assert!(read("docs/SPEC.md").contains(HELLO.trim_end()));
    });
    h.case("row/M5: SPEC's G15 is due by now", || {
        let since = case_since();
        let of = since.iter().find(|(id, _)| id == "G15");
        assert_eq!(of.map(|(_, m)| *m), Some(Milestone::M5));
    });
    h.case(
        "row/M5: hello is small, needs no other program and is the same each time",
        || {
            let (here, there) = (TempDir::new("hello"), TempDir::new("hello-again"));
            let made = hello(here.path());
            for ((file, max, says), made) in MADE.iter().zip(&made) {
                assert!(made.len() <= *max, "{file}: {} bytes", made.len());
                // It names no interpreter and no library, and nothing else is wrong.
                check_executable(made).unwrap_or_else(|e| panic!("{}", e.join("\n")));
                let ran = finished(Command::new(here.join(file)).env_clear());
                assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
                assert_eq!(ran.stdout, *says);
            }
            assert!(hello(there.path()) == made, "the two builds differ");
        },
    );
    let names: Vec<String> = h.names().map(str::to_owned).collect();
    h.case(
        "row/TESTING 23's M5 row is the list the meta suite enforces",
        || {
            let mapped: Vec<String> = ITEMS.iter().map(|(item, _)| (*item).to_owned()).collect();
            assert_eq!(row_items(Milestone::M5), mapped);
        },
    );
    h.case(
        "row/every item of M5's row names meta cases that run",
        move || {
            for (item, cases) in ITEMS {
                assert!(!cases.is_empty(), "{item}");
                for case in *cases {
                    assert!(names.iter().any(|n| n == case), "{item}: no case {case:?}");
                }
            }
        },
    );
}
