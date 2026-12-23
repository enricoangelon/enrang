//! TESTING 23's M4 row, item by item, mapped to the cases that enforce it as `row.rs`
//! maps M2's and M3's, and the items no other module looks at. What the VM's own suite
//! and the pipeline's prove, which cannot run here, is checked for being there.

use std::collections::BTreeSet;
use std::fs;
use std::sync::Arc;

use enrang_diag::{Code, FixtureKind, Milestone};
use enrang_driver::{MonoProgram, Root, Session, build, check};
use enrang_hir::Matcher;
use enrang_mir::StatementKind;
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Case, Harness, TempDir, corpus_programs, workspace_root};

use crate::cases::{case_since, spec_cases};
use crate::row::row_items;
use crate::support::{files_under, read};

/// Each item of the row, exactly as written, with the cases that enforce it.
const ITEMS: &[(&str, &[&str])] = &[
    (
        "300 corpus programs on `vm64` and `vm32`, including those of section 18 for `for...of` and spread, and the printed output and `--oracle` runs of the attack-review rows",
        &[
            "row/M4: the corpus holds 300 programs that run on vm64 and vm32",
            "row/M4: the corpus has TESTING 18's programs for `for...of` and spread",
            "row/M4: every TESTING 18 row that states printed output has a program printing it",
            "row/M4: the corpus runs on both layouts with the borrow oracle on",
        ],
    ),
    (
        "S1-S8, S10, S11 byte-exact",
        &[
            "row/M4: SPEC's S1 is byte-exact on vm64",
            "row/M4: SPEC's S1 is byte-exact on vm32",
            "row/M4: SPEC's `math.en` alone prints what S10 says",
            "row/M4: TESTING 9's failing test reports what it says",
            "cases/every reached case is byte-exact as a process",
            "cases/each milestone is the one TESTING 23 makes the case exact at",
        ],
    ),
    (
        "all accepted programs fault-free",
        &["row/M4: the pipeline runs every accepted program, and random ones"],
    ),
    (
        "every fault detector fires",
        &["row/M4: the VM's suite makes every fault happen"],
    ),
    (
        "every MIR statement kind hit",
        &["row/M4: the VM's suite runs every statement kind and intrinsic"],
    ),
    (
        "no `Asm` in the mono closure of S1-S8, S10 and S11",
        &["row/M4: no copy that SPEC's programs reach has `asm`"],
    ),
    (
        "must-fail suite exact for each matcher and T code",
        &[
            "row/M4: each matcher fails in the must-fail suite, and with `.not`",
            "row/M4: each T code has a report that shows it",
        ],
    ),
    (
        "leak gate on",
        &["row/M4: a test that leaks fails, and so does a program of the corpus"],
    ),
    (
        "reporters and snapshots golden",
        &["row/M4: the four reporters and the snapshot files have goldens"],
    ),
    (
        "the interface-file meta-tests of section 18",
        &["iface/every interface-file row of TESTING 18 is a case here or due later"],
    ),
    (
        "VM speed measured and recorded",
        &["row/M4: the record of the VM's speed holds the five programs"],
    ),
];

const VM_SUITE: &str = "crates/enrang-vm/tests/vm/main.rs";
const PIPELINE: &str = "crates/enrang-driver/tests/pipeline/main.rs";
const CORPUS: &str = "crates/enrang-suite/tests/corpus/main.rs";
const MUST_FAIL: &str = "tests/testrun/must-fail";
const REPORTS: &str = "tests/golden/testrun";
const SPEED: &str = "evidence/vm-speed.json";

/// The program or the tests of a case of SPEC, as the VM gets it.
fn compiled(case: &Case) -> MonoProgram {
    let dir = TempDir::new("closure");
    for file in &case.files {
        dir.write(&file.name, &file.contents);
    }
    let words: Vec<&str> = case.cmd.split_whitespace().collect();
    let entry = words.last().expect("a file");
    let entry = match entry.ends_with(".en") {
        true => entry,
        false => case.files.last().expect("a file").name.as_str(),
    };
    let target = Arc::new(resolve("vm64", &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let checked = check(&mut session, dir.path(), entry.as_ref(), target);
    let checked = checked.unwrap_or_else(|_| panic!("{} does not compile", case.id));
    let root = match words[1] {
        "test" => Root::Tests,
        _ => Root::Start(checked.program.entry),
    };
    let program = build(&mut session, &checked, root);
    program.unwrap_or_else(|_| panic!("{} does not build", case.id))
}

/// The heads of the reports under `REPORTS`, each with its file's name.
fn failures() -> Vec<(String, String)> {
    let mut out = Vec::new();
    for name in files_under(&workspace_root().join(REPORTS)) {
        let text = read(&format!("{REPORTS}/{name}"));
        let heads = text.lines().filter(|l| l.starts_with("fail["));
        out.extend(heads.map(|l| (name.clone(), l.to_owned())));
    }
    out
}

/// That `file` registers its case called `name`.
fn has_case(file: &str, name: &str) {
    assert!(read(file).contains(&format!("h.case(\"{name}\"")), "{file}");
}

pub fn register(h: &mut Harness) {
    h.case(
        "row/M4: the corpus runs on both layouts with the borrow oracle on",
        || {
            let suite = read(CORPUS);
            for piece in ["\"vm64\"", "\"vm32\"", "oracle: true"] {
                assert!(suite.contains(piece), "{piece}");
            }
        },
    );
    h.case(
        "row/M4: the pipeline runs every accepted program, and random ones",
        || {
            let main = read(PIPELINE);
            for part in ["soundness", "genown"] {
                assert!(
                    main.contains(&format!("{part}::register(&mut h);")),
                    "{part}"
                );
            }
        },
    );
    h.case("row/M4: the VM's suite makes every fault happen", || {
        has_case(VM_SUITE, "every fault has a program that ends with it");
    });
    h.case(
        "row/M4: the VM's suite runs every statement kind and intrinsic",
        || has_case(VM_SUITE, "every statement kind and intrinsic runs"),
    );
    h.case(
        "row/M4: no copy that SPEC's programs reach has `asm`",
        || {
            let since = case_since();
            let due = since.iter().filter(|(_, m)| *m == Milestone::M4);
            let mut seen = 0;
            for (id, _) in due {
                let case = spec_cases().iter().find(|c| c.id == *id).expect("a case");
                let program = compiled(case);
                for (_, body) in program.bodies.iter_enumerated() {
                    let all = body.body.blocks.iter().flat_map(|b| &b.stmts);
                    let asm = all.clone().any(|s| matches!(s.kind, StatementKind::Asm(_)));
                    assert!(!asm, "{id} reaches `asm`");
                    seen += all.count();
                }
            }
            assert!(seen > 10_000, "{seen} statements");
        },
    );
    h.case(
        "row/M4: each matcher fails in the must-fail suite, and with `.not`",
        || {
            let reports = failures();
            let mut sources = String::new();
            for file in fs::read_dir(workspace_root().join(MUST_FAIL)).expect("the files") {
                let path = file.expect("an entry").path();
                sources.push_str(&fs::read_to_string(path).expect("a file"));
            }
            for matcher in Matcher::ALL {
                let name = matcher.name();
                for not in ["", "not."] {
                    let call = format!(".{not}{name}(");
                    assert!(sources.contains(&call), "no test calls `{call}`");
                    // T0006 says what is wrong with a snapshot, not which matcher found it.
                    let snapshot = matches!(matcher, Matcher::Snapshot | Matcher::InlineSnapshot);
                    let head = format!(": `{not}{name}` ");
                    let found = reports.iter().any(|(_, l)| l.contains(&head));
                    assert!(found || snapshot, "no report of `{not}{name}`");
                }
            }
        },
    );
    h.case("row/M4: each T code has a report that shows it", || {
        let reports = failures();
        let due = Code::ALL.iter().filter(|c| {
            c.fixture() == FixtureKind::TestRun
                && c.name().starts_with('T')
                && c.since() <= Milestone::M4
        });
        let mut count = 0;
        for code in due {
            let head = format!("fail[{}]: ", code.name());
            let found = reports.iter().any(|(_, l)| l.starts_with(&head));
            assert!(found, "no report of {}", code.name());
            count += 1;
        }
        assert_eq!(count, 7);
    });
    h.case(
        "row/M4: a test that leaks fails, and so does a program of the corpus",
        || {
            let reports = failures();
            let leaked = |(file, l): &(String, String)| {
                file == "must-fail/T0003.txt" && l.starts_with("fail[T0003]")
            };
            assert!(reports.iter().any(leaked));
            // A program that means to leak says so; any other must end with nothing left.
            let says = |path: &std::path::PathBuf| {
                let text = fs::read_to_string(path).expect("a program");
                text.lines().any(|l| l.starts_with("//! leaks: "))
            };
            assert!(corpus_programs(&workspace_root()).iter().any(says));
            assert!(read(CORPUS).contains("header.leaks"));
        },
    );
    h.case(
        "row/M4: the four reporters and the snapshot files have goldens",
        || {
            let formats = read(&format!("{REPORTS}/report/formats.txt"));
            for name in ["pretty", "dots", "json", "junit"] {
                let command = format!("--reporter={name}");
                assert!(formats.contains(&command), "{command}");
            }
            let files: BTreeSet<String> = files_under(&workspace_root().join(REPORTS))
                .into_iter()
                .collect();
            assert!(files.contains("must-fail/toMatchSnapshot.txt"));
            assert!(files.iter().any(|f| f.starts_with("T0006/")));
        },
    );
    h.case(
        "row/M4: the record of the VM's speed holds the five programs",
        || {
            let record = read(SPEED);
            let names: Vec<&str> = record
                .lines()
                .filter_map(|l| l.trim().strip_prefix("{ \"name\": \""))
                .filter_map(|l| l.split('"').next())
                .collect();
            assert_eq!(names, ["calls", "sort", "strings", "trees", "closures"]);
            for line in record.lines().filter(|l| l.contains("\"name\"")) {
                for field in ["statements_per_second", "ratio"] {
                    let value = line.split(&format!("\"{field}\": ")).nth(1);
                    let value = value.and_then(|v| v.split([',', ' ']).next());
                    let value: f64 = value.and_then(|v| v.parse().ok()).expect("a number");
                    assert!(value > 1.0, "{line}");
                }
            }
        },
    );
    let names: Vec<String> = h.names().map(str::to_owned).collect();
    h.case(
        "row/TESTING 23's M4 row is the list the meta suite enforces",
        || {
            let mapped: Vec<String> = ITEMS.iter().map(|(item, _)| (*item).to_owned()).collect();
            assert_eq!(row_items(Milestone::M4), mapped);
        },
    );
    h.case(
        "row/every item of M4's row names meta cases that run",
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
