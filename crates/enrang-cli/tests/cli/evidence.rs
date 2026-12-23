//! `targets --evidence` must never claim evidence that does not exist (TESTING 21).

use enrang_cli::{CLASSES, FAMILIES, support_table};
use enrang_target::CpuLevel;
use enrang_testkit::{Harness, golden, workspace_root};

use crate::support::{INPROCESS_SUITE, inproc};

/// Two classes that a run on the development machine reaches, and one no run has.
const LEDGER: &str = r#"[
  {"class": "C2", "level": "x86-64", "proof": "600 programs ran", "commit": "0123456789abcdef"},
  {"class": "C4", "level": "x86-64", "family": "Newer", "proof": "the same", "commit": "abc"},
  {"class": "C1", "level": "i386", "proof": "every form", "commit": "5"}
]"#;

/// The rows of the table in `text`, each its cells.
fn table(text: &str) -> Vec<Vec<String>> {
    text.lines()
        .skip_while(|line| !line.starts_with("family"))
        .take_while(|line| !line.is_empty())
        .map(|line| {
            line.split("  ")
                .map(str::trim)
                .filter(|cell| !cell.is_empty())
                .map(str::to_owned)
                .collect()
        })
        .collect()
}

pub fn register(h: &mut Harness) {
    h.case("evidence/the header names the four classes", || {
        let outcome = inproc(&["targets", "--evidence"]);
        assert_eq!(outcome.code, 0);
        assert_eq!(outcome.stderr, "");
        assert_eq!(
            table(&outcome.stdout)[0],
            ["family", "rung", "C1", "C2", "C3", "C4"]
        );
    });
    h.case("evidence/every family has one row, in table order", || {
        let rows = table(&support_table("[]").expect("a ledger"));
        assert_eq!(rows.len() - 1, FAMILIES.len());
        assert_eq!(FAMILIES.len(), 12);
        for (row, family) in rows[1..].iter().zip(FAMILIES) {
            assert_eq!(row[0], family.name);
            assert_eq!(row[1], family.rung);
        }
    });
    for family in FAMILIES {
        let name = family.name;
        h.case(
            format!("evidence/{name} claims nothing before a run"),
            move || {
                let rows = table(&support_table("[]").expect("a ledger"));
                let row = rows
                    .iter()
                    .find(|row| row[0] == name)
                    .expect("the family has a row");
                assert_eq!(row.len(), 2 + CLASSES.len(), "{row:?}");
                assert_eq!(row[2..5], ["planned"; 3], "{row:?}");
                let testable = name.contains("Q8400") || name == "Newer";
                let c4 = if testable { "planned" } else { "no hardware" };
                assert_eq!(row[5], c4, "{row:?}");
            },
        );
    }
    for family in FAMILIES {
        let name = family.name;
        let rung = family.rung;
        h.case(
            format!("evidence/the rung of {name} is a real level"),
            move || {
                let cleaned = rung.replace(';', ",");
                for part in cleaned.split(',') {
                    let level = part.split_whitespace().next().expect("a word");
                    assert!(CpuLevel::from_name(level).is_some(), "{name}: {level}");
                }
            },
        );
    }
    h.case(
        "evidence/no word in the table claims what no run did",
        || {
            let text = support_table("[]").expect("a ledger");
            assert!(text.contains("\nNo test run is recorded yet, so nothing is claimed.\n"));
            let cells = table(&text).concat().join("\n");
            for claim in [
                "reached", "achieved", "proven", "verified", "passed", "yes", "commit",
            ] {
                assert!(!cells.contains(claim), "{claim}");
            }
        },
    );
    h.case("golden/evidence_of_two_runs.txt", || {
        let text = support_table(LEDGER).expect("a ledger");
        let rows = table(&text);
        let cells = |name: &str| -> [&str; 4] {
            let row = rows.iter().find(|row| row[0] == name).expect("a row");
            [&row[2], &row[3], &row[4], &row[5]]
        };
        let none = "no hardware";
        let old = ["i386", "planned", "planned", none];
        assert_eq!(cells("i386, Am386"), old);
        assert_eq!(cells("K5"), ["planned", "planned", "planned", none]);
        assert_eq!(cells("NetBurst"), ["planned", "planned", "planned", none]);
        assert_eq!(cells("Atom"), ["planned", "x86-64", "planned", none]);
        let q8400 = cells("Core 2 Duo, Core 2 Quad, Q8400");
        assert_eq!(q8400, ["planned", "x86-64", "planned", "planned"]);
        assert_eq!(cells("Newer"), ["planned", "x86-64", "planned", "x86-64"]);
        golden(INPROCESS_SUITE, "evidence_of_two_runs.txt", &text)
    });
    h.case("evidence/what is no ledger is refused", || {
        let entry = |fields: &str| format!("[{{{fields}}}]");
        let all = r#""class": "C2", "level": "x86-64", "proof": "", "commit": """#;
        assert!(support_table(&entry(all)).is_some());
        for wrong in [
            "".to_owned(),
            "{}".to_owned(),
            "[1]".to_owned(),
            entry(&all.replace("C2", "C5")),
            entry(&all.replace("x86-64", "x86")),
            entry(&all.replace("proof", "prof")),
            entry(&format!("{all}, \"more\": \"\"")),
            entry(&format!("{all}, \"family\": \"K5\"")),
        ] {
            assert!(support_table(&wrong).is_none(), "{wrong}");
        }
    });
    h.case(
        "evidence/the command prints the ledger of its source",
        || {
            let ledger = workspace_root().join("evidence/ledger.json");
            let ledger = std::fs::read_to_string(ledger).expect("the ledger");
            let text = support_table(&ledger).expect("a ledger");
            assert_eq!(inproc(&["targets", "--evidence"]).stdout, text);
        },
    );
    h.case(
        "evidence/it reads no file, so it holds in an empty directory",
        || {
            let directory = enrang_testkit::TempDir::new("evidence");
            let args = crate::support::strings(&["targets", "--evidence"]);
            let there = crate::support::enrang_in(directory.path(), &args);
            assert_eq!(there.stdout, inproc(&["targets", "--evidence"]).stdout);
            directory.write("evidence/ledger.json", "{\"i386\": \"C1\"}\n");
            directory.write("evidence/hardware.txt", "Q8400 C4\n");
            let with_ledger = crate::support::enrang_in(directory.path(), &args);
            assert_eq!(with_ledger, there);
        },
    );
}
