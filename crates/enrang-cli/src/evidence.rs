//! `enrang targets --evidence`: the table of ARCHITECTURE 8.6 and TESTING 21.
//!
//! A class is printed only once a test run has reached it. The meta suite writes
//! `evidence/ledger.json` after such a run (`ledger.rs` there), and the file is part of
//! this binary: what a compiler claims is what its own source was tested for.

use crate::json::{Value, parse};
use crate::table::table;

const LEDGER: &str = include_str!("../../../evidence/ledger.json");

/// A CPU family and the `--cpu` rung that covers it.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Family {
    pub name: &'static str,
    pub rung: &'static str,
    /// What its C4 cell reads. Most families have no chip anyone can test on.
    pub c4: &'static str,
}

const fn family(name: &'static str, rung: &'static str) -> Family {
    Family {
        name,
        rung,
        c4: NO_HARDWARE,
    }
}

/// A family with real hardware available to test on: the owner's Q8400, and the
/// development machine for `Newer` (SPEC 10.6).
const fn testable(name: &'static str, rung: &'static str) -> Family {
    Family {
        name,
        rung,
        c4: PLANNED,
    }
}

/// Every family, in the order of ARCHITECTURE 8.6.
pub const FAMILIES: &[Family] = &[
    family("i386, Am386", "i386"),
    family("i486, Am486, Am5x86", "i486"),
    family("Pentium, Pentium MMX", "i586"),
    family("K5", "i586"),
    family("K6, K6-2, K6-III", "i586"),
    family("Pentium Pro, II, III", "i686"),
    family("K7", "i686"),
    family("NetBurst", "sse2"),
    family("Intel mobile: Pentium M, Core Solo/Duo", "sse2"),
    family("Atom", "sse2; x86-64 on 64-bit parts"),
    testable("Core 2 Duo, Core 2 Quad, Q8400", "sse2, x86-64"),
    testable("Newer", "sse2, x86-64"),
];

/// The four classes of SPEC 10.6.
pub const CLASSES: [&str; 4] = ["C1", "C2", "C3", "C4"];

/// What a class reads while nothing has reached it.
const PLANNED: &str = "planned";

/// What C4 reads for a family with no chip to test on.
pub const NO_HARDWARE: &str = "no hardware";

/// A class that a test run reached at a level.
struct Reached {
    class: String,
    level: String,
    /// The one family it is about, for a chip that is there: C4.
    family: Option<String>,
    /// What the run did, and on what.
    proof: String,
    commit: String,
}

pub(crate) fn text() -> String {
    support_table(LEDGER).expect("the ledger of this source is one")
}

/// The table that a ledger makes; `None` if it is not one.
pub fn support_table(ledger: &str) -> Option<String> {
    let reached = read(ledger)?;
    let mut rows = vec![vec!["family".to_owned(), "rung".to_owned()]];
    rows[0].extend(CLASSES.map(str::to_owned));
    for family in FAMILIES {
        let mut row = vec![family.name.to_owned(), family.rung.to_owned()];
        for class in CLASSES {
            let levels: Vec<&str> = (reached.iter())
                .filter(|r| r.class == class && r.is_about(family))
                .map(|r| r.level.as_str())
                .collect();
            let none = if class == "C4" { family.c4 } else { PLANNED };
            row.push(match levels.is_empty() {
                true => none.to_owned(),
                false => levels.join(", "),
            });
        }
        rows.push(row);
    }
    let mut proofs = String::new();
    for r in &reached {
        let of = r.family.as_ref().map(|f| format!(" for {f}"));
        let (class, level, of) = (&r.class, &r.level, of.unwrap_or_default());
        let commit = r.commit.get(..12).unwrap_or(&r.commit);
        proofs += &format!("{class} at {level}{of}: {}, at commit {commit}\n", r.proof);
    }
    if reached.is_empty() {
        proofs = "No test run is recorded yet, so nothing is claimed.\n".to_owned();
    }
    Some(format!(
        "Support evidence per CPU family. A class is printed only once it is reached.

{table}
{proofs}`{NO_HARDWARE}` means no such chip is available to test on.

C1  level-proven: encoder tags, assembler oracle, disassembly audit, single-step
    classification
C2  run at that level on the development host, which proves the code, not the chip
C3  emulated, naming the model
C4  real hardware: the owner's report, or the development host for programs under a system
",
        table = table(&rows),
    ))
}

impl Reached {
    fn is_about(&self, family: &Family) -> bool {
        let mut rung = family.rung.split([',', ';', ' ']);
        rung.any(|level| level == self.level)
            && self.family.as_ref().is_none_or(|f| f == family.name)
    }
}

fn read(ledger: &str) -> Option<Vec<Reached>> {
    match parse(ledger).ok()? {
        Value::Array(entries) => entries.into_iter().map(entry).collect(),
        _ => None,
    }
}

fn entry(value: Value) -> Option<Reached> {
    let Value::Object(mut fields) = value else {
        return None;
    };
    let mut take = |name: &str| {
        let at = fields.iter().position(|f| f.0 == name)?;
        match fields.swap_remove(at).1 {
            Value::Str(text) => Some(text),
            _ => None,
        }
    };
    let reached = Reached {
        family: take("family"),
        class: take("class")?,
        level: take("level")?,
        proof: take("proof")?,
        commit: take("commit")?,
    };
    let known =
        CLASSES.contains(&reached.class.as_str()) && FAMILIES.iter().any(|f| reached.is_about(f));
    (known && fields.is_empty()).then_some(reached)
}
