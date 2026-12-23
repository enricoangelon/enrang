//! What TESTING 18's rows say their programs print (TESTING 23's M4 row): each output
//! a row states must be printed by a program that claims the row, by the name of its
//! file or by a `//! row:` header, and whose own header states a run. The corpus suite
//! runs those programs and compares every byte, so a row and its program can't drift
//! apart.

use std::fs;
use std::path::{Path, PathBuf};

use enrang_testkit::{Harness, Text, program_header, workspace_root};

use crate::covers::row_cells;
use crate::support::read;

/// Outputs that look like a row's own and are not: another program's, or a word of the
/// sentence. Each must still be in the document.
const NOT_OUTPUT: &[(&str, &str)] = &[("V-ME-07-fmt", "?")];

/// What stands before `prints` when another language, or a twin, does the printing.
const FOREIGN: [&str; 8] = [
    "twin",
    "twins",
    "rustc",
    "JS",
    "Node",
    "JavaScript",
    "TypeScript",
    "still",
];

/// A row of the document that states output.
struct Row {
    line: usize,
    /// Its first cell, without backticks.
    name: String,
    outputs: Vec<String>,
}

/// A piece of a cell: words, or the text of a code span.
#[derive(Debug, PartialEq, Eq)]
enum Piece {
    Words(String),
    Code(String),
}

/// The pieces of `cell` outside its parentheses, which hold what twins and other
/// languages do.
fn pieces(cell: &str) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut words = String::new();
    let mut depth = 0usize;
    let mut rest = cell;
    while let Some(c) = rest.chars().next() {
        if c == '`' {
            let ticks = if rest.starts_with("``") { "``" } else { "`" };
            let body = &rest[ticks.len()..];
            let end = body.find(ticks).unwrap_or(body.len());
            if depth == 0 {
                out.push(Piece::Words(std::mem::take(&mut words)));
                out.push(Piece::Code(body[..end].trim().to_owned()));
            }
            rest = body.get(end + ticks.len()..).unwrap_or("");
            continue;
        }
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ if depth == 0 => words.push(c),
            _ => {}
        }
        rest = &rest[c.len_utf8()..];
    }
    out.push(Piece::Words(words));
    out
}

/// The outputs `cell` states: the code spans right after `prints`, and those joined to
/// them by `then`, `and` or a comma, unless the words before say another language does.
fn outputs(cell: &str) -> Vec<String> {
    let pieces = pieces(cell);
    let mut found = Vec::new();
    let mut clause = String::new();
    let mut listing = false;
    for piece in &pieces {
        match piece {
            Piece::Words(words) => {
                let joins = [", ", ", then ", ", and ", " then ", " and "];
                listing = listing && joins.contains(&words.as_str());
                if !listing {
                    match words.rsplit_once(';') {
                        Some((_, last)) => clause = last.to_owned(),
                        None => clause.push_str(words),
                    }
                    let printer = ["prints ", "Prints ", "print ", "Print "];
                    let foreign = clause
                        .split(|c: char| !c.is_alphanumeric())
                        .any(|word| FOREIGN.contains(&word));
                    listing = printer.iter().any(|p| words.ends_with(p)) && !foreign;
                }
            }
            Piece::Code(code) if listing => found.push(code.clone()),
            Piece::Code(code) => clause.push_str(code),
        }
    }
    found
}

/// The rows from TESTING 18's named fixtures to its hermeticity list that state output,
/// without those of the reload tables, which are scenarios of `enrang dev` (M6).
fn rows(testing: &str) -> Vec<Row> {
    let mut found = Vec::new();
    let mut reload = false;
    let lines = testing.lines().enumerate();
    let lines = lines
        .skip_while(|(_, line)| !line.starts_with("**Named fixtures.**"))
        .take_while(|(_, line)| !line.starts_with("**Hermeticity:**"));
    for (index, line) in lines {
        if !line.starts_with('|') {
            if !line.is_empty() {
                reload = line.trim_start_matches('*').starts_with("Reload scenarios");
            }
            continue;
        }
        let cells: Vec<String> = row_cells(line)
            .iter()
            .map(|cell| cell.replace("\\|", "|"))
            .collect();
        let (false, Some((name, rest))) = (reload, cells.split_first()) else {
            continue;
        };
        let outputs: Vec<String> = rest.iter().flat_map(|cell| outputs(cell)).collect();
        if !outputs.is_empty() {
            found.push(Row {
                line: index + 1,
                name: name.replace('`', ""),
                outputs,
            });
        }
    }
    found
}

/// A program and what its header says it prints.
struct Program {
    /// Its file's name without its extensions.
    stem: String,
    /// Its `//! row:` headers, without backticks.
    claims: Vec<String>,
    printed: String,
}

impl Program {
    fn claims(&self, row: &Row) -> bool {
        let id: &str = row.name.split([',', ' ', ':']).next().unwrap_or("");
        let id = id.to_lowercase();
        let named = self.stem.strip_prefix(id.as_str());
        let named =
            id.len() > 1 && named.is_some_and(|rest| rest.is_empty() || rest.starts_with('-'));
        named
            || self
                .claims
                .iter()
                .any(|claim| row.name.starts_with(claim.as_str()))
    }
}

fn gather(dir: &Path, found: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            gather(&path, found);
        } else if path.extension().is_some_and(|e| e == "en") {
            found.push(path);
        }
    }
}

/// Every program the corpus suite runs.
fn programs() -> Vec<Program> {
    let root = workspace_root();
    let mut paths = Vec::new();
    for dir in ["corpus", "tests/compile"] {
        gather(&root.join(dir), &mut paths);
    }
    paths.sort();
    let mut found = Vec::new();
    for path in paths {
        let name = path.file_name().expect("a name").to_string_lossy();
        let fixture = path.starts_with(root.join("tests/compile"));
        if (fixture && !name.ends_with(".pass.en")) || path.starts_with(root.join("corpus/regress"))
        {
            continue;
        }
        let stem = name.split('.').next().unwrap_or("").to_owned();
        let text = fs::read_to_string(&path).expect("a program");
        let header = program_header(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        if fixture && !header.states_a_run() {
            continue;
        }
        let printed = match header.stdout {
            Some(Text::Inline(text)) => text,
            Some(Text::File) => fs::read_to_string(path.with_extension("stdout")).expect("a file"),
            None => String::new(),
        };
        let claims = header.rows.iter().map(|row| row.replace('`', ""));
        found.push(Program {
            stem,
            claims: claims.collect(),
            printed,
        });
    }
    found
}

/// What `rows` state and no program that claims them prints.
fn unprinted(rows: &[Row], programs: &[Program]) -> Vec<String> {
    let mut wrong = Vec::new();
    for row in rows {
        let claiming: Vec<&Program> = programs.iter().filter(|p| p.claims(row)).collect();
        for output in &row.outputs {
            let excused = NOT_OUTPUT
                .iter()
                .any(|(name, text)| row.name.starts_with(name) && text == output);
            // A row writes the lines of an output on one line.
            let printed = |p: &&&Program| {
                p.printed.contains(output.as_str())
                    || p.printed.replace('\n', " ").contains(output.as_str())
            };
            if !excused && claiming.iter().find(printed).is_none() {
                let short: String = row.name.chars().take(60).collect();
                wrong.push(format!(
                    "TESTING.md:{}: `{short}` states {output:?}, which none of its {} programs prints",
                    row.line,
                    claiming.len()
                ));
            }
        }
    }
    wrong
}

pub fn register(h: &mut Harness) {
    h.case(
        "row/M4: every TESTING 18 row that states printed output has a program printing it",
        || {
            let testing = read("docs/TESTING.md");
            let rows = rows(&testing);
            let wrong = unprinted(&rows, &programs());
            assert!(wrong.is_empty(), "{}", wrong.join("\n"));
            assert!(rows.len() >= 120, "only {} rows state output", rows.len());
            for (name, text) in NOT_OUTPUT {
                let there =
                    |row: &Row| row.name.starts_with(name) && row.outputs.iter().any(|o| o == text);
                assert!(rows.iter().any(there), "no row {name} states {text:?} now");
            }
        },
    );
    h.case("row/M4: the reading of a row's outputs sees what it must", || {
        let cell = "Compiles and prints `a` then `` b`c ``: why (twin prints `x`); prints `d`, as Node \
                    prints `y`; EN0706, whose `rustc` twin prints `z`; print `1`, `2` and `3`, and `q` gives";
        assert_eq!(outputs(cell), ["a", "b`c", "d", "1", "2", "3", "q"]);
        assert_eq!(outputs("EN0706 at `x`, which prints nothing; `y`"), Vec::<String>::new());
        let row = |name: &str, output: &str| Row {
            line: 1,
            name: name.to_owned(),
            outputs: vec![output.to_owned()],
        };
        let program = Program {
            stem: "f13-2".to_owned(),
            claims: vec!["let q".to_owned()],
            printed: "a\nb\n".to_owned(),
        };
        let programs = [program];
        assert!(unprinted(&[row("F13", "a b"), row("let q = 1;", "b")], &programs).is_empty());
        assert_eq!(unprinted(&[row("F13", "c")], &programs).len(), 1, "another output");
        assert_eq!(unprinted(&[row("F1", "a")], &programs).len(), 1, "another row");
    });
}
