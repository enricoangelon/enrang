//! `print_declarations` (ARCHITECTURE 6.8): a module's declarations as its interface
//! file holds them. The text parses, prints back to itself, holds no body and no
//! parameter's default, a field's only where its own module reads it, and stays the same whatever the bodies, the comments and the
//! order of the items are.

use std::path::{Path, PathBuf};

use enrang_syntax::{FieldDefaults, print_declarations, print_file};
use enrang_testkit::{Harness, line_diff, workspace_root};

use crate::fmt::{file_name, parse_as, try_parse};
use crate::parser::spec_sources;

const WRITTEN: &str = r#"
// A comment of the author's.
import { grow, area as size } from "./shapes";
import * as words from "./words";

public class Bag<T extends Shape> implements Shape {
  // How many times it grew.
  private grown: int = count(3);
  public items: T[];

  public constructor(items: T[], private limit: usize = 10 * 2) { this.items = items; }
  public destructor() { stop(); }
  @inline
  public name(mark: u8 = '!'): string { return "bag"; }
  private abstract draw(): void;
}

assert(sizeof<Bag<Square>>() > 0);

public function area(let bag: &Bag<Square>, by: f64 = 2.0): f64 {
  return bag.items[0].side * by;
}

public const LIMIT = 4 * 1024;
"#;

const PRINTED: &str = r#"import { area as size, grow } from "./shapes";
import * as words from "./words";

public class Bag<T extends Shape> implements Shape {
  private grown: int = _;
  public items: T[];
  public constructor(items: T[], private limit: usize = _) {}
  public destructor() {}
  @inline public name(mark: u8 = _): string {}
  private abstract draw(): void;
}

public const LIMIT = 4 * 1024;

public function area(let bag: &Bag<Square>, by: f64 = _): f64 {}
"#;

/// What an importer's file has a hash of.
fn declarations(name: &str, text: &str) -> String {
    print_declarations(&parse_as(name, text).1, FieldDefaults::LeftOut)
}

fn check(name: &str, text: &str) -> Result<(), String> {
    check_as(name, text, FieldDefaults::Written)?;
    check_as(name, text, FieldDefaults::LeftOut)?;
    // The stored text has everything the hashed one is made from.
    let stored = print_declarations(&parse_as(name, text).1, FieldDefaults::Written);
    let (whole, again) = (declarations(name, text), declarations(name, &stored));
    match whole == again {
        true => Ok(()),
        false => Err(format!(
            "from the stored text:\n{}",
            line_diff(&whole, &again)
        )),
    }
}

fn check_as(name: &str, text: &str, defaults: FieldDefaults) -> Result<(), String> {
    let out = print_declarations(&parse_as(name, text).1, defaults);
    let (source, tree) = try_parse(name, &out).map_err(|why| format!("{why}\n{out}"))?;
    let again = print_declarations(&tree, defaults);
    if again != out {
        return Err(format!("printed twice:\n{}", line_diff(&out, &again)));
    }
    // The text is in the canonical style: printing it with its source keeps it, but
    // for the blank lines the author's groups of imports may want.
    let styled = print_file(&source, &tree);
    if styled != out {
        return Err(format!("not canonical:\n{}", line_diff(&out, &styled)));
    }
    Ok(())
}

/// Every `.en` file under `dir`, in order.
fn files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for path in entries {
        match path.is_dir() {
            true => files(&path, out),
            false if path.extension().is_some_and(|e| e == "en") => out.push(path),
            false => {}
        }
    }
}

pub fn register(h: &mut Harness) {
    h.case(
        "declarations/the text of a module with everything in it",
        || {
            let out = declarations("bag.en", WRITTEN);
            if out != PRINTED {
                return Err(line_diff(PRINTED, &out));
            }
            check("bag.en", WRITTEN)
        },
    );
    h.case(
        "declarations/the stored text keeps the value of a field's default",
        || {
            let tree = parse_as("bag.en", WRITTEN).1;
            let out = print_declarations(&tree, FieldDefaults::Written);
            let stored = PRINTED.replace("grown: int = _", "grown: int = count(3)");
            assert_eq!(out, stored);
        },
    );
    h.case(
        "declarations/bodies, comments and the order of items change nothing",
        || {
            let out = declarations("bag.en", WRITTEN);
            let moved = WRITTEN
                .replace("stop();", "start(); /* now */ stop();")
                .replace("10 * 2", "21")
                .replace("bag.items[0].side * by", "0.0")
                .replace("{ grow, area as size }", "{ area as size, grow }")
                .replace("assert(sizeof<Bag<Square>>() > 0);", "");
            assert_ne!(moved, WRITTEN);
            assert_eq!(declarations("bag.en", &moved), out);
            let (head, last) = moved.split_once("public const LIMIT").unwrap();
            let (imports, items) = head.split_once("public class Bag").unwrap();
            let turned = format!("{imports}public const LIMIT{last}\npublic class Bag{items}");
            assert_eq!(declarations("bag.en", &turned), out);
            Ok::<(), String>(())
        },
    );
    h.case(
        "declarations/a member's order and a type are part of the text",
        || {
            let out = declarations("bag.en", WRITTEN);
            for (from, to) in [
                (
                    "private grown: int = count(3);",
                    "private grown: uint = count(3);",
                ),
                ("by: f64 = 2.0", "by: f64"),
                ("4 * 1024", "4 * 1025"),
                ("let bag", "bag"),
            ] {
                assert_ne!(
                    declarations("bag.en", &WRITTEN.replace(from, to)),
                    out,
                    "{to}"
                );
            }
            Ok::<(), String>(())
        },
    );
    h.case("declarations/every block of SPEC", || {
        for spec in spec_sources() {
            check(&spec.name, &spec.text).map_err(|why| format!("{:?}: {why}", spec.label))?;
        }
        Ok::<(), String>(())
    });
    h.case(
        "declarations/every file of the libraries and the corpus",
        || {
            let mut checked = 0;
            for dir in ["lib", "corpus", "examples"] {
                let mut found = Vec::new();
                files(&workspace_root().join(dir), &mut found);
                for path in found {
                    let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
                    let name = match path.to_string_lossy().ends_with(".test.en") {
                        true => "m.test.en",
                        false => file_name(&text),
                    };
                    if try_parse(name, &text).is_ok() {
                        check(name, &text).map_err(|why| format!("{}: {why}", path.display()))?;
                        checked += 1;
                    }
                }
            }
            assert!(checked > 300, "only {checked} files");
            Ok::<(), String>(())
        },
    );
}
