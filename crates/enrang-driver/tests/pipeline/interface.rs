//! Writing interface files (ARCHITECTURE 6.8; TESTING 18): `check` in a project writes
//! one for each user module another could import, and its text depends on nothing but
//! the program. Checking again writes the same bytes; so does checking a copy of the
//! project elsewhere, or its modules in another folder, since a file names its imports
//! as its module does; so does loading the program as `test` does, since a `.test.en`
//! part is never stored. The text holds no line of the source.
//!
//! What reading one does is `stored.rs`'s.

use std::collections::BTreeMap;
use std::path::Path;

use enrang_driver::interface::{DIR, FORMAT};
use enrang_driver::{CheckOptions, Session, check_with};
use enrang_syntax::ParseMode;
use enrang_target::host_target;
use enrang_testkit::{Harness, TempDir};

use crate::support::target;

const BAG: &str = "// Fills bags, which are arrays really.
public function fill(xs: &i64[], n: i64): void {
  let i = 0; // counts up
  while (i < n) { grow(xs, i); i++; }
}
private function grow(xs: &i64[], v: i64): void { xs.push(v); }
public function first(xs: &Slice<i64>): &i64 { return &xs[0]; }
";

const BAG_TESTS: &str = "test(\"fills\", () => {
  let xs: i64[] = [];
  fill(&xs, 2);
  expect(xs.length()).toBe(2);
});
";

const WORDS: &str = "import { fill } from \"./util/bag\";
import { twice } from \"./sums\";

public function extend(zs: &i64[]): void { fill(zs, twice(1)); }

/** Reads words, one at a time. */
public final class Lexer {
  private src: &string;
  private pos: isize = 0;

  public constructor(src: &string) { this.src = src; }

  public next(): &string | null {
    if (this.pos >= this.src.length()) return null;
    const start = this.pos;
    this.pos = this.src.length();
    return this.src.slice(start, this.pos);
  }
}
";

const SUMS: &str = "public function twice(n: i64): i64 { return n * 2; }\n";

const MAIN: &str = "import { extend, Lexer } from \"./words\";
import { first } from \"./util/bag\";

let xs: i64[] = [];
extend(&xs);
*first(&xs) = 9;
const text = \"ab\".toString();
let lx = new Lexer(&text);
console.log(xs, lx.next());
";

/// Four modules under `at`: `main` imports `words` and `util/bag`, `words` imports
/// `util/bag` and `sums`, and `util/bag` has a test part.
fn project(at: &str) -> Vec<(String, String)> {
    let files = [
        ("util/bag.en", BAG),
        ("util/bag.test.en", BAG_TESTS),
        ("words.en", WORDS),
        ("sums.en", SUMS),
        ("main.en", MAIN),
    ];
    files
        .iter()
        .map(|(name, text)| (format!("{at}/{name}"), (*text).to_owned()))
        .collect()
}

/// Checks `entry` of the project of `files` in a fresh directory, `root` under it, and
/// returns every interface file that wrote, by its path under `out/interfaces/`.
fn written(
    root: &str,
    files: &[(String, String)],
    entry: &str,
    mode: ParseMode,
) -> BTreeMap<String, String> {
    let dir = TempDir::new("interface");
    for (path, text) in files {
        dir.write(&format!("{root}{path}"), text);
    }
    let root = dir.path().join(root);
    let mut session = Session::new();
    let options = CheckOptions {
        project: Some(root.clone()),
        mode,
        ..CheckOptions::default()
    };
    let target = target(host_target());
    let checked = check_with(&mut session, &root, Path::new(entry), target, &options);
    match checked {
        Ok(checked) => assert!(checked.unwritten.is_none()),
        Err(e) => {
            let shown = session.render(&enrang_diag::RenderOpts::default());
            panic!("{e:?}\n{shown}")
        }
    }
    let found = files_under(&root.join(DIR));
    for (name, text) in &found {
        let place = dir.path().to_string_lossy();
        assert!(!text.contains(&*place), "{name} names the checkout");
    }
    found
}

/// Every file under `root`, by its path from it.
fn files_under(root: &Path) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    let mut left = vec![root.to_path_buf()];
    while let Some(at) = left.pop() {
        for entry in std::fs::read_dir(&at).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                left.push(path);
                continue;
            }
            let name = path.strip_prefix(root).expect("under it");
            let name = name.to_string_lossy().replace('\\', "/");
            found.insert(name, std::fs::read_to_string(&path).expect("UTF-8"));
        }
    }
    found
}

fn of_project(root: &str, at: &str) -> BTreeMap<String, String> {
    let entry = format!("{at}/main.en");
    written(root, &project(at), &entry, ParseMode::Check)
}

/// The names a file's `import` lines give.
fn imports(text: &str) -> Vec<&str> {
    let lines = text.lines().take_while(|l| !l.starts_with('['));
    lines
        .filter_map(|l| l.strip_prefix("import "))
        .filter_map(|l| l.split(' ').next())
        .collect()
}

pub fn register(h: &mut Harness) {
    h.case(
        "interface/each module another could import gets a file, which names its imports as the module does",
        || {
            let files = of_project("", "src");
            let names: Vec<&str> = files.keys().map(String::as_str).collect();
            // `main` has statements, so nothing imports it.
            assert_eq!(names, ["src/sums.eni", "src/util/bag.eni", "src/words.eni"]);
            for (name, text) in &files {
                assert!(text.starts_with(&format!("{FORMAT}\n")), "{name}: {text}");
            }
            let words = &files["src/words.eni"];
            assert_eq!(imports(words), ["\"./sums\"", "\"./util/bag\""], "{words}");
            assert!(imports(&files["src/sums.eni"]).is_empty());
        },
    );
    h.case(
        "interface/a file holds no line of its source, no comment and no test",
        || {
            let files = of_project("", "src");
            for (name, source) in [("src/util/bag.eni", BAG), ("src/words.eni", WORDS)] {
                let text = &files[name];
                // The code of a function, as opposed to a declaration.
                let code = source
                    .lines()
                    .filter(|l| l.starts_with("    ") || l.contains("; i++"));
                for line in code.chain(["counts up", "which are", "Reads words"]) {
                    assert!(!text.contains(line.trim()), "{name} holds {line:?}");
                }
                assert!(!text.contains("fills"), "{name} holds the test part");
            }
        },
    );
    h.case("interface/a second check writes the same bytes", || {
        assert_eq!(of_project("", "src"), of_project("", "src"));
    });
    h.case(
        "interface/a checkout at another path writes the same bytes",
        || {
            assert_eq!(of_project("", "src"), of_project("some/checkout/", "src"));
        },
    );
    h.case(
        "interface/modules in another folder of a project give the same files",
        || {
            let here = of_project("", "src");
            let there = of_project("", "src/vendor/deep");
            assert_eq!(here.len(), there.len());
            for (name, text) in &here {
                let moved = name.replacen("src/", "src/vendor/deep/", 1);
                assert_eq!(Some(text), there.get(&moved), "{name}");
            }
        },
    );
    h.case(
        "interface/comments, layout and the order of a module's imports are not in its importers' files",
        || {
            let before = of_project("", "src");
            let mut files = project("src");
            let bag = files.iter_mut().find(|f| f.0 == "src/util/bag.en");
            bag.expect("the bag").1 = BAG.replace("// counts up", "").replace("; i++", ";\n  i++");
            let words = files.iter_mut().find(|f| f.0 == "src/words.en");
            let lines: Vec<&str> = WORDS.lines().collect();
            words.expect("the words").1 =
                [&[lines[1], lines[0]], &lines[2..]].concat().join("\n") + "\n";
            let after = written("", &files, "src/main.en", ParseMode::Check);
            let header = |text: &str| {
                let lines = text.lines().take_while(|l| !l.starts_with("content "));
                lines.map(str::to_owned).collect::<Vec<_>>()
            };
            for name in ["src/words.eni", "src/sums.eni"] {
                assert_eq!(header(&before[name]), header(&after[name]), "{name}");
            }
        },
    );
    h.case(
        "interface/both parse modes give the same files, the test part left out",
        || {
            let all = project("src");
            let without: Vec<(String, String)> = (all.iter().filter(|f| !f.0.contains(".test.")))
                .cloned()
                .collect();
            let check = written("", &all, "src/main.en", ParseMode::Check);
            assert_eq!(check, written("", &all, "src/main.en", ParseMode::Build));
            assert_eq!(
                check,
                written("", &without, "src/main.en", ParseMode::Check)
            );
        },
    );
}
