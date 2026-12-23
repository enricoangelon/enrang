//! The interface-file meta-tests of TESTING 18 (ARCHITECTURE 6.8; M4 plan f.7), each a
//! project that `enrang check` and `enrang run --vm` see as a user does: a module is
//! shared by putting the file `check` wrote for it where its source was. Each case is
//! named after the row it is of; [`IFACE_LATER`] has the rows that need a later command.
//!
//! What honest and damaged files do in general is the pipeline suite's `stored.rs`.

use std::fs;
use std::process::Command;

use enrang_diag::{CURRENT_MILESTONE, Milestone};
use enrang_driver::interface::{DIR, FileText};
use enrang_testkit::{Harness, TempDir};

use crate::support::{CLI, Ran, finished, read, run_here};

/// The rows that wait for a command of a later milestone, and for which.
const IFACE_LATER: &[(&str, Milestone, &str)] = &[("OQ16-dev", Milestone::M6, "`enrang dev`")];

/// A project whose entry is `main.en`.
struct Project(TempDir);

impl Project {
    fn of(files: &[(&str, &str)]) -> Project {
        let project = Project(TempDir::new("iface"));
        project.write(
            "enrang.json",
            "{ \"name\": \"shared\", \"entry\": \"main.en\" }\n",
        );
        for (name, text) in files {
            project.write(name, text);
        }
        project
    }

    fn write(&self, name: &str, text: &str) {
        self.0.write(name, text);
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.0.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
    }

    fn enrang(&self, args: &str) -> Ran {
        let args: Vec<String> = args.split(' ').map(str::to_owned).collect();
        run_here(self.0.path(), &args)
    }

    /// The interface file `check` writes for `module`.
    fn written(&self, module: &str) -> String {
        self.passes();
        self.read(&format!("{DIR}/{module}.eni"))
    }

    /// Leaves `module` only the interface file that `check` writes for it.
    fn share(&self, module: &str) {
        let text = self.written(module);
        self.write(&format!("{module}.eni"), &text);
        fs::remove_file(self.0.join(&format!("{module}.en"))).expect("its source");
    }

    /// Changes the shared file of `module` as a tool would that knows the format: each
    /// text of `edits` for the other, its hash and its number of places made to match.
    fn forge(&self, module: &str, edits: &[(&str, &str)]) {
        let name = format!("{module}.eni");
        let (mut file, _) = FileText::parse(&self.read(&name)).expect("`check` wrote it");
        let mut body = None;
        for (old, new) in edits {
            let sections = [
                &mut file.declarations,
                &mut file.contracts,
                &mut file.bodies,
            ];
            let mut found = 0;
            for (i, section) in sections.into_iter().enumerate() {
                if let Some(at) = section.find(old) {
                    found += section.matches(old).count();
                    if i == 2 {
                        body = Some(section[..at + old.len()].matches("\nfn ").count());
                    }
                    *section = section.replacen(old, new, 1);
                }
            }
            assert_eq!(found, 1, "{old:?} in\n{}", file.render());
        }
        self.write(&name, &file.render());
        let Some(body) = body else { return };
        for _ in 0..40 {
            let shown = self.enrang("check").stderr;
            let mut lines: Vec<Vec<&str>> = file
                .places
                .lines()
                .map(|l| l.split(' ').collect())
                .collect();
            if shown.contains("names more places than") {
                lines[body].pop();
            } else if shown.contains("names fewer places than") {
                lines[body].push("1:1-1");
            } else {
                return;
            }
            let lines: Vec<String> = lines.iter().map(|l| l.join(" ") + "\n").collect();
            file.places = lines.concat();
            self.write(&name, &file.render());
        }
        panic!("no number of places fits");
    }

    /// The shared file of `module` with `body` as the whole code of its function `name`.
    fn recode(&self, module: &str, name: &str, body: &str) {
        let file = self.read(&format!("{module}.eni"));
        let start = file.find(&format!("\nfn {name} {{\n")).expect("its code") + 1;
        let end = start + file[start..].find("\n}\n").expect("its end") + 3;
        let new = format!("fn {name} {{\n{body}}}\n");
        self.forge(module, &[(&file[start..end], &new)]);
    }

    /// Gives the shared file of `module` the hashes of its imports as they are now.
    fn rekey(&self, module: &str, imports: &str) {
        let name = format!("{module}.eni");
        let (mut file, _) = FileText::parse(&self.read(&name)).expect("`check` wrote it");
        let (other, _) = FileText::parse(imports).expect("`check` wrote it");
        assert_ne!(file.imports, other.imports, "nothing changed");
        file.imports = other.imports;
        self.write(&name, &file.render());
    }

    fn passes(&self) {
        let ran = self.enrang("check");
        assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
    }

    /// That the program prints `want` and ends well: on both layouts, unless a module of
    /// it is a file, which is for the host's.
    fn prints(&self, want: &str) {
        let layouts: &[&str] = match self.shares() {
            true => &["vm64"],
            false => &["vm64", "vm32"],
        };
        for layout in layouts {
            let ran = self.enrang(&format!("run --vm --layout={layout} main.en"));
            assert_eq!((ran.stdout.as_str(), ran.code), (want, 0), "{}", ran.stderr);
        }
    }

    fn shares(&self) -> bool {
        let mut found = fs::read_dir(self.0.path()).expect("the project").flatten();
        found.any(|f| f.path().extension().is_some_and(|e| e == "eni"))
    }

    /// That `check` reports one error, whose text has every one of `lines`.
    fn refused(&self, lines: &[&str]) {
        let ran = self.enrang("check");
        let shown = &ran.stderr;
        assert_eq!(ran.code, 1, "{shown}");
        assert_eq!(shown.matches("error[").count(), 1, "{shown}");
        for line in lines {
            assert!(shown.contains(line), "no {line:?} in\n{shown}");
        }
    }

    fn out_of_date(&self, module: &str, why: &str) {
        self.refused(&[
            &format!(
                "error[EN0315]: `{module}.eni` is out of date, and there is no `{module}.en` to make it again from"
            ),
            why,
        ]);
    }

    fn wrong(&self, module: &str, what: &str) {
        self.refused(&[
            &format!("error[EN0316]: the interface file of `{module}.en` {what}"),
            "= note: the file was not written by this compiler, or it was changed afterwards",
        ]);
    }
}

const GROW: &str = "public function grow(xs: &i64[]): void { xs.push(0); }\n";
const LOOK: &str = "public function grow(xs: &i64[]): void { console.log(xs.length()); }\n";

/// A `mid` that calls `lib`'s `grow` twice, and a `main` that calls it.
fn twice(mid: &str, main: &str) -> Project {
    let mid = format!(
        "import {{ grow }} from \"./lib\";\npublic function twice(xs: &i64[]): void {{\n{mid}}}\n"
    );
    let main = format!("import {{ twice }} from \"./mid\";\nlet v: i64[] = [1];\n{main}");
    Project::of(&[("lib.en", LOOK), ("mid.en", &mid), ("main.en", &main)])
}

const KEEPER: &str = "public final class Lexer {
  private src: &string;
  public constructor(src: &string) { this.src = src; }
  public peek(): &string { return this.src.slice(0, 1); }
}
public class Keeper {
  private s: &string;
  private kept: &Lexer | null = null;
  public constructor(s: &string) { this.s = s; }
  public take(o: &Lexer): void { this.kept = o; }
  public show(): void { console.log(this.s); }
}
";

const SUB: &str = "import { Keeper, Lexer } from \"./lib\";
public class Sub extends Keeper {
  private lx: &Lexer;
  public constructor(s: &string, lx: &Lexer) { this.lx = lx; super(s); }
  public override take(o: &Lexer): void { this.lx = o; }
  public override show(): void { console.log(this.lx.peek()); }
}
";

const SUB_MAIN: &str = "import { Keeper, Lexer } from \"./lib\";
import { Sub } from \"./mid\";
const s1 = \"one\".toString();
const lx = new Lexer(&s1);
let s = new Sub(&s1, &lx);
s.show();
";

/// `Keeper` with a `take` that keeps only what `o`'s fields hold.
fn keeper_v2() -> String {
    KEEPER.replace("this.kept = o;", "this.s = o.peek();")
}

const GUARDED: &str = "public class Animal { public n: i64 = 0; }
public class Dog extends Animal { }
public final class Lone {
  public n: i64 = 0;
  public constructor() {}
  public get(): i64 { return this.n; }
}
public function at(xs: &i64[], i: isize): i64 { return xs[i]; }
public function first(x: &(i64 | null)): i64 {
  if (*x == null) return 0;
  return *x;
}
public function put(a: &Animal): void { *a = new Animal(); }
public function part(p: *u8, n: isize): isize { unsafe { return Slice<u8>.fromRaw(p, n).length(); } }
public function lone(l: &Lone): i64 { return l.get(); }
public function make(): i64 { const l = new Lone(); return l.n; }
public function size(): usize { return sizeOf<i64>(); }
";

pub fn register(h: &mut Harness) {
    recheck(h);
    changed(h);
    forged(h);
    undefined(h);
    files(h);
    h.case(
        "iface/every interface-file row of TESTING 18 is a case here or due later",
        || {
            let testing = read("docs/TESTING.md");
            let from = testing.find("**Interface files:**").expect("the paragraph");
            let paragraph = testing[from..].lines().next().expect("a line");
            let source = read("crates/enrang-suite/tests/meta/iface.rs");
            let later: Vec<&str> = IFACE_LATER.iter().map(|(row, ..)| *row).collect();
            let mut rows = 0;
            for id in paragraph.split('`').skip(1).step_by(2) {
                let groups = ["F6", "MR-7", "OQ16-", "S2-", "MD3-", "Q34-", "Q44-"];
                if !groups.iter().any(|g| id.starts_with(g)) {
                    continue;
                }
                rows += 1;
                let here = source.contains(&format!("\"iface/{id}: "));
                assert!(here != later.contains(&id), "{id}");
            }
            assert!(rows >= 25, "{rows} rows");
            for (row, due, why) in IFACE_LATER {
                assert!(*due > CURRENT_MILESTONE, "{row} is due: {why}");
            }
        },
    );
}

/// What a module with no source is when only the contracts of an import changed.
fn recheck(h: &mut Harness) {
    h.case(
        "iface/OQ16-recheck: a module with no source is checked against the new contracts of its imports",
        || {
            let p = twice("  grow(xs);\n  grow(xs);\n", "twice(&v);\nconsole.log(v);\n");
            p.share("mid");
            p.prints("1\n1\n[1]\n");
            p.write("lib.en", GROW);
            p.prints("[1, 0, 0]\n");
            // Its own contract changed with it.
            let main = p.read("main.en");
            let kept = main.replace("twice(&v);", "const first = &v[0];\ntwice(&v);\nconsole.log(first);");
            p.write("main.en", &kept);
            p.refused(&["error[EN0706]: `v` cannot change while `first` still points into it"]);
            p.write("main.en", &main);
            p.write("lib.en", "public function grow(xs: &i64[], n: i64): void { xs.push(n); }\n");
            p.out_of_date("mid", "= note: it uses `grow` of `./lib`, which has changed");
            p.write("lib.en", "public function shrink(xs: &i64[]): void { xs.push(0); }\n");
            p.out_of_date("mid", "= note: it uses `grow` of `./lib`, which is gone");
        },
    );
    h.case(
        "iface/OQ16-recheck: a folder imported by its name is every file in it",
        || {
            let mid = "import * as parts from \"./parts\";
public function both(xs: &i64[]): void {
  parts.first.look(xs);
  parts.second.grow(xs);
}
";
            let main = "import { both } from \"./mid\";\nlet v: i64[] = [1];\nconst first = &v[0];\nboth(&v);\nconsole.log(first);\n";
            let look = "public function look(xs: &i64[]): void { console.log(\"look\"); }\n";
            let p = Project::of(&[
                ("parts/first.en", look),
                ("parts/second.en", LOOK),
                ("mid.en", mid),
                ("main.en", main),
            ]);
            p.share("mid");
            p.prints("look\n1\n1\n");
            p.write("parts/second.en", GROW);
            p.refused(&["error[EN0706]: `v` cannot change while `first` still points into it"]);
            fs::remove_file(p.0.join("parts/second.en")).expect("its source");
            p.refused(&[
                "error[EN0305]: import path not found: `./parts/second`, which `mid.eni` needs",
            ]);
        },
    );
    h.case(
        "iface/OQ16-recheck: an error it finds is at its place in the source, with a note that says why",
        || {
            let p = twice(
                "  const e = &xs[0];\n  grow(xs);\n  console.log(e);\n",
                "twice(&v);\n",
            );
            p.share("mid");
            let shared = p.read("mid.eni");
            p.prints("1\n1\n");
            p.write("lib.en", GROW);
            p.refused(&[
                "error[EN0706]: `xs` cannot change while `e` still points into it\n --> mid.en:4:3",
                "| 3:13: shared borrow of `xs` starts here, held by `e`",
                "| 5:15: `e` is used again here",
                "= note: `mid.eni`: this module has no source; it was rechecked against the new `lib`",
            ]);
            assert_eq!(p.read("mid.eni"), shared, "`check` changes no file it reads");
        },
    );
    h.case(
        "iface/OQ16-refit-override: an override with no source must fit the new contract it overrides",
        || {
            let p = Project::of(&[("lib.en", KEEPER), ("mid.en", SUB), ("main.en", SUB_MAIN)]);
            p.share("mid");
            p.prints("o\n");
            p.write("lib.en", &keeper_v2());
            p.refused(&[
                "error[EN0615]: `Sub.take` keeps `o` itself, but `Keeper.take` keeps only what `o`'s fields hold",
                "= note: `mid.eni`: this module has no source; it was rechecked against the new `lib`",
            ]);
        },
    );
    h.case(
        "iface/OQ16-refit-forged: with a header that says nothing changed, it is the file that is wrong",
        || {
            let p = Project::of(&[("lib.en", KEEPER), ("mid.en", SUB), ("main.en", SUB_MAIN)]);
            p.share("mid");
            p.write("lib.en", &keeper_v2());
            // What `check` writes for another module with the same import.
            let other = "import { Keeper, Lexer } from \"./lib\";
public function f(k: &Keeper, l: &Lexer): void { k.take(l); }\n";
            let main = "import * as mid from \"./mid\";\n";
            let q = Project::of(&[
                ("lib.en", &keeper_v2()),
                ("mid.en", other),
                ("main.en", main),
            ]);
            p.rekey("mid", &q.written("mid"));
            p.wrong(
                "mid",
                "holds code that does not pass its checks: `Sub.take` keeps `o` itself, but `Keeper.take` keeps only what `o`'s fields hold",
            );
        },
    );
    h.case(
        "iface/OQ16-refit-copy: a copyable class with no source must not become a second writer",
        || {
            let lib = "public function touch(xs: &i64[]): void { console.log(xs.length()); }\n";
            let mid = "import { touch } from \"./lib\";
public class Cursor implements Copy {
  private v: &i64[];
  public constructor(v: &i64[]) { this.v = v; }
  public poke(): void { touch(this.v); }
  public first(): readonly &i64 { return &this.v[0]; }
}
";
            let main = "import { Cursor } from \"./mid\";
let data: i64[] = [1];
let c1 = new Cursor(&data);
const c2 = c1;
const f = c2.first();
c1.poke();
console.log(*f);
";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("1\n1\n");
            p.write("lib.en", &lib.replace("console.log(xs.length());", "xs.push(0);"));
            p.refused(&[
                "error[EN0418]: `Cursor` writes through its reference fields, so copying it would make two writers",
                "= note: `mid.eni`: this module has no source; it was rechecked against the new `lib`",
            ]);
        },
    );
    h.case(
        "iface/OQ16-refit-narrow: a `null` test in code with no source must still hold",
        || {
            let lib = "public class Box2 { public v: string | null = null; }
public function look(b: &Box2): void { console.log(b.v); }\n";
            let mid = "import { Box2, look } from \"./lib\";
public function f(b: &Box2): isize {
  if (b.v != null) {
    look(b);
    return b.v.length();
  }
  return 0;
}
";
            let main = "import { Box2 } from \"./lib\";
import { f } from \"./mid\";
let b = new Box2 { v: \"abc\" };
console.log(f(&b));
";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("abc\n3\n");
            p.write("lib.en", &lib.replace("console.log(b.v);", "b.v = null;"));
            p.refused(&[
                "error[EN0401]: `b.v` may be `null` here\n --> mid.en:5:12",
                "| 4:10: this may write through it",
                "= note: `mid.eni`: this module has no source; it was rechecked against the new `lib`",
            ]);
        },
    );
    h.case(
        "iface/OQ16-witness: what an importer is told does not depend on whether a module has its source",
        || {
            let lib = "public function grow(xs: &i64[]): void { helper(xs); }
private function helper(xs: &i64[]): void { xs.push(0); }\n";
            let mid = "import { grow } from \"./lib\";\npublic function f(xs: &i64[]): void { grow(xs); }\n";
            let main = "import { f } from \"./mid\";\nlet k: i64[] = [1];\nf(&k);\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            let file = p.written("mid");
            p.write("main.en", &main.replace("let k", "const k"));
            let told = p.enrang("check").stderr;
            assert!(told.contains("error[EN0608]: `f` can change `xs`, but `k` is `const`"), "{told}");
            p.write("main.en", main);
            p.share("mid");
            p.write("main.en", &main.replace("let k", "const k"));
            assert_eq!(p.enrang("check").stderr, told);
            // Another way to the same contract changes neither the words nor the file.
            p.write("lib.en", &lib.replacen("helper(xs);", "helper(xs); xs.push(0);", 1));
            assert_eq!(p.enrang("check").stderr, told);
            p.write("mid.en", mid);
            p.write("main.en", main);
            assert_eq!(p.written("mid"), file);
        },
    );
}

/// What a module with no source is when an import declares something else.
fn changed(h: &mut Harness) {
    let base = "public class Thing {
  public label: string;
  public id: i64;
  public constructor(label: string, id: i64) { this.label = label; this.id = id; }
}
";
    let reordered = base.replace(
        "  public label: string;\n  public id: i64;\n",
        "  public id: i64;\n  public label: string;\n",
    );
    let make = "import { Thing } from \"./base\";
public function make(): Thing { return new Thing(\"ada\", 7); }\n";
    let shows = "import { make } from \"./lib\";
public function show(): void { const t = make(); console.log(t.label); }\n";
    let main = "import { show } from \"./mid\";\nshow();\n";
    let v2 = reordered.clone();
    h.case(
        "iface/S2-01-transitive: a class that reaches a module only through another import",
        move || {
            let files = [
                ("base.en", base),
                ("lib.en", make),
                ("mid.en", shows),
                ("main.en", main),
            ];
            let p = Project::of(&files);
            p.share("mid");
            p.prints("ada\n");
            p.write("base.en", &v2);
            p.out_of_date(
                "mid",
                "= note: it uses `Thing` of `./base`, which has changed",
            );
            p.write("mid.en", shows);
            p.prints("ada\n");
        },
    );
    h.case(
        "iface/F6: a check after an edit writes what a check from nothing writes",
        move || {
            let files = [
                ("base.en", base),
                ("lib.en", make),
                ("mid.en", shows),
                ("main.en", main),
            ];
            for edited in [
                reordered.clone(),
                base.replace("public class", "public final class"),
            ] {
                let warm = Project::of(&files);
                warm.passes();
                warm.write("base.en", &edited);
                let cold = Project::of(&[("base.en", &edited), files[1], files[2], files[3]]);
                for module in ["base", "lib", "mid"] {
                    assert_eq!(warm.written(module), cold.written(module), "{module}");
                }
                warm.prints("ada\n");
            }
        },
    );
    h.case(
        "iface/S2-11-final: a class made `final` under a subclass with no source",
        || {
            let lib = "public class Pet {
  public name: string = \"pet\";
  public hello(): void { console.log(this.name); }
}
";
            let mid = "import { Pet } from \"./lib\";
public class Puppy extends Pet { }
public function make(): Box<Pet> { return new Box<Puppy>(new Puppy()); }\n";
            let main = "import { make } from \"./mid\";\nmake().hello();\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("pet\n");
            p.write("lib.en", &lib.replace("public class", "public final class"));
            p.out_of_date("mid", "= note: it uses `Pet` of `./lib`, which has changed");
            p.write("mid.en", mid);
            p.refused(&["error[EN0442]"]);
        },
    );
    h.case(
        "iface/S2-11-abstract: a method made `abstract` under a subclass with no source",
        || {
            let lib = "public abstract class Shape { public area(): i64 { return 1; } }\n";
            let mid = "import { Shape } from \"./lib\";
public class Blob extends Shape { }
public function size(): i64 { const b = new Blob(); return b.area(); }\n";
            let main = "import { size } from \"./mid\";\nconsole.log(size());\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("1\n");
            let v2 = lib.replace("area(): i64 { return 1; }", "abstract area(): i64;");
            p.write("lib.en", &v2);
            p.out_of_date(
                "mid",
                "= note: it uses `Shape.area` of `./lib`, which has changed",
            );
            p.write("mid.en", mid);
            p.refused(&["error[EN0446]"]);
        },
    );
    h.case(
        "iface/Q44-hash: whether a type parameter may stand for a view is part of a declaration",
        || {
            let lib = "public function show<T>(x: &T): void { console.log(1); }\n";
            let mid = "import { show } from \"./lib\";
public function f(s: &Slice<u8>): void { show(s.slice(0, 2)); }\n";
            let main = "import { f } from \"./mid\";\nconst xs: u8[] = [1, 2, 3];\nf(&xs);\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("1\n");
            p.write("lib.en", &lib.replace("log(1)", "log(sizeOf<T>())"));
            p.out_of_date("mid", "= note: it uses `show` of `./lib`, which has changed");
            p.write("mid.en", mid);
            let view = "error[EN0401]: `T` can't stand for the view `Slice<u8>`";
            p.refused(&[view]);
            // It is read off the code, so a shared `show` can state nothing else.
            p.write("mid.en", &mid.replace("s.slice(0, 2)", "&1"));
            p.share("lib");
            p.write("main.en", "import { show } from \"./lib\";\nconst xs: u8[] = [1, 2];\nshow(xs.slice(0, 1));\n");
            p.refused(&[view]);
        },
    );
    h.case(
        "iface/MD3-03-default: a field a named form leaves out has the default its class gives it now",
        || {
            let lib = "public class Config {
  public verbose: bool;
  public retries: i64 = 3;
  private hidden: i64 = 1;
}
";
            let mid = "import { Config } from \"./lib\";
public function make(): Config { return new Config { verbose: true }; }\n";
            let main = "import { make } from \"./mid\";\nconsole.log(make().retries);\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.prints("3\n");
            p.share("mid");
            p.prints("3\n");
            p.write("lib.en", &lib.replace("= 3", "= 5"));
            p.prints("5\n");
        },
    );
    h.case(
        "iface/a name that now stands for something else, or for more, is a change",
        || {
            let main = "import { go } from \"./mid\";\nconsole.log(go());\n";
            let two = [
                ("one.en", "public function pick(): string { return \"one\"; }\n"),
                ("two.en", "public function pick(): string { return \"two\"; }\n"),
            ];
            let through = |n: &str| format!("public import {{ pick }} from \"./{n}\";\n");
            let any = "public function pick<T>(x: &T): string { return \"any\"; }\n";
            let of = |ty: &str| format!("public function pick(x: {ty}): string {{ return \"{ty}\"; }}\n");
            // What `mid` calls, the module it is in before and after, and what it prints.
            let cases = [
                ("pick()", through("one"), through("two"), ["one\n", "two\n"]),
                ("pick(&1)", any.to_owned(), format!("{any}{}", of("&i64")), ["any\n", "&i64\n"]),
                ("pick(1)", of("i64"), of("i64") + &of("bool"), ["i64\n", "i64\n"]),
            ];
            for (call, before, after, prints) in cases {
                let mid = format!(
                    "import {{ pick }} from \"./lib\";\npublic function go(): string {{ return {call}; }}\n"
                );
                let p = Project::of(&[("lib.en", &before), ("mid.en", &mid), ("main.en", main)]);
                two.iter().for_each(|(name, text)| p.write(name, text));
                p.share("mid");
                p.prints(prints[0]);
                p.write("lib.en", &after);
                p.out_of_date("mid", "= note: it uses `pick` of `./lib`, which has changed");
                fs::remove_file(p.0.join("mid.eni")).expect("its file");
                p.write("mid.en", &mid);
                p.prints(prints[1]);
            }
        },
    );
    h.case(
        "iface/a change in a leaf reaches every module above it, with its source and without",
        || {
            let forward = |from: &str| {
                format!("import {{ grow }} from \"./{from}\";\npublic function up(xs: &i64[]): void {{ grow(xs); }}\n")
            };
            let mid = forward("leaf");
            let top = forward("mid").replace("grow", "up").replace("function up", "function top");
            let main = "import { top } from \"./top\";\nconst v: i64[] = [1];\ntop(&v);\n";
            for shared in [&[][..], &["mid"], &["mid", "top"]] {
                let p = Project::of(&[
                    ("leaf.en", LOOK),
                    ("mid.en", &mid),
                    ("top.en", &top),
                    ("main.en", main),
                ]);
                shared.iter().for_each(|m| p.share(m));
                p.prints("1\n");
                p.write("leaf.en", GROW);
                p.refused(&["error[EN0608]: `top` can change `xs`, but `v` is `const`"]);
            }
        },
    );
}

/// What a file says that no `check` wrote.
fn forged(h: &mut Harness) {
    let grows = "import { grow } from \"./lib\";\nlet v: i64[] = [1];\nconst first = &v[0];\ngrow(&v);\nconsole.log(first);\n";
    h.case(
        "iface/OQ16-grow: a file whose contract is not its code's",
        move || {
            let p = Project::of(&[
                ("lib.en", GROW),
                ("main.en", "import * as lib from \"./lib\";\n"),
            ]);
            p.share("lib");
            p.write("main.en", grows);
            let changes = "error[EN0706]: `v` cannot change while `first` still points into it";
            p.refused(&[changes]);
            p.forge("lib", &[("perms(write)", "perms(read)")]);
            p.wrong(
                "lib",
                "says `grow` only reads `xs`, but its code changes it",
            );
        },
    );
    h.case(
        "iface/MR-7: a file beside its source changes nothing",
        move || {
            let p = Project::of(&[
                ("lib.en", GROW),
                ("main.en", "import * as lib from \"./lib\";\n"),
            ]);
            p.share("lib");
            let shared = p.read("lib.eni");
            p.forge("lib", &[("perms(write)", "perms(read)")]);
            p.write("main.en", grows);
            p.write("lib.en", GROW);
            p.refused(&["error[EN0706]: `v` cannot change while `first` still points into it"]);
            // Edited by hand, it is not what its `content` line says.
            fs::remove_file(p.0.join("lib.en")).expect("its source");
            p.write("lib.eni", &shared.replace("perms(write)", "perms(read)"));
            p.out_of_date(
                "lib",
                "= note: it is damaged: its contents don't match its `content` line",
            );
        },
    );
    h.case(
        "iface/S2-18-unsafe: a write through a raw pointer outside `unsafe`",
        || {
            let lib =
                "public function poke(x: &i64): void { unsafe { const p = x as *i64; *p = 5; } }\n";
            let main =
                "import { poke } from \"./lib\";\nlet n: i64 = 1;\npoke(&n);\nconsole.log(n);\n";
            let p = Project::of(&[("lib.en", lib), ("main.en", main)]);
            p.share("lib");
            p.prints("5\n");
            p.forge(
                "lib",
                &[
                    ("*_4 = const 5: i64 @ r0;", "*_4 = const 5: i64;"),
                    ("perms(write)", "perms(read)"),
                ],
            );
            p.wrong(
                "lib",
                "writes through a raw pointer outside `unsafe` in `poke`",
            );
        },
    );
    h.case(
        "iface/Q34-types: a function that gives back another type",
        || {
            let lib = "public function add(a: i32): i32 { return a; }\n";
            let main = "import { add } from \"./lib\";\nconsole.log(add(1));\n";
            let p = Project::of(&[("lib.en", lib), ("main.en", main)]);
            p.share("lib");
            p.prints("1\n");
            p.forge("lib", &[("_0 = copy _1;", "_0 = const \"one\": string;")]);
            p.wrong("lib", "breaks the code's own rules");
        },
    );
    h.case(
        "iface/MD3-01-private: a write to a field the code can't see",
        || {
            let lib = "public class View { public n: i64 = 1; private m: i64 = 2; }\n";
            let mid = "import { View } from \"./lib\";\npublic function poke(v: &View): void { v.n = 99; }\n";
            let main = "import * as mid from \"./mid\";\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.forge("mid", &[("(*_1).n = const 99", "(*_1).m = const 99")]);
            p.wrong("mid", "uses the field `m` of `View`, which it can't see, in `poke`");
        },
    );
    h.case(
        "iface/MD3-01-override: an override with another result",
        || {
            let lib = "public class Animal { public describe(): string { return \"animal\"; } }
public function show(a: &Animal): void { console.log(a.describe()); }\n";
            let mid = "import { Animal } from \"./lib\";
public class Dog extends Animal { public override describe(): string { return \"dog\"; } }\n";
            let main = "import { show } from \"./lib\";\nimport { Dog } from \"./mid\";\nconst d = new Dog();\nshow(&d);\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("dog\n");
            p.forge(
                "mid",
                &[
                    ("override describe(): string", "override describe(): i64"),
                    ("_0 = const \"dog\": string;", "_0 = const 7: i64;"),
                ],
            );
            p.wrong("mid", "breaks a rule of the language");
        },
    );
    h.case(
        "iface/MD3-01-abstract: an object of an `abstract` class",
        || {
            let lib = "public abstract class Shape { public n: i64 = 1; }\npublic class Round { public n: i64 = 1; }\n";
            let mid = "import { Round, Shape } from \"./lib\";
public function make(): i64 { const r = new Round(); return r.n; }
public function side(s: &Shape): i64 { return s.n; }\n";
            let main = "import { make } from \"./mid\";\nconsole.log(make());\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("1\n");
            p.forge(
                "mid",
                &[
                    ("_1: \"./lib\"::Round;", "_1: \"./lib\"::Shape;"),
                    ("_2: *\"./lib\"::Round temp;", "_2: *\"./lib\"::Shape temp;"),
                    ("named_fill \"./lib\"::Round", "named_fill \"./lib\"::Shape"),
                ],
            );
            p.wrong("mid", "makes a `Shape`, which is `abstract`, in `make`");
        },
    );
    h.case("iface/MD3-01-position: an array of references", || {
        let lib = "public function f(x: i64): void { let v: i64[] = []; v.push(x); }\n";
        let p = Project::of(&[
            ("lib.en", lib),
            ("main.en", "import * as lib from \"./lib\";\n"),
        ]);
        p.share("lib");
        p.forge(
            "lib",
            &[
                ("fn ::f {\n  let _1: i64;", "fn ::f {\n  let _1: &i64;"),
                ("let mut _2: i64[];", "let mut _2: (&i64)[];"),
                ("f(x: i64)", "f(x: &i64)"),
                ("AllocArray<i64>", "AllocArray<&i64>"),
                ("Array<i64>::push", "Array<&i64>::push"),
                ("_4: &i64[] temp", "_4: &(&i64)[] temp"),
            ],
        );
        p.wrong("lib", "");
    });
    h.case(
        "iface/MD3-01-named: a named form that leaves out a field its module can't see",
        || {
            let lib = "public class Pair { public a: i64; private b: i64 = 2; public sum(): i64 { return this.a + this.b; } }\n";
            let mid = "import { Pair } from \"./lib\";\npublic function make(): Pair { return new Pair { a: 1 }; }\n";
            let main = "import { make } from \"./mid\";\nconsole.log(make().sum());\n";
            let p = Project::of(&[("lib.en", lib), ("mid.en", mid), ("main.en", main)]);
            p.share("mid");
            p.prints("3\n");
            assert!(!p.read("mid.eni").contains(").b"), "the default is `lib`'s");
        },
    );
    h.case(
        "iface/MD3-02-guards: every check that a safe program relies on must be there",
        || {
            let main = "import { at, make, size } from \"./lib\";
const xs: i64[] = [4, 5];
console.log(at(&xs, 1), size(), make());
";
            let p = Project::of(&[("lib.en", GUARDED), ("main.en", main)]);
            p.share("lib");
            // `at` has its check, and `size` asks for a size outside `unsafe`.
            p.prints("5 8 0\n");
            let shared = p.read("lib.eni");
            let forgeries: &[(&str, &[(&str, &str)])] = &[
                ("in `at`", &[("    check_bounds(copy _3, copy _4);\n", "")]),
                ("in `first`", &[("    check_tag(*_1, Present);\n", "")]),
                ("in `put`", &[("    check_class(*_1, assign, ref);\n", "")]),
                (
                    "in `part`",
                    &[("SliceFromRaw<u8>(copy _1, copy _2) @ r0;", "SliceFromRaw<u8>(copy _1, copy _2);")],
                ),
                (
                    "in `lone`",
                    &[("_0 = ::Lone::get(move _2)", "_0 = virtual ::Lone::get [copy _2](move _2)")],
                ),
                (
                    "in `make`",
                    &[("    _2 = &_1 [auto-borrow];\n    _3 = ::Lone::#ctor", "    set_table(_1, ::Lone);\n    _2 = &_1 [auto-borrow];\n    _3 = ::Lone::#ctor")],
                ),
            ];
            for (function, edits) in forgeries {
                p.write("lib.eni", &shared);
                p.forge("lib", edits);
                p.wrong("lib", "");
                let shown = p.enrang("check").stderr;
                assert!(shown.contains(function), "{function}: {shown}");
            }
        },
    );
}

/// Code that no source has. The rules it breaks one by one are the pipeline suite's
/// (`forged.rs`).
fn undefined(h: &mut Harness) {
    let main = "import * as lib from \"./lib\";\nconsole.log(lib.f(1));\n";
    let whole = "public function f(x: i64): i64 { return x; }\n";
    h.case(
        "iface/forged code: nested so deeply that reading it would run out of stack",
        move || {
            let p = Project::of(&[("lib.en", whole), ("main.en", main)]);
            p.share("lib");
            let shared = p.read("lib.eni");
            for deep in [
                format!(
                    "  let _2: i64{};\n  bb0: {{\n    return;\n  }}\n",
                    "[]".repeat(100_000)
                ),
                format!(
                    "  bb0: {{\n    _0 = copy {}_1;\n    return;\n  }}\n",
                    "*".repeat(100_000)
                ),
            ] {
                p.write("lib.eni", &shared);
                p.recode("lib", "::f", &format!("  let _1: i64; // x\n{deep}"));
                p.wrong(
                    "lib",
                    "holds code that can't be read: this is nested too deeply",
                );
            }
        },
    );
    h.case(
        "iface/forged code: what a message quotes of it is short",
        move || {
            let p = Project::of(&[("lib.en", whole), ("main.en", main)]);
            p.share("lib");
            let long = "x".repeat(100_000);
            p.forge(
                "lib",
                &[("_0 = copy _1;", &format!("_0 = ::{long}(copy _1);"))],
            );
            let shown = p.enrang("check").stderr;
            assert!(shown.contains("error[EN0316]"), "{shown}");
            assert!(shown.len() < 2000, "{} bytes", shown.len());
        },
    );
}

/// What a file holds, where one is looked for, and what can't be read as one.
fn files(h: &mut Harness) {
    const CRC: &str = "public function crc(xs: &Slice<u8>): u32 {
  let sum: u32 = 0;
  for (const x of xs) { sum = sum * 31 % 65521 + (*x as u32); }
  return sum;
}
";
    h.case(
        "iface/MD3-06-modes: one file serves `check`, `run` and `test`",
        || {
            let main = "import { crc } from \"./crc\";
public function twice(): u32 { return crc(&[1, 2]) * 2; }\n";
            let start = "import { crc } from \"./crc\";\nconst xs: u8[] = [1, 2];\nconsole.log(crc(&xs));\n";
            let p = Project::of(&[("crc.en", CRC), ("main.en", start), ("sums.en", main)]);
            p.write(
                "sums.test.en",
                "test(\"twice\", () => { expect(twice()).toBe(66); });\n",
            );
            p.share("crc");
            p.passes();
            p.prints("33\n");
            let ran = p.enrang("test sums.test.en");
            assert_eq!(ran.code, 0, "{}{}", ran.stdout, ran.stderr);
            assert!(ran.stdout.contains("1 passed"), "{}", ran.stdout);
        },
    );
    h.case(
        "iface/MD3-06-same-bytes: a file does not depend on the level or on how floats are done",
        || {
            let main = "import * as crc from \"./crc\";\nimport * as half from \"./half\";\n";
            let half = "public function half(x: f64): f64 { return x / 2.0; }\n";
            let p = Project::of(&[("crc.en", CRC), ("half.en", half), ("main.en", main)]);
            let files = |args: &str| {
                let ran = p.enrang(&format!("check --target=i386-linux {args}"));
                assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
                ["crc", "half"].map(|m| p.read(&format!("{DIR}/{m}.eni")))
            };
            assert_eq!(files("--cpu=i386"), files("--cpu=sse2 --float=sse2"));
        },
    );
    h.case(
        "iface/MD3-06-cpu: the code of a module with no source is held to the level of the program",
        || {
            // Checked at a higher level, at which it passes, and shared.
            let shared = |lib: &str| {
                let main = "import { crc } from \"./lib\";\nconsole.log(crc(&[1, 2]));\n";
                let p = Project::of(&[("lib.en", lib), ("main.en", main)]);
                let ran = p.enrang("check --target=i386-linux --cpu=i586");
                assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
                p.write("lib.eni", &p.read(&format!("{DIR}/lib.eni")));
                fs::remove_file(p.0.join("lib.en")).expect("its source");
                p
            };
            let floor = shared(CRC).enrang("check --target=i386-linux --cpu=i386");
            assert_eq!((floor.code, floor.stderr.as_str()), (0, ""));
            let leaf = "public function leaf(): void {
  unsafe { asm(`cpuid`, { in: { eax: 0 }, clobbers: [\"eax\", \"ebx\", \"ecx\", \"edx\"] }); }
}
";
            let above = shared(&format!("{leaf}{CRC}"));
            for command in ["check", "build"] {
                let args = format!("{command} --target=i386-linux --cpu=i386");
                let ran = above.enrang(&args);
                assert_eq!(ran.code, 1);
                let wanted = [
                    "error[EN0901]: `cpuid` needs CPU feature `cpuid`, which target level `i386` does not have\n --> lib.en:2:16\n",
                    "= note: `lib.eni`: this module has no source\nhelp: build for a higher level: `--cpu=i586`\n  = explain",
                ];
                for part in wanted {
                    assert!(ran.stderr.contains(part), "{args}: {}", ran.stderr);
                }
            }
            let passes = above.enrang("check --target=i386-linux --cpu=i586");
            assert_eq!((passes.code, passes.stderr.as_str()), (0, ""));
        },
    );
    h.case(
        "iface/a file is for one target, and the VM's layouts are for their native twins",
        || {
            let main = "import { crc } from \"./crc\";\nconst xs: u8[] = [1, 2];\nconsole.log(crc(&xs));\n";
            let p = Project::of(&[("crc.en", CRC), ("main.en", main)]);
            let ran = p.enrang("check --target=i386-linux");
            assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
            let file = p.read(&format!("{DIR}/crc.eni"));
            p.write("crc.eni", &file);
            fs::remove_file(p.0.join("crc.en")).expect("its source");
            let ran = p.enrang("run --vm --layout=vm32 main.en");
            assert_eq!((ran.stdout.as_str(), ran.code), ("33\n", 0), "{}", ran.stderr);
            let ran = p.enrang("run --vm --layout=vm64 main.en");
            assert_eq!(ran.code, 1);
            let why = "= note: it was made for the target `i386-linux`, and this program is for `x86_64-linux`";
            assert!(ran.stderr.contains(why), "{}", ran.stderr);
        },
    );
    h.case(
        "iface/an import finds the source, then the interface file, then the folder",
        || {
            let says = |n: u32| format!("public function say(): i64 {{ return {n}; }}\n");
            let main = "import { say } from \"./lib\";\nconsole.log(say());\n";
            let p = Project::of(&[("lib.en", &says(1)), ("main.en", main)]);
            p.share("lib");
            p.prints("1\n");
            p.write("lib.en", &says(2));
            p.prints("2\n");
            fs::remove_file(p.0.join("lib.en")).expect("its source");
            p.write("lib/a.en", "public function other(): i64 { return 3; }\n");
            p.prints("1\n");
            fs::remove_file(p.0.join("lib.eni")).expect("its file");
            p.write(
                "main.en",
                "import * as lib from \"./lib\";\nconsole.log(lib.a.other());\n",
            );
            p.prints("3\n");
        },
    );
    h.case(
        "iface/a file and the files it imports work in any folder of any project",
        || {
            let words = "import { twice } from \"./sums\";\npublic function four(): i64 { return twice(2); }\n";
            let sums = "public function twice(n: i64): i64 { return n * 2; }\n";
            let main = "import { four } from \"./words\";\nconsole.log(four());\n";
            let from = Project::of(&[("words.en", words), ("sums.en", sums), ("main.en", main)]);
            let there = main.replace("./words", "./vendor/deep/words");
            let to = Project::of(&[("main.en", &there)]);
            for module in ["words", "sums"] {
                to.write(&format!("vendor/deep/{module}.eni"), &from.written(module));
            }
            let ran = to.enrang("run --vm main.en");
            assert_eq!((ran.stdout.as_str(), ran.code), ("4\n", 0), "{}", ran.stderr);
            // The files `check` writes for modules with no source are the same files.
            for module in ["words", "sums"] {
                assert_eq!(to.written(&format!("vendor/deep/{module}")), from.written(module));
            }
        },
    );
    h.case("iface/what can't be read says why", || {
        let main = "import * as lib from \"./lib\";\n";
        let p = Project::of(&[("lib.en", GROW), ("main.en", main)]);
        p.share("lib");
        let shared = p.read("lib.eni");
        let compiler = shared.lines().nth(1).expect("the compiler").to_owned();
        let cases = [
            (String::new(), "it is no interface file"),
            ("public function f(): void {}\n".to_owned(), "it is no interface file"),
            (shared.replacen("interface 2", "interface 9", 1), "it is in the format `enrang-interface 9`, and this compiler reads `enrang-interface 2`"),
            (shared[..shared.len() / 2].to_owned(), "it is damaged: its contents don't match its `content` line"),
            (shared.replacen("push", "pull", 1), "it is damaged: its contents don't match its `content` line"),
            (shared.replacen(&compiler, "compiler enrang 0.0.1 00", 1), "it is damaged"),
        ];
        for (text, why) in cases {
            p.write("lib.eni", &text);
            p.out_of_date("lib", why);
        }
        // Made whole by another compiler.
        let (mut file, _) = FileText::parse(&shared).expect("`check` wrote it");
        file.compiler = "enrang 0.0.1 00".to_owned();
        p.write("lib.eni", &file.render());
        p.out_of_date("lib", "it was made by another compiler, `enrang 0.0.1 00`, and this one is `enrang ");
    });
    h.case(
        "iface/the file that is missing or can't be read is the one named",
        || {
            let words = "import { twice } from \"./deep/sums\";\npublic function four(): i64 { return twice(2); }\n";
            let sums = "public function twice(n: i64): i64 { return n * 2; }\n";
            let main = "import { four } from \"./words\";\nconsole.log(four());\n";
            let p = Project::of(&[
                ("words.en", words),
                ("deep/sums.en", sums),
                ("main.en", main),
            ]);
            p.share("words");
            p.share("deep/sums");
            p.prints("4\n");
            let shared = p.read("deep/sums.eni");
            p.write("deep/sums.eni", &shared.replacen("twice", "thrice", 1));
            p.out_of_date("deep/sums", "it is damaged");
            fs::remove_file(p.0.join("deep/sums.eni")).expect("its file");
            p.refused(&[
                "error[EN0305]: import path not found: `./deep/sums`, which `words.eni` needs",
                " --> main.en:1:22",
                "its interface file `./deep/sums.eni`, or its source `./deep/sums.en`",
            ]);
            p.write("deep/sums.en", sums);
            p.prints("4\n");
        },
    );
    h.case(
        "iface/a file with the line ends of another system is the same file",
        || {
            let p = Project::of(&[
                ("lib.en", "public function three(): i64 { return 3; }\n"),
                (
                    "main.en",
                    "import { three } from \"./lib\";\nconsole.log(three());\n",
                ),
            ]);
            p.share("lib");
            p.write("lib.eni", &p.read("lib.eni").replace('\n', "\r\n"));
            p.prints("3\n");
        },
    );
    #[cfg(unix)]
    h.case(
        "iface/a file that exists and can't be read stops the check",
        || {
            use std::os::unix::fs::PermissionsExt;
            let says = "public function three(): i64 { return 3; }\n";
            let main = "import { three } from \"./lib\";\nconsole.log(three());\n";
            let p = Project::of(&[("lib.en", says), ("lib.test.en", ""), ("main.en", main)]);
            p.share("lib");
            p.write("lib.en", says);
            let mode = |name: &str, mode: u32| {
                let mode = fs::Permissions::from_mode(mode);
                fs::set_permissions(p.0.join(name), mode).expect("a mode");
            };
            mode("lib.en", 0);
            if fs::read(p.0.join("lib.en")).is_ok() {
                // The superuser reads anything.
                return;
            }
            // Never the next one in its place.
            for name in ["lib.en", "lib.eni"] {
                mode(name, 0);
                let ran = finished(Command::new(CLI).arg("check").current_dir(p.0.path()));
                let why = format!("error[EN1305]: cannot read `{name}`: permission denied\n");
                assert_eq!((ran.code, ran.stdout.as_str()), (2, ""));
                assert!(ran.stderr.starts_with(&why), "{}", ran.stderr);
                mode(name, 0o644);
                fs::remove_file(p.0.join(name)).expect("the file");
            }
        },
    );
    h.case(
        "iface/a module's tests run beside its interface file, which they don't change",
        || {
            let lib = "public function go(): i64 { return twice(4); }
private function twice(x: i64): i64 { return x * 2; }\n";
            let tests = "private function twice(x: string): string { return x + x; }
test(\"go\", () => { expect(go()).toBe(8); });
test(\"twice\", () => { expect(twice(\"a\")).toBe(\"aa\"); });\n";
            let main = "import { go } from \"./lib\";\nconsole.log(go());\n";
            let p = Project::of(&[("lib.en", lib), ("main.en", main)]);
            let alone = p.written("lib");
            p.write("lib.test.en", tests);
            assert_eq!(p.written("lib"), alone);
            p.share("lib");
            for args in ["test", "test lib.test.en"] {
                let ran = p.enrang(args);
                assert_eq!(ran.code, 0, "{}{}", ran.stdout, ran.stderr);
                assert!(ran.stdout.contains("2 passed"), "{}", ran.stdout);
            }
            p.prints("8\n");
        },
    );
    h.case(
        "iface/a leak of a module with no source that forgets a value is no bug of the compiler",
        || {
            let lib = "import { mem } from \"core\";
public function lose(s: string): void { mem.forget(s); }\n";
            let p = Project::of(&[
                ("lib.en", lib),
                ("main.en", "import * as lib from \"./lib\";\n"),
            ]);
            p.write(
                "lib.test.en",
                "test(\"lost\", () => { lose(\"a\".toString()); });\n",
            );
            p.share("lib");
            let shown = p.enrang("test").stdout;
            assert!(shown.contains("fail[T0003]"), "{shown}");
            assert!(!shown.contains("bug in the compiler"), "{shown}");
        },
    );
    h.case(
        "iface/every file that is wrong is reported, beside the errors of the program",
        || {
            let one = "public function one(a: i64): i64 { return a + 1; }\n";
            let two = "public function some<T>(): i64 { return 2; }
public function two(): i64 { return some<i64>(); }\n";
            let main = "import { one } from \"./one\";\nimport { two } from \"./two\";
console.log(one(two()));\n";
            let p = Project::of(&[("one.en", one), ("two.en", two), ("main.en", main)]);
            p.share("one");
            p.share("two");
            p.prints("3\n");
            p.forge("one", &[("const 1: i64", "const nan(1): i64")]);
            p.forge("two", &[("::some<i64>()", "::some<&i64>()")]);
            p.write(
                "main.en",
                &format!("{main}const text: string = one(two());\n"),
            );
            // What a module declares comes before what its code does with it.
            p.forge("one", &[("one(a: i64)", "one(a: Missing)")]);
            let ran = p.enrang("check");
            for said in [
                "error[EN0316]: the interface file of `one.en` breaks a rule of the language: cannot find type `Missing`",
                "error[EN0316]: the interface file of `two.en` breaks a rule of the language: `T` can't stand for `&i64`",
                "error[EN0401]",
                "3 previous errors",
            ] {
                assert!(ran.stderr.contains(said), "no {said:?} in\n{}", ran.stderr);
            }
        },
    );
    h.case(
        "iface/a warning is of no matter to a module with no source, whose own are not shown",
        || {
            let lib = "public const HALF: i64 = 7 / 2;
public function more(a: i64): i64 { return a + HALF; }\n";
            let main = "import { more } from \"./lib\";\nconsole.log(more(1), 9 / 2);\n";
            let p = Project::of(&[("lib.en", lib), ("main.en", main)]);
            for own in [1, 0] {
                let ran = p.enrang("run --vm main.en");
                assert_eq!(
                    (ran.stdout.as_str(), ran.code),
                    ("4 4\n", 0),
                    "{}",
                    ran.stderr
                );
                let shown = |at: &str| ran.stderr.matches(at).count();
                assert_eq!((shown("warning["), shown("main.en:2:")), (1 + own, 1));
                if own == 1 {
                    assert_eq!(p.enrang("check").code, 0);
                    p.write("lib.eni", &p.read(&format!("{DIR}/lib.eni")));
                    fs::remove_file(p.0.join("lib.en")).expect("its source");
                }
            }
        },
    );
    h.case(
        "iface/the errors of a test survive the interface file of its module",
        || {
            let main = "import * as crc from \"./crc\";\n";
            let p = Project::of(&[("crc.en", CRC), ("main.en", main)]);
            p.passes();
            p.write(
                "crc.test.en",
                "test(\"sums\", () => { expect(crc(1)).toBe(1); });\n",
            );
            for _ in 0..2 {
                p.refused(&["error[EN0401]", "crc.test.en:1:"]);
            }
        },
    );
    h.case(
        "iface/a file that can't be written is a warning, since the program passed",
        || {
            let p = Project::of(&[
                ("crc.en", CRC),
                ("main.en", "import * as crc from \"./crc\";\n"),
            ]);
            // Where the folder of the files would be.
            p.write("out", "a file\n");
            let ran = p.enrang("check");
            assert_eq!(ran.code, 0, "{}", ran.stderr);
            assert!(ran.stderr.starts_with("warning: "), "{}", ran.stderr);
        },
    );
}
