//! Reading interface files (ARCHITECTURE 6.8; TESTING 18), over every accepted program
//! of the corpus and the fixtures, cut into modules ([`Cut`]).
//!
//! - **Honest files.** With a module's source gone and the file `check` wrote for it in
//!   its place, the program compiles, prints and ends as it did, with the borrow oracle on.
//!   So no rule asked of stored code refuses code this compiler builds, and phase 2
//!   finds in compiled code what it finds in source: a file whose contracts and facts
//!   come out otherwise, or whose text would be written differently, is EN0316.
//! - **Refused files.** The code of a program that phase 3 refuses, stored as no `check`
//!   would store it, is refused with the same codes on the same lines. So a module
//!   checked against an import's new contracts is held to every rule its source was.
//! - **Damaged files.** The compiled code is changed at random, with the file's hashes
//!   made to match, as only a tool would. The file is EN0315 or EN0316, or the program
//!   it makes does nothing that isn't defined: it ends, or stops where it reaches what
//!   its checks said no path reaches, which every backend traps. The compiler never
//!   fails on it.
//!
//! The rules one by one are `enrang-suite`'s (`meta/iface.rs`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;
use std::sync::OnceLock;

use enrang_base::Span;
use enrang_diag::{Code, Phase, Severity};
use enrang_driver::interface::{DIR, FileText};
use enrang_driver::{CheckOptions, Session, check_types_with, check_with, run_phase3};
use enrang_syntax::ParseMode;
use enrang_syntax::ast::{ItemKind, Visibility};
use enrang_testkit::{
    Harness, Rng, TempDir, Xoshiro256, catch_panic, corpus_programs, rng_for, scaled,
    workspace_root,
};

use crate::mutants::Host;
use crate::soundness::{Judged, judge};
use crate::support::target;

/// A module of a program: `lib`, its source, and the interface file `check` writes.
#[derive(Clone)]
struct Module {
    name: &'static str,
    source: String,
    stored: String,
}

/// A program cut into modules: `main.en`, with the files that it already imported, and
/// the others.
#[derive(Clone)]
struct Pair {
    main: Host,
    modules: Vec<Module>,
}

/// How a program is cut.
#[derive(Copy, Clone, Debug)]
enum Cut {
    /// `lib.en`, its declarations, all `public`, and `main.en`, its statements.
    Declarations,
    /// `lib.en`, the whole program, its statements in a function that `main.en` calls.
    Whole,
    /// `defs.en`, its declarations, all `public`, `mid.en`, its statements in a
    /// function, and `main.en`, which calls that.
    Three,
}

/// What a program is made of, as written.
struct Parts {
    header: String,
    imports: String,
    /// Each declaration with its name, and the same one `public`.
    items: Vec<(Option<String>, String, String)>,
    stmts: String,
}

/// The parts of `host`; `None` when it does not parse, or is empty.
fn parts(host: &Host) -> Option<Parts> {
    let mut session = Session::new();
    let file = session.add_source("main.en".into(), host.text.as_bytes());
    let ast = session.parse(file, ParseMode::Build);
    if session.dcx.has_errors() || ast.items.is_empty() && ast.stmts.is_empty() {
        return None;
    }
    let text = |span| session.map.text(span);
    let lines = |spans: Vec<Span>| -> String {
        let lines = spans.into_iter().map(|s| format!("{}\n", text(s)));
        lines.collect()
    };
    let header = host.text.lines().filter(|l| l.starts_with("//!"));
    let mut items = Vec::new();
    for item in &ast.items {
        let name = match &item.kind {
            ItemKind::Function(d) => Some(d.name),
            ItemKind::Class(d) => Some(d.name),
            ItemKind::Enum(d) => Some(d.name),
            ItemKind::Interface(d) => Some(d.name),
            ItemKind::TypeAlias(d) => Some(d.name),
            ItemKind::TopConst(d) => Some(d.name),
            ItemKind::UnsafeLet(d) => Some(d.name),
            ItemKind::DeclareFn(d) => Some(d.name),
            _ => None,
        };
        let whole = text(item.span);
        let marks = item.decorators.last().map_or(0, |d| {
            let end = whole.find(text(d.span)).map(|at| at + text(d.span).len());
            end.unwrap_or(0)
        });
        let (before, rest) = whole.split_at(marks);
        let public = match item.visibility {
            Some(Visibility::Private) => {
                format!("{before}{}\n", rest.replacen("private", "public", 1))
            }
            _ => format!("{whole}\n"),
        };
        let name = name.map(|n| n.name.to_string());
        items.push((name, format!("{whole}\n"), public));
    }
    Some(Parts {
        header: header.map(|l| format!("{l}\n")).collect(),
        imports: lines(ast.imports.iter().map(|i| i.span).collect()),
        items,
        stmts: lines(ast.stmts.iter().map(|s| s.span).collect()),
    })
}

/// The source of `host` cut as `how`: `main.en`, then each module by name. `ret` is
/// what a function with the program's statements returns.
fn cut(host: &Host, how: Cut, ret: &str) -> Option<(String, Vec<(&'static str, String)>)> {
    let Parts {
        header,
        imports,
        items,
        stmts,
    } = parts(host)?;
    let public: String = items.iter().map(|i| i.2.as_str()).collect();
    let written: String = items.iter().map(|i| i.1.as_str()).collect();
    let names: Vec<&str> = items.iter().filter_map(|i| i.0.as_deref()).collect();
    let bring = |from: &str| format!("import {{ {} }} from \"./{from}\";\n", names.join(", "));
    let start = format!("public function start(): {ret} {{\n{stmts}}}\n");
    let calls = |from: &str| {
        let run = if ret == "void" {
            "start();"
        } else {
            "start()?;"
        };
        format!("{header}import {{ start }} from \"./{from}\";\n{run}\n")
    };
    if stmts.is_empty() {
        let load = "import * as lib from \"./lib\";\nconsole.log(\"loaded\");\n";
        let main = format!("{header}{imports}{load}");
        return matches!(how, Cut::Declarations)
            .then(|| (main, vec![("lib", format!("{imports}{public}"))]));
    }
    if items.is_empty() && !matches!(how, Cut::Whole) {
        return None;
    }
    Some(match how {
        Cut::Declarations => (
            format!("{header}{imports}{}{stmts}", bring("lib")),
            vec![("lib", format!("{imports}{public}"))],
        ),
        Cut::Whole => (
            calls("lib"),
            vec![("lib", format!("{imports}{start}{written}"))],
        ),
        Cut::Three => (
            calls("mid"),
            vec![
                ("defs", format!("{imports}{public}")),
                ("mid", format!("{imports}{}{start}", bring("defs"))),
            ],
        ),
    })
}

/// `host` cut as `how`, with the compiled form of each module, when `check` passes it.
fn pair(host: &Host, how: Cut) -> Option<Pair> {
    let on_vm64 = |t: &str| t.starts_with("x86_64") && t.ends_with("linux");
    if host.library || !host.target.as_deref().is_none_or(on_vm64) {
        return None;
    }
    // Statements that end with `?` can stand only in a function that returns a `Result`.
    ["void", "Result<void>"]
        .into_iter()
        .find_map(|ret| checked(host, cut(host, how, ret)?))
}

/// The program of `main` and `modules`, when `check` passes it.
fn checked(host: &Host, (main, modules): (String, Vec<(&'static str, String)>)) -> Option<Pair> {
    let dir = TempDir::new("stored");
    dir.write("main.en", &main);
    for (name, source) in &modules {
        dir.write(&format!("{name}.en"), source);
    }
    for (name, text) in &host.imports {
        dir.write(name, text);
    }
    let options = CheckOptions {
        project: Some(dir.path().to_path_buf()),
        ..CheckOptions::default()
    };
    let entry = Path::new("main.en");
    let mut session = Session::new();
    check_with(&mut session, dir.path(), entry, target("vm64"), &options).ok()?;
    let interfaces = dir.path().join(DIR);
    let modules = modules.into_iter().map(|(name, source)| {
        let stored = std::fs::read_to_string(interfaces.join(format!("{name}.eni"))).ok()?;
        Some(Module {
            name,
            source,
            stored,
        })
    });
    let modules = modules.collect::<Option<Vec<Module>>>()?;
    let main = Host {
        file: "main.en".to_owned(),
        text: main,
        ..host.clone()
    };
    Some(Pair { main, modules })
}

/// How the program ends with the modules `shared` names compiled and the others in
/// source.
fn ends(pair: &Pair, shared: &[&str]) -> Result<Option<Judged>, String> {
    let mut main = pair.main.clone();
    for m in &pair.modules {
        main.imports.push(match shared.contains(&m.name) {
            true => (format!("{}.eni", m.name), m.stored.clone()),
            false => (format!("{}.en", m.name), m.source.clone()),
        });
    }
    judge(&main, &["vm64"], false)
}

/// Every accepted program, by its path from the root.
fn programs() -> &'static [String] {
    static FOUND: OnceLock<Vec<String>> = OnceLock::new();
    FOUND.get_or_init(|| {
        let root = workspace_root();
        let relative = |p: &Path| {
            let p = p.strip_prefix(&root).expect("under it");
            p.to_string_lossy().replace('\\', "/")
        };
        let mut found: BTreeSet<String> =
            corpus_programs(&root).iter().map(|p| relative(p)).collect();
        for dir in std::fs::read_dir(root.join("tests/compile")).expect("the fixtures") {
            let dir = dir.expect("an entry").path();
            found.extend(crate::soundness::passing(&dir));
        }
        found
            .into_iter()
            .filter(|p| !p.ends_with(".test.en"))
            .collect()
    })
}

/// The cases the programs are shared between, so that the threads share the work.
const PARTS: usize = 24;

fn part_of(part: usize) -> impl Iterator<Item = Host> {
    let programs = programs().iter().skip(part).step_by(PARTS);
    programs
        .map(|path| Host::disk(path))
        .filter(|h| h.broken.is_none())
}

/// Why the program `pair` is another with its last module compiled, and with each of
/// them so.
fn differs(pair: &Pair) -> Option<String> {
    let source = ends(pair, &[]);
    let names: Vec<&str> = pair.modules.iter().map(|m| m.name).collect();
    let last = &names[names.len() - 1..];
    let mut shares = vec![last];
    if names.len() > 1 {
        shares.push(&names);
    }
    shares.into_iter().find_map(|shared| {
        let stored = ends(pair, shared);
        (source != stored).then(|| {
            let name = &pair.main.name;
            format!("{name}:\nwith its source {source:#?}\nwithout that of {shared:?} {stored:#?}")
        })
    })
}

/// A line of code with one thing in it changed, or `None` when it has none.
fn reworded(line: &str, others: &[&str], rng: &mut Xoshiro256) -> Option<String> {
    // The words of a line are what stands between its punctuation.
    let is_word = |c: char| c.is_alphanumeric() || "_#@$".contains(c);
    let words = |line: &str| -> Vec<(usize, String)> {
        let mut out: Vec<(usize, String)> = Vec::new();
        for (at, c) in line.char_indices().filter(|&(_, c)| is_word(c)) {
            match out.last_mut() {
                Some((start, word)) if *start + word.len() == at => word.push(c),
                _ => out.push((at, c.to_string())),
            }
        }
        out
    };
    // A word is changed for one of its kind: a local for a local, a block for a block.
    let kind = |w: &str| match w.as_bytes() {
        [b'_', b'0'..=b'9', ..] => 0,
        [b'b', b'b', b'0'..=b'9', ..] => 1,
        [b'0'..=b'9', ..] => 2,
        _ if matches!(w, "copy" | "move") => 3,
        _ => 4,
    };
    let own = words(line);
    let (at, word) = own.get(rng.below(own.len().max(1) as u64) as usize)?;
    let mut choices: Vec<String> = (others.iter())
        .flat_map(|l| words(l))
        .map(|(_, w)| w)
        .chain(["copy", "move"].map(str::to_owned))
        .filter(|w| kind(w) == kind(word) && w != word)
        .collect();
    choices.sort();
    choices.dedup();
    let choice = choices.get(rng.below(choices.len().max(1) as u64) as usize)?;
    Some(format!(
        "{}{choice}{}",
        &line[..*at],
        &line[at + word.len()..]
    ))
}

/// The file `text` with a line of its compiled code changed, and what was: a word for
/// another of the function, a line for another, or two lines in each other's place.
fn damaged(text: &str, rng: &mut Xoshiro256) -> Option<(String, String)> {
    let (mut file, _) = FileText::parse(text).expect("the compiler wrote it");
    let mut lines: Vec<String> = file.bodies.lines().map(str::to_owned).collect();
    let inner = |l: &String| l.starts_with("  ") && !l.ends_with(": {") && l != "  }";
    let inside: Vec<usize> = (0..lines.len()).filter(|&i| inner(&lines[i])).collect();
    if inside.is_empty() {
        return None;
    }
    let at = inside[rng.below(inside.len() as u64) as usize];
    let start = (0..at).rev().find(|&i| lines[i].starts_with("fn "))?;
    let end = (at..lines.len()).find(|&i| lines[i] == "}")?;
    let fellows: Vec<usize> = inside
        .into_iter()
        .filter(|i| (start..end).contains(i))
        .collect();
    let other = fellows[rng.below(fellows.len() as u64) as usize];
    let was = lines[at].clone();
    let what = match rng.below(4) {
        0 => {
            lines[at] = lines[other].clone();
            format!("`{}` for `{}`", lines[at].trim(), was.trim())
        }
        1 => {
            lines.swap(at, other);
            format!("`{}` and `{}` swapped", lines[at].trim(), was.trim())
        }
        _ => {
            let around: Vec<&str> = fellows.iter().map(|&i| lines[i].as_str()).collect();
            let new = reworded(&was, &around, rng)?;
            let what = format!("`{}` for `{}`", new.trim(), was.trim());
            lines[at] = new;
            what
        }
    };
    if lines[at] == was {
        return None;
    }
    let name = lines[start].clone();
    file.bodies = lines.iter().map(|l| format!("{l}\n")).collect();
    Some((file.render(), format!("{what} in `{name}`")))
}

/// How a damaged program may end: with values it never dropped, in a loop with no end,
/// in a branch that no value takes, or with what no backend builds yet.
const HARMLESS: [&str; 5] = [
    "it leaked",
    "out of fuel",
    "reached what no path reaches",
    "a value in another case than its type says",
    "not supported yet",
];

/// Why a program with a damaged module is wrong: it runs into a fault the checks were
/// to rule out, or the compiler fails.
fn harm(pair: &Pair, file: &str) -> Option<String> {
    let mut result = None;
    let mut changed = pair.clone();
    changed.modules[0].stored = file.to_owned();
    if let Some(panic) = catch_panic(|| result = Some(ends(&changed, &["lib"]))) {
        return Some(format!("the compiler panicked: {panic}"));
    }
    match result.expect("ran") {
        Ok(Some(Judged::Rejected(shown))) => {
            let mut codes = shown.lines().filter(|l| l.starts_with("error["));
            let own = ["error[EN0315]", "error[EN0316]"];
            codes
                .find(|l| !own.iter().any(|code| l.starts_with(code)))
                .map(|l| format!("it is reported as {l}"))
        }
        Ok(_) => None,
        Err(why) if HARMLESS.iter().any(|end| why.contains(end)) => None,
        // `unsafe` code may do anything.
        Err(_) if pair.modules[0].source.contains("unsafe") => None,
        Err(why) => Some(why),
    }
}

/// What phase 3 says of the module `lib`: each error's code, its message, and each of its
/// labels with its place in `lib.en`. A place in a declaration is one of the interface
/// file for a module without its source, and is left out for both.
type Said = Vec<Found>;
type Found = (Code, String, Vec<(String, Option<(u32, u32)>)>);

const OTHER: &str = "public function other(xs: &i64[]): void { }\n";

/// Phase 3's errors in `lib`, given as `lib.en` or `lib.eni`, and the interface file it
/// would have. `None` when phases 1 and 2 refuse the program.
fn said(host: &Host, file: (&str, &str), other: &str) -> Option<(Said, String)> {
    let dir = TempDir::new("refused");
    for (name, text) in &host.imports {
        dir.write(name, text);
    }
    dir.write("main.en", "import * as lib from \"./lib\";\n");
    dir.write("other.en", other);
    dir.write(file.0, file.1);
    let options = CheckOptions {
        project: Some(dir.path().to_path_buf()),
        ..CheckOptions::default()
    };
    let mut session = Session::new();
    let entry = Path::new("main.en");
    let typed = check_types_with(&mut session, dir.path(), entry, target("vm64"), &options);
    let typed = typed.ok()?;
    session.dcx.take();
    let done = run_phase3(&mut session, &typed).expect("the verifier passes it");
    let lib = typed
        .program
        .modules
        .iter()
        .map(|&m| typed.tcx.module(m).path);
    let lib = lib.into_iter().find(|p| p.as_str() == "lib")?;
    let mut found = Said::new();
    for d in session.dcx.take() {
        if d.severity != Severity::Error {
            continue;
        }
        let labels = std::iter::once(&d.primary).chain(&d.secondary);
        let labels = labels.map(|l| {
            let at = (!l.span.is_dummy()).then(|| session.map.loc(l.span.lo));
            let at = at.filter(|_| session.map.file_of(l.span.lo).path.ends_with("lib.en"));
            (l.text.clone(), at.map(|at| (at.line, at.col)))
        });
        found.push((d.code, d.message.clone(), labels.collect()));
    }
    // A declaration's place is before the code's or after it, so not in their order.
    found.sort_by_key(|(code, _, labels)| (*code, labels[0].1));
    let text = typed.interface(&done, lib)?;
    Some((found, text))
}

fn shown(said: &Said) -> String {
    let mut out = String::new();
    for (code, message, labels) in said {
        let _ = writeln!(out, "  {}: {message}", code.name());
        for (text, at) in labels {
            let at = at.map_or("in a declaration".to_owned(), |(l, c)| format!("{l}:{c}"));
            let _ = writeln!(out, "    {at}: {text}");
        }
    }
    out
}

/// Whether phase 3 finds in the compiled code of `host`'s declarations the errors it
/// finds in their source, or how they differ. `None` when it finds none in the source.
fn found_otherwise(host: &Host) -> Option<Result<(), String>> {
    let (_, modules) = cut(host, Cut::Declarations, "void")?;
    let lib = format!("import * as other from \"./other\";\n{}", modules[0].1);
    let (source, file) = said(host, ("lib.en", &lib), OTHER)?;
    if source.is_empty() {
        return None;
    }
    // Another contract, so the errors are the module's own and not the file's.
    let other = OTHER.replace("{ }", "{ xs.push(0); }");
    // Code that breaks a rule of stored code too is refused before phase 3.
    let (stored, _) = said(host, ("lib.eni", &file), &other)?;
    // A label is on the line it is on in the source: only the source has the text to
    // narrow it to a part of a statement. Where it is in a declaration, the source has
    // a line and the file has none.
    let line = |at: Option<(u32, u32)>| at.map(|at| at.0);
    let is = |a: &Found, b: &Found| {
        (a.0, a.2.len()) == (b.0, b.2.len())
            && (a.2.iter().zip(&b.2)).all(|(a, b)| b.1.is_none() || line(a.1) == line(b.1))
    };
    // Those with a place first: another may stand for any.
    let mut left: Vec<&Found> = source.iter().collect();
    let same = source.len() == stored.len()
        && stored.iter().rev().all(|b| {
            let at = left.iter().position(|a| is(a, b));
            at.map(|at| left.remove(at)).is_some()
        });
    // What a message would quote from the source, it leaves out.
    let shown_stored = shown(&stored);
    let mut quotes = shown_stored
        .lines()
        .flat_map(|l| l.split('`').skip(1).step_by(2));
    let same = same && !quotes.any(|q| q.trim().is_empty());
    Some(match same {
        true => Ok(()),
        false => Err(format!(
            "{}:\nwith its source:\n{}without:\n{}",
            host.name,
            shown(&source),
            shown_stored
        )),
    })
}

/// The programs with an anchored error of phase 3, by their paths from the root.
fn refused() -> Vec<String> {
    let root = workspace_root();
    let mut found = Vec::new();
    for code in Code::ALL.iter().filter(|c| c.phase() == Phase::Borrows) {
        let dir = root.join("tests/compile").join(code.name());
        for file in std::fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = file.path();
            let path = path.strip_prefix(&root).expect("under it");
            found.push(path.to_string_lossy().replace('\\', "/"));
        }
    }
    found.retain(|p| p.ends_with(".fail.en"));
    found.sort();
    found
}

pub fn register(h: &mut Harness) {
    for part in 0..PARTS {
        h.case(format!("stored/refused files: {part}"), move || {
            let mut wrong = Vec::new();
            let mut compared = 0;
            for path in refused().iter().skip(part).step_by(PARTS) {
                let host = Host::disk(path);
                match (host.broken.is_none())
                    .then(|| found_otherwise(&host))
                    .flatten()
                {
                    Some(Ok(())) => compared += 1,
                    Some(Err(why)) => wrong.push(why),
                    None => {}
                }
            }
            assert!(wrong.is_empty(), "{}", wrong.join("\n"));
            assert!(compared > 5, "only {compared} programs were compared");
        });
    }
    for part in 0..PARTS {
        h.case(format!("stored/honest files: {part}"), move || {
            let mut wrong = Vec::new();
            let (mut all, mut read) = ([0; 3], [0; 3]);
            for (i, host) in part_of(part).enumerate() {
                let declares = parts(&host).is_some_and(|p| !p.items.is_empty());
                for (k, how) in [Cut::Declarations, Cut::Whole, Cut::Three]
                    .into_iter()
                    .enumerate()
                {
                    // Each program's declarations apart, and one other way; one that
                    // declares nothing is cut one way only.
                    let skipped = match declares {
                        true => k > 0 && i % 2 == k % 2 && scaled(1) == 1,
                        false => !matches!(how, Cut::Whole),
                    };
                    if skipped {
                        continue;
                    }
                    all[k] += 1;
                    if let Some(pair) = pair(&host, how) {
                        read[k] += 1;
                        wrong.extend(differs(&pair).map(|why| format!("{how:?}: {why}")));
                    }
                }
            }
            assert!(wrong.is_empty(), "{}", wrong.join("\n"));
            // The others declare nothing, have no statements, or name what only a
            // program's own file may.
            for (read, all) in read.into_iter().zip(all) {
                assert!(read * 5 > all, "only {read} of {all} programs were cut");
            }
        });
    }
    for part in 0..PARTS {
        h.case(format!("stored/damaged files: {part}"), move || {
            let mut rng = rng_for(&format!("stored/damaged/{part}"));
            let mut wrong = Vec::new();
            for host in part_of(part).step_by(4) {
                let Some(pair) = pair(&host, Cut::Declarations) else {
                    continue;
                };
                for _ in 0..scaled(4) {
                    if let Some((file, what)) = damaged(&pair.modules[0].stored, &mut rng)
                        && let Some(harm) = harm(&pair, &file)
                    {
                        wrong.push(format!("{}: {what}: {harm}", host.name));
                    }
                }
            }
            assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        });
    }
}
