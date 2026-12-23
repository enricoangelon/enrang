//! The MIR text round trip of every body the pipeline builds (M3 plan f.4;
//! TESTING 23's M3 item "`.mir` module round trip"): for every input of
//! `no_panic` that passes phases 1 and 2, each user module's bodies, as mirbuild
//! built them and as drop elaboration rewrote them, print, parse back and print
//! the same text, `print_module(parse_module(print_module(b))) == print_module(b)`.
//!
//! The mir suite's hand-written modules round-trip what a person wrote; this
//! suite round-trips what the compiler writes, implicit parameters and the type
//! arguments of a member called through a bound included (A:562). The text names
//! an implicit parameter (D5) by the interface or object type it stands for, so a
//! body parsed back is not verified here: one that also holds that type itself
//! reads both as one. The form an interface file stores (M4, ARCHITECTURE 6.8) tells
//! them apart: every function's and arrow's built body reads back equal to the one it
//! was printed from, once the spans, which the file holds beside it, are set.

use std::path::Path;
use std::sync::Arc;

use enrang_base::BytePos;
use enrang_driver::{Session, check_types, library_phase3};
use enrang_hir::{BodyOwner as Parent, Tcx};
use enrang_mir::{
    Body, BodyOwner, canonicalize_projs, parse_module, parse_stored_bodies, print_module,
    print_stored_body,
};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, TempDir, catch_panic, line_diff};

use crate::no_panic::{Input, groups, runnable, through_phase3};

/// Why `bodies`, printed as `what`, does not round-trip; `None` when it does.
pub fn roundtrip_problem(tcx: &enrang_hir::Tcx, bodies: &[Body], what: &str) -> Option<String> {
    let text = print_module(tcx, bodies);
    let (tcx2, list) = match parse_module(&text) {
        Ok(parsed) => parsed,
        Err(e) => return Some(format!("{what}: does not parse: {e}\n{text}")),
    };
    let again = print_module(&tcx2, &list);
    if again == text {
        return None;
    }
    let line = again
        .lines()
        .zip(text.lines())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| again.lines().count().min(text.lines().count()));
    Some(format!(
        "{what}: differs at line {}: printed {:?}, printed again {:?}",
        line + 1,
        text.lines().nth(line),
        again.lines().nth(line)
    ))
}

/// Why `bodies`, all of one module, don't read back from their stored form as they are;
/// `None` when they do.
pub fn stored_problem(tcx: &mut Tcx, bodies: &[Body]) -> Option<String> {
    let stored = |b: &&Body| {
        matches!(
            b.owner,
            BodyOwner::Fn(_) | BodyOwner::Arrow(Parent::Fn(_), _)
        )
    };
    let bodies: Vec<&Body> = bodies.iter().filter(stored).collect();
    let module = match bodies.first()?.owner {
        BodyOwner::Fn(d) | BodyOwner::Arrow(Parent::Fn(d), _) => tcx.def(d).path.module,
        _ => return None,
    };
    let texts: Vec<String> = bodies.iter().map(|b| print_stored_body(tcx, b)).collect();
    let mut back = match parse_stored_bodies(tcx, module, &texts.concat(), BytePos(0)) {
        Ok(back) => back,
        Err(e) => return Some(format!("stored: does not parse: {e}\n{}", texts.concat())),
    };
    if back.len() != bodies.len() {
        return Some(format!("stored: {} of {} bodies", back.len(), bodies.len()));
    }
    for ((body, back), text) in bodies.into_iter().zip(&mut back).zip(&texts) {
        let mut body = body.clone();
        canonicalize_projs(&mut body);
        let spans: Vec<_> = body.spans_mut().into_iter().map(|s| *s).collect();
        let into = back.spans_mut();
        if into.len() != spans.len() {
            return Some(format!("stored: another number of spans in\n{text}"));
        }
        into.into_iter()
            .zip(spans)
            .for_each(|(to, from)| *to = from);
        if body != *back {
            let (was, is) = (format!("{body:#?}"), format!("{back:#?}"));
            return Some(format!("stored: {}\n{text}", line_diff(&was, &is)));
        }
    }
    None
}

/// A program with functions that are called what the text form calls its own, `intrinsic`
/// and `named_fill`. A module's text takes them for those; the stored form, which writes
/// `::intrinsic`, does not.
const NAMED_LIKE_THE_TEXT: &str = "corpus/programs/names-with-a-meaning.en";

/// How many modules of an input round-tripped, built and elaborated; `None` when
/// phases 1 and 2 reject it.
fn roundtrip_input(input: &Input) -> Result<Option<usize>, String> {
    let ran = through_phase3(input).map_err(|e| format!("{}: internal error: {e}", input.name))?;
    let Some((mut session, mut typed, out)) = ran else {
        return Ok(None);
    };
    let _ = std::mem::take(&mut session.dcx);
    let mut modules = 0;
    for (_, owners) in &out.modules {
        if owners.is_empty() {
            continue;
        }
        let built: Vec<Body> = owners.iter().map(|o| out.mir[o].clone()).collect();
        if let Some(problem) = stored_problem(&mut typed.tcx, &built) {
            return Err(format!("{}: {problem}", input.name));
        }
        modules += 1;
        if input.name == NAMED_LIKE_THE_TEXT {
            continue;
        }
        let tcx = &typed.tcx;
        let elaborated: Vec<Body> = owners
            .iter()
            .map(|o| enrang_borrowck::elaborate_drops(tcx, out.mir[o].clone(), &out.facts[o]))
            .collect();
        for (what, bodies) in [("built", &built), ("elaborated", &elaborated)] {
            if let Some(problem) = roundtrip_problem(tcx, bodies, what) {
                return Err(format!("{}: {problem}", input.name));
            }
        }
    }
    Ok(Some(modules))
}

/// Each library module's bodies on the row `target`, read back from their stored form:
/// they use every intrinsic, `unsafe` region and overload the language has. No library
/// module is ever stored; its code is the hardest there is.
fn library_reads_back(target: &str) -> Result<usize, String> {
    let dir = TempDir::new("stored-library");
    dir.write("main.en", "");
    let spec = Arc::new(resolve(target, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let typed = check_types(&mut session, dir.path(), Path::new("main.en"), spec);
    let mut typed = typed.map_err(|e| format!("{e:?}"))?;
    let out = library_phase3(&mut session, &typed).map_err(|e| e.0)?;
    let mut read = 0;
    for (_, owners) in &out.modules {
        let built: Vec<Body> = owners.iter().map(|o| out.mir[o].clone()).collect();
        if let Some(problem) = stored_problem(&mut typed.tcx, &built) {
            return Err(problem);
        }
        read += built.len();
    }
    Ok(read)
}

/// The gate's two programs (M3 stage 5 gate, the DoD audit): a parameter of an
/// object type, whose implicit parameter its body's `let` restates, and a generic
/// interface member called through a parameter, whose own type argument the call
/// keeps; with the text each must print.
const PROGRAMS: [(&str, &str, &str); 2] = [
    (
        "an implicit object parameter restated by its body's `let`",
        "show({ name: \"Ada\".toString() });\n\n\
         private function show(o: { name: string }): void {\n  console.log(o.name);\n}\n",
        "  let _1: { name: string }; // o\n",
    ),
    (
        "a generic member called through an interface parameter keeps its own type argument",
        "private function f(z: &Sizer, v: &string): isize {\n  return z.size(v);\n}\n\n\
         public interface Measured {\n  length(): isize;\n}\n\n\
         public interface Sizer {\n  size<T extends Measured>(x: &T): isize;\n}\n",
        " = Sizer::size<string>(",
    ),
];

pub fn register(h: &mut Harness) {
    for (what, source, printed) in PROGRAMS {
        h.case(format!("roundtrip/{what}"), move || {
            let built = crate::support::build(source);
            let bodies: Vec<Body> = built.bodies.values().cloned().collect();
            let text = print_module(&built.tcx, &bodies);
            assert!(text.contains(printed), "{text}");
            if let Some(problem) = roundtrip_problem(&built.tcx, &bodies, "built") {
                panic!("{problem}");
            }
        });
    }
    for target in ["vm64", "vm32"] {
        h.case(
            format!("roundtrip/{target}: the library's bodies read back from their stored form"),
            move || {
                let read = library_reads_back(target)?;
                assert!(read > 300, "only {read} bodies");
                Ok::<(), String>(())
            },
        );
    }
    for (group, inputs) in groups() {
        h.case(
            format!("roundtrip/{group}: every body built and elaborated prints back the same"),
            move || {
                let mut failures = Vec::new();
                for input in runnable(&inputs) {
                    let mut result = None;
                    if let Some(panic) = catch_panic(|| result = Some(roundtrip_input(input))) {
                        failures.push(format!("{}: panicked: {panic}", input.name));
                        continue;
                    }
                    if let Err(failure) = result.expect("ran") {
                        failures.push(failure);
                    }
                }
                assert!(failures.is_empty(), "\n{}", failures.join("\n---\n"));
            },
        );
    }
}
