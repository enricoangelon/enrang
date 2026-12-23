//! What mono makes of a program, on hand-written MIR: which copies, once each, and what
//! it leaves out. That the copies do what they should is for the programs that run: the
//! VM's fixtures, the corpus and the soundness gate.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use enrang_base::{FileOrigin, SourceMap, intern};
use enrang_diag::DiagCtx;
use enrang_hir::{CheckedProgram, Contract, DefId, ResultPerm, RetSources, Tcx};
use enrang_mir::{Body, BodyOwner, StatementKind, parse_module};
use enrang_mono::{BodyProvider, MonoError, MonoProgram, Root, monomorphise};
use enrang_testkit::Harness;

/// The bodies of a module as they are, with the contracts it states.
struct Written<'a> {
    tcx: &'a Tcx,
    bodies: BTreeMap<BodyOwner, Arc<Body>>,
}

impl BodyProvider for Written<'_> {
    fn body(&mut self, owner: BodyOwner) -> Result<Option<Arc<Body>>, String> {
        Ok(self.bodies.get(&owner).cloned())
    }

    fn contract(&self, def: DefId) -> Arc<Contract> {
        let stated = self.tcx.contract_memo(def);
        stated.unwrap_or_else(|| {
            Arc::new(Contract {
                perms: Vec::new(),
                sources: RetSources::NoLoans,
                result: ResultPerm::None,
                through_fields: Vec::new(),
                through_read: Vec::new(),
                stores: Vec::new(),
                moves_or_writes: Vec::new(),
            })
        })
    }
}

/// The program of `main`, or the codes mono reported.
fn made(text: &str) -> Result<MonoProgram, Vec<String>> {
    let (tcx, bodies) = parse_module(text).expect("a module");
    let mut map = SourceMap::new();
    map.add(PathBuf::from("m.mir"), Arc::from(text), FileOrigin::User);
    let bodies: BTreeMap<_, _> = bodies.into_iter().map(|b| (b.owner, Arc::new(b))).collect();
    let is_main =
        |o: &BodyOwner| matches!(o, BodyOwner::Fn(d) if tcx.def(*d).name() == Some(intern("main")));
    let main = bodies.keys().copied().find(is_main).expect("a `main`");
    let mut provider = Written { tcx: &tcx, bodies };
    let mut dcx = DiagCtx::default();
    let program = CheckedProgram::default();
    let root = Root::Body(main);
    monomorphise(&tcx, &program, &mut provider, root, Arc::new(map), &mut dcx).map_err(|e| {
        assert!(matches!(e, MonoError::Aborted), "{e:?}");
        dcx.take().iter().map(|d| d.code.to_string()).collect()
    })
}

/// How many copies of the function `name` there are.
fn copies(p: &MonoProgram, name: &str) -> usize {
    p.names
        .iter()
        .filter(|n| n.as_deref() == Some(name))
        .count()
}

/// How many statements of the copies of `name` are of the kind `kind`.
fn statements(p: &MonoProgram, name: &str, kind: &str) -> usize {
    let of = p
        .names
        .iter_enumerated()
        .filter(|(_, n)| n.as_deref() == Some(name));
    of.flat_map(|(i, _)| &p.bodies[i].body.blocks)
        .flat_map(|b| &b.stmts)
        .filter(|s: &&enrang_mir::Statement| StatementKind::name(&s.kind) == kind)
        .count()
}

const ONCE: &str = "
fn main() -> int {
  let _1: int temp;
  let _2: int temp;
  let _3: bool temp;
  bb0: { _1 = same<int>(const 1: int) -> bb1; }
  bb1: { _2 = same<int>(copy _1) -> bb2; }
  bb2: { _3 = same<bool>(const true: bool) -> bb3; }
  bb3: { _0 = copy _2; return; }
}
fn same<T>(_1: T) -> T {
  bb0: { _0 = move _1; return; }
}
fn unused(_1: int) -> int {
  bb0: { _0 = copy _1; return; }
}
";

const DROPS: &str = "
@final class Point { x: int; y: int; }
@final class Guard { x: int; }
fn main() -> int {
  let _1: Point;
  let _2: Guard;
  let _3: void temp;
  let _4: void temp;
  bb0: { _1.x = const 1: int; _1.y = const 2: int; _2.x = const 3: int; _3 = end<Point>(move _1) -> bb1; }
  bb1: { _4 = end<Guard>(move _2) -> bb2; }
  bb2: { _0 = const 0: int; return; }
}
fn end<T>(_1: T) -> void {
  bb0: { drop_glue(_1); return; }
}
fn Guard::#dtor(_1: &Guard) -> void {
  bb0: { return; }
}
";

fn main() -> ExitCode {
    let mut h = Harness::new("mono");
    h.case(
        "mono/each function is made once for each type it is called with",
        || {
            let p = made(ONCE).expect("a program");
            assert_eq!(copies(&p, "same"), 2);
            assert_eq!(copies(&p, "unused"), 0);
            let main = p
                .names
                .iter_enumerated()
                .find(|(_, n)| n.as_deref() == Some("main"));
            assert_eq!(p.calls[main.expect("`main`").0].len(), 2);
        },
    );
    h.case("mono/a long chain of functions is no endless one", || {
        let mut text = "fn main() -> int { bb0: { _0 = f0<int>(const 7: int) -> bb1; } bb1: { return; } }\n".to_owned();
        for i in 0..80 {
            text += &format!("fn f{i}<T>(_1: T) -> T {{ bb0: {{ _0 = f{}<T>(move _1) -> bb1; }} bb1: {{ return; }} }}\n", i + 1);
        }
        text += "fn f80<T>(_1: T) -> T { bb0: { _0 = move _1; return; } }\n";
        assert_eq!(made(&text).expect("a program").instances.len(), 82);
    });
    h.case("mono/a function that calls itself with ever larger types is EN0414", || {
        let grow = "fn main() -> int { let _1: void temp; bb0: { _1 = grow<int>() -> bb1; } bb1: { _0 = const 0: int; return; } }
fn grow<T>() -> void { bb0: { _0 = grow<T[]>() -> bb1; } bb1: { return; } }\n";
        assert_eq!(made(grow).expect_err("no program"), ["EN0414"]);
    });
    h.case("mono/a drop is kept only where it runs code", || {
        let p = made(DROPS).expect("a program");
        assert_eq!(copies(&p, "end"), 2);
        assert_eq!(statements(&p, "end", "DropGlue"), 1);
    });
    h.run()
}
