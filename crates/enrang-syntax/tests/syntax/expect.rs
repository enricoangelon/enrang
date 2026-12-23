//! `expect_calls` (SPEC 3.6): what an `expect` statement is where the file has an
//! `expect` of its own.

use enrang_diag::DiagCtx;
use enrang_syntax::ast::*;
use enrang_syntax::{MutVisitor, ParseMode, Walk, erase, expect_calls, parse_file};
use enrang_testkit::Harness;

use crate::support::source;

fn parse(text: &str, ids: &mut NodeIdGen) -> File {
    let mut dcx = DiagCtx::new();
    let file = parse_file(&source("a.test.en", text), ids, ParseMode::Check, &mut dcx);
    assert!(!dcx.has_errors(), "{text}");
    file
}

/// Every id of a tree, and how many `expect` statements it has.
#[derive(Default)]
struct Seen {
    ids: Vec<NodeId>,
    expects: usize,
}

impl MutVisitor for Seen {
    fn visit_id(&mut self, id: &mut NodeId) {
        self.ids.push(*id);
    }

    fn visit_stmt(&mut self, stmt: &mut Stmt) {
        self.expects += usize::from(matches!(stmt.kind, StmtKind::Expect(_)));
    }
}

fn seen(file: &File) -> Seen {
    let mut seen = Seen::default();
    file.clone().walk(&mut seen);
    seen
}

pub fn register(h: &mut Harness) {
    let rows = [
        ("a matcher", "expect(1).toBe(2);\n", 1),
        ("negated", "expect(x).not.toBe(2);\n", 1),
        ("no argument", "expect(f(x)).toBeNull();\n", 1),
        ("two arguments", "expect(x).toBeCloseTo(0.5, 3);\n", 1),
        ("no matcher of ours", "expect(x).toEqual([1, 2]);\n", 1),
        (
            "in a branch and in a closure",
            "private function f(): void {\n  if (a) { expect(1).toBe(1); }\n  g(() => { expect(2).toBe(2); });\n}\n",
            2,
        ),
    ];
    for (name, text, count) in rows {
        h.case(format!("expect/the call: {name}"), move || {
            let mut ids = NodeIdGen::new();
            let mut file = parse(text, &mut ids);
            assert_eq!(seen(&file).expects, count);
            expect_calls(&mut file, &mut ids);
            let mut after = seen(&file);
            assert_eq!(after.expects, 0);
            let all = after.ids.len();
            after.ids.sort();
            after.ids.dedup();
            assert_eq!(after.ids.len(), all, "an id is used twice");
            // Any other name makes the parser build the call.
            let other = |text: &str| text.replace("expect", "claim");
            let call = parse(&other(text), &mut NodeIdGen::new());
            let shown = |file: &File| format!("{:#?}", erase(file));
            assert_eq!(other(&shown(&file)), shown(&call));
        });
    }
    h.case("expect/a pattern has no call", || {
        let mut ids = NodeIdGen::new();
        let mut file = parse("expect(s).toMatchPattern(Shape.Circle);\n", &mut ids);
        let before = file.clone();
        expect_calls(&mut file, &mut ids);
        assert_eq!(file, before);
    });
}
