//! What `print` writes, `parse` reads, and what is wrong it says.

use enrang_lir::*;
use enrang_testkit::{Harness, rng_for};

use crate::random;
use crate::support::{one, read, text};

const FORMS: &str = include_str!("forms.lir");

/// A body that ends its function, and what is said of it.
const WRONG: [(&str, &str); 19] = [
    (
        "b0: v1 = v0 ret",
        "line 2: expected a register that `regs` lists, found `= v0 ret\n}`",
    ),
    (
        "b0: v0 = v9 ret",
        "line 2: expected a register that `regs` lists, found `ret\n}`",
    ),
    (
        "b0: v0 = 4294967296 ret",
        "line 2: expected a 32-bit number, found `ret\n}`",
    ),
    (
        "b0: v0 = -2147483649 ret",
        "line 2: expected a 32-bit number, found `ret\n}`",
    ),
    ("b0: v0 = add v0, 1 ret", "`add` lacks a width"),
    ("b0: v0 = quot.q v0, 1 ret", "`quot.q` lacks `i` or `u`"),
    ("b0: v0 = bits.q v0 ret", "`bits.q` lacks `s` or `d`"),
    ("b0: v0 = set.z.q v0, 1 ret", "`set.z.q` lacks a condition"),
    (
        "b0: v0 = fset.b.d v0, v0 ret",
        "`fset.b.d` lacks a condition",
    ),
    (
        "b0: v0 = add.q.i v0, 1 ret",
        "line 2: expected `!`, found `ret\n}`",
    ),
    (
        "b0: jump b0",
        "line 2: expected an instruction, found `jump b0\n}`",
    ),
    (
        "b0: v0 = nothing ret",
        "line 2: expected an instruction, found `nothing ret\n}`",
    ),
    (
        "b0: atomic.nand.q [v0], 1 ret",
        "line 2: expected an atomic operation, found `[v0], 1 ret\n}`",
    ),
    (
        "b0: v0 = lea [v0 v0] ret",
        "line 2: expected `+`, found `v0] ret\n}`",
    ),
    (
        "b0: v0 = lea [v0 - 2147483649] ret",
        "line 2: expected a 32-bit number, found `] ret\n}`",
    ),
    (
        "b0: asm \"nop ret",
        "line 2: expected a closing quote, found `nop ret\n}`",
    ),
    (
        "b0: asm \"\" in(rzx: v0) out() clobber() ret",
        "line 2: expected a register before this, found `: v0) out() clobber(`",
    ),
    (
        "b0: call v0(v0 v0) ret",
        "line 2: expected `,`, found `v0) ret\n}`",
    ),
    (
        "block: ret",
        "line 2: expected `b` and a number, found `block: ret\n}`",
    ),
];

fn forms() {
    let f = one(FORMS);
    assert_eq!(text(&f), FORMS);
    // Each operation is in it.
    let all = f.blocks.iter().flatten();
    let named: Vec<String> = all.map(|i| format!("{i:?}")).collect();
    let forms = include_str!("../../src/inst.rs");
    let list = forms.split("pub enum Inst {").nth(1).expect("the forms");
    let list = list.split("\n}").next().expect("their end");
    let mut count = 0;
    for line in list
        .lines()
        .filter(|l| l.starts_with("    ") && !l.starts_with("     "))
    {
        let name: String = line
            .trim()
            .chars()
            .take_while(|c| c.is_alphanumeric())
            .collect();
        if !name.is_empty() {
            count += 1;
            let shown = |n: &&String| {
                n.starts_with(&name) && !n[name.len()..].starts_with(char::is_alphanumeric)
            };
            assert!(named.iter().any(|n| shown(&n)), "no `{name}` in forms.lir");
        }
    }
    assert!(count > 30, "{count} forms");
}

fn random() {
    let mut rng = rng_for("lir-text");
    for _ in 0..2000 {
        let (f, _) = random::function(&mut rng);
        let printed = text(&f);
        assert_eq!(one(&printed), f, "{printed}");
    }
}

fn wrong() {
    let mut other = Vec::new();
    for (body, wanted) in WRONG {
        let found = read(&format!("fn f() {{ regs g\n{body}\n}}")).expect_err(body);
        if found != wanted {
            other.push(format!("{body}: {found:?}"));
        }
    }
    assert!(other.is_empty(), "{}", other.join("\n"));
    let heads = [
        (
            "function f() {}",
            "line 1: expected `fn`, found `function f() {}`",
        ),
        (
            "fn f(v0) {}",
            "line 1: expected parameters that `regs` lists, found `}`",
        ),
        (
            "fn f() { regs gy }",
            "line 1: expected `g` or `x` for each register, found `}`",
        ),
        (
            "fn f() { slot s0: big, 8 }",
            "line 1: expected a number, found `big, 8 }`",
        ),
    ];
    for (text, wanted) in heads {
        assert_eq!(read(text).expect_err(text), wanted);
    }
}

/// A symbol may have any name.
fn names() {
    let names = ["main.0", "a \"b\" \\ c", "", "line\nline", "è"];
    let f = one(
        "fn f() { regs g b0: v0 = lea [@s0] call @s1() call @s2() v0 = lea [@s3] v0 = lea [@s4] ret }",
    );
    let printed = print(&f, &|s| names[s.index()].to_owned());
    let mut place = |name: &str| {
        let found = names.iter().position(|n| *n == name);
        Sym(found.unwrap_or_else(|| panic!("`{name}` is another name")) as u32)
    };
    assert_eq!(parse(&printed, &mut place), Ok(vec![f]), "{printed}");
}

fn comments() {
    let text = "; one\nfn f() { ; two\n b0: ret } ; three\nfn g() { b0: trap }\n; end";
    let found = read(text).expect("two functions");
    let names: Vec<&str> = found.iter().map(|f| &f.name[..]).collect();
    assert_eq!(names, ["f", "g"]);
}

pub fn register(h: &mut Harness) {
    h.case("text/every instruction prints as it is read", forms);
    h.case("text/random functions come back", random);
    h.case("text/names of symbols", names);
    h.case("text/what is wrong is said", wrong);
    h.case("text/comments and more functions than one", comments);
    h.case("text/allocator modes", || {
        assert_eq!(AllocMode::parse("none"), Some(AllocMode::None));
        assert_eq!(AllocMode::parse("linear"), Some(AllocMode::Linear));
        assert_eq!(AllocMode::parse("chaos:12"), Some(AllocMode::Chaos(12)));
        for wrong in ["", "chaos", "chaos:", "chaos:x", "chaos:-1", "None"] {
            assert_eq!(AllocMode::parse(wrong), None, "{wrong}");
        }
    });
}
