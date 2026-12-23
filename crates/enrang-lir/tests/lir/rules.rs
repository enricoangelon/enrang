//! The verifier: a good function passes, and each rule has one that breaks it alone.

use std::collections::BTreeSet;

use enrang_lir::*;
use enrang_testkit::Harness;

use crate::support::{one, text};

/// What is said of a function with registers `v0` to `v2` general, `v3` and `v4` of
/// SSE, and a slot and a site.
const BROKEN: [(&str, &str); 33] = [
    (
        "b0: jmp b0",
        "b0[0]: the first block is only where the function starts",
    ),
    ("b0: jmp b4", "b0[0]: b4 does not exist"),
    (
        "b0: br.e.q v0, v1 ? b1 : b2 b1: ret",
        "b0[0]: b2 does not exist",
    ),
    ("b0: v0 = v3 ret", "b0[0]: v3 is of the wrong class"),
    ("b0: v3 = 0 ret", "b0[0]: v3 is of the wrong class"),
    (
        "b0: v0 = add.q v3, 1 ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v3 = add.q v0, 1 ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v3 = fadd.d v3, v0 ret",
        "b0[0]: v0 is of the wrong class",
    ),
    ("b0: v0 = sqrt.d v3 ret", "b0[0]: v0 is of the wrong class"),
    (
        "b0: v3 = fset.eq.d v3, v3 ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v0 = fset.eq.d v3, v1 ret",
        "b0[0]: v1 is of the wrong class",
    ),
    (
        "b0: fbr.eq.d v0, v3 ? b1 : b1 b1: ret",
        "b0[0]: v0 is of the wrong class",
    ),
    ("b0: v3 = bits.d v3 ret", "b0[0]: v3 is of the wrong class"),
    (
        "b0: v3 = itof.i.d v3 ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v3 = ftoi.d.q.i v3 !0 ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v0 = load.q [v3] ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: v3 = load.w [v0] ret",
        "b0[0]: a float has 32 or 64 bits",
    ),
    (
        "b0: store.b [v0], v3 ret",
        "b0[0]: a float has 32 or 64 bits",
    ),
    ("b0: v0 = lea [s1] ret", "b0[0]: s1 does not exist"),
    ("b0: copy [s0], [s3], 8 ret", "b0[0]: s3 does not exist"),
    (
        "b0: v0 = lea [v0 + v1*3] ret",
        "b0[0]: the scale 3 does not exist",
    ),
    (
        "b0: call [v0 + v3*1]() ret",
        "b0[0]: v3 is of the wrong class",
    ),
    ("b0: call v3() ret", "b0[0]: v3 is of the wrong class"),
    (
        "b0: guard.e.q v0, v1 !1 ret",
        "b0[0]: the site does not exist",
    ),
    (
        "b0: v0 = and.q.i v0, v1 !0 ret",
        "b0[0]: `and` has no check",
    ),
    (
        "b0: v0 = atomic.xchg.q [v0], v1, v1 ret",
        "b0[0]: `cmpxchg` alone has an expected value",
    ),
    (
        "b0: v0 = atomic.cmpxchg.q [v0], v1 ret",
        "b0[0]: `cmpxchg` alone has an expected value",
    ),
    (
        "b0: v0 = atomic.bts.b [v0], v1 ret",
        "b0[0]: a bit is set in 16 bits or more",
    ),
    (
        "b0: asm \"\" in(rax: v3) out() clobber() ret",
        "b0[0]: v3 is of the wrong class",
    ),
    (
        "b0: asm \"\" in() out(xmm0: v0) clobber() ret",
        "b0[0]: v0 is of the wrong class",
    ),
    (
        "b0: asm \"\" in(rax: v0, rax: v1) out() clobber() ret",
        "b0[0]: `rax` is bound twice",
    ),
    ("b0: v0 = v2 ret", "v2 may be read before it is written"),
    (
        "b0: br.e.q v0, v1 ? b1 : b2 b1: v2 = 1 jmp b2 b2: ret v2",
        "v2 may be read before it is written",
    ),
];

fn function(body: &str) -> LirFn {
    one(&format!(
        "fn f(v0, v1, v3) {{ regs gggxx slot s0: 16, 8 {body} site 0: @s0() }}"
    ))
}

type Change = fn(&mut LirFn);

/// What the text form cannot say.
const CHANGED: [(Change, &str); 11] = [
    (|f| f.blocks.clear(), "the function has no block"),
    (
        |f| f.blocks[0] = vec![Inst::Fence],
        "b0[0]: a block ends with its one jump, return or trap",
    ),
    (
        |f| f.blocks[0].insert(0, Inst::Trap),
        "b0[0]: a block ends with its one jump, return or trap",
    ),
    (
        |f| f.params.push(VReg(9)),
        "the parameter v9 does not exist",
    ),
    (|f| f.params.push(VReg(0)), "v0 is a parameter twice"),
    (
        |f| f.slots[0].align = 3,
        "the alignment of s0 is not a power of two",
    ),
    (|f| f.blocks.push(Vec::new()), "b1[0]: the block is empty"),
    (
        |f| f.blocks[0][0] = Inst::Ret(Some(VReg(9))),
        "b0[0]: v9 does not exist",
    ),
    (
        |f| {
            let dst = VReg(9);
            f.blocks[0].insert(
                0,
                Inst::Fp {
                    op: FpOp::Add,
                    dst,
                    a: VReg(3),
                    b: VReg(3),
                    w: FpWidth::D,
                },
            );
        },
        "b0[0]: v9 does not exist",
    ),
    (
        |f| f.sites[0].args.push(SiteArg::Fp(VReg(0))),
        "v0 is of the wrong class",
    ),
    (
        |f| {
            f.sites[0]
                .args
                .push(SiteArg::Int(Val::V(VReg(3)), Width::Q, true))
        },
        "v3 is of the wrong class",
    ),
];

/// The message without names and numbers.
fn rule(message: &str) -> String {
    let words =
        message.split(' ').map(
            |w| match w.contains(|c: char| c.is_ascii_digit() || c == '`') {
                true => "_",
                false => w,
            },
        );
    words.collect::<Vec<_>>().join(" ")
}

fn broken() {
    let mut said = BTreeSet::new();
    let mut check = |f: &LirFn, wanted: &str| {
        let found: Vec<String> = match verify(f) {
            Ok(()) => Vec::new(),
            Err(e) => e.iter().map(|e| e.to_string()).collect(),
        };
        assert_eq!(found, [wanted], "{}", text(f));
        let message = wanted.split_once("]: ").map_or(wanted, |(_, m)| m);
        said.insert(rule(message));
    };
    for (body, wanted) in BROKEN {
        check(&function(body), wanted);
    }
    for (change, wanted) in CHANGED {
        let mut f = function("b0: ret");
        change(&mut f);
        check(&f, wanted);
    }
    // Every message of the verifier is one of these.
    let source = include_str!("../../src/verify.rs");
    let texts = source.split("error(").skip(1).filter_map(|s| {
        let s = s.trim_start().trim_start_matches("format!(");
        s.strip_prefix('"')?.split('"').next()
    });
    let mut count = 0;
    for text in texts {
        let text = text
            .replace("{}", "0")
            .replace("{i}", "0")
            .replace("{scale}", "0");
        assert!(said.contains(&rule(&text)), "nothing breaks `{text}`");
        count += 1;
    }
    assert!(count > 15, "{count} messages");
}

pub fn register(h: &mut Harness) {
    h.case("rules/a good function passes", || {
        verify(&one(include_str!("forms.lir"))).expect("it is good");
    });
    h.case("rules/each is broken alone", broken);
}
