//! Every operation on numbers as machine code, on the values at the edges of its types,
//! against the answers that this file works out by itself. An operand is once in a
//! register and once a constant, on either side, and a comparison once gives a value and
//! once decides a branch.
//!
//! One program holds all operations of a type. It reads which one to do and on what,
//! writes what came out, a check's panic with its words too, and goes on.

use std::path::Path;

use enrang_driver::MonoProgram;
use enrang_driver::native::{AllocMode, CodegenOptions, NativeOptions};
use enrang_hir::LangItem;
use enrang_testkit::Harness;
use enrang_testrun::process::{Executable, How};

use crate::TIME;
use crate::written::{made, with_runtime};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Kind {
    name: &'static str,
    bits: u32,
    signed: bool,
    float: bool,
}

const fn int(name: &'static str, bits: u32, signed: bool) -> Kind {
    Kind {
        name,
        bits,
        signed,
        float: false,
    }
}

const fn float(name: &'static str, bits: u32) -> Kind {
    Kind {
        name,
        bits,
        signed: true,
        float: true,
    }
}

const INTS: [Kind; 10] = [
    int("u8", 8, false),
    int("i8", 8, true),
    int("u16", 16, false),
    int("i16", 16, true),
    int("u32", 32, false),
    int("i32", 32, true),
    int("u64", 64, false),
    int("i64", 64, true),
    int("usize", 64, false),
    int("isize", 64, true),
];

const F32: Kind = float("f32", 32);
const F64: Kind = float("f64", 64);
const BOOL: Kind = int("bool", 8, false);

impl Kind {
    fn min(self) -> i128 {
        if self.signed {
            -(1 << (self.bits - 1))
        } else {
            0
        }
    }

    fn max(self) -> i128 {
        (1 << (self.bits - u32::from(self.signed))) - 1
    }

    fn holds(self, v: i128) -> bool {
        (self.min()..=self.max()).contains(&v)
    }

    /// The bits of a value, or the low ones of what it does not hold.
    fn low(self, v: i128) -> u64 {
        v as u64 & (u64::MAX >> (64 - self.bits))
    }

    /// The integer that `bits` are.
    fn value(self, bits: u64) -> i128 {
        let v = i128::from(bits);
        if self.signed && v >> (self.bits - 1) & 1 == 1 {
            v - (1 << self.bits)
        } else {
            v
        }
    }

    /// The float that `bits` are.
    fn float(self, bits: u64) -> f64 {
        match self.bits {
            32 => f32::from_bits(bits as u32).into(),
            _ => f64::from_bits(bits),
        }
    }

    /// The bits of `v`, rounded once to this type.
    fn of_float(self, v: f64) -> u64 {
        match self.bits {
            32 => (v as f32).to_bits().into(),
            _ => v.to_bits(),
        }
    }

    /// Its values at the edges, as bits.
    fn edges(self) -> Vec<u64> {
        if self.float {
            return self.float_edges();
        }
        let half = 1i128 << (self.bits / 2);
        let mut all = vec![0, 1, 2, 3, 7, 10, half - 1, half, half + 1];
        all.extend([self.max() / 2, self.max() / 2 + 1]);
        // Where an operand of an instruction no longer fits its field.
        for field in [1i128 << 7, 1 << 15, 1 << 31] {
            all.extend([field - 1, field]);
        }
        // The widths, as counts.
        for width in [8, 16, 32, 64] {
            all.extend([width - 1, width]);
        }
        all.extend(all.clone().iter().map(|v| -v));
        all.extend([
            self.min(),
            self.min() + 1,
            self.max() - 1,
            self.max(),
            -(1 << 31) - 1,
        ]);
        all.retain(|&v| self.holds(v));
        all.sort_unstable();
        all.dedup();
        all.iter().map(|&v| self.low(v)).collect()
    }

    fn float_edges(self) -> Vec<u64> {
        let mut all = vec![0.0, 0.1, 0.5, 1.0, 1.5, 2.5, 3.0, 1e10, f64::INFINITY];
        // Where the integer types end, and where a float has no more halves.
        for power in [7, 8, 15, 16, 23, 24, 31, 32, 52, 53, 63, 64] {
            let edge = 2f64.powi(power);
            all.extend([edge, edge - 1.0, edge - 0.5, edge + 0.5, edge + 1.0]);
        }
        let mut bits: Vec<u64> = all.iter().map(|&v| self.of_float(v)).collect();
        // The least, the last below normal, the first normal, and the greatest.
        let first = match self.bits {
            32 => f32::MIN_POSITIVE.to_bits().into(),
            _ => f64::MIN_POSITIVE.to_bits(),
        };
        bits.extend([1, first - 1, first, self.of_float(f64::INFINITY) - 1]);
        for power in [7, 8, 15, 16, 31, 32, 63, 64] {
            // The nearest neighbours of an edge.
            let edge = self.of_float(2f64.powi(power));
            bits.extend([edge - 1, edge + 1]);
        }
        let sign = 1u64 << (self.bits - 1);
        bits.extend(bits.clone().iter().map(|b| b | sign));
        bits.push(self.of_float(f64::NAN));
        bits.sort_unstable();
        bits.dedup();
        bits
    }

    /// `bits` as a constant of MIR.
    fn text(self, bits: u64) -> String {
        let v = match self.float {
            false => self.value(bits).to_string(),
            true if self.float(bits).is_nan() => format!("nan({bits:#x})"),
            // The digits of the type itself, which read back as the same value.
            true if self.bits == 32 => format!("{:?}", f32::from_bits(bits as u32)),
            true => format!("{:?}", f64::from_bits(bits)),
        };
        format!("const {v}: {}", self.name)
    }

    /// What a panic is told of a value.
    fn word(self, bits: u64) -> u64 {
        match self.float {
            true => bits,
            false => self.value(bits) as u64,
        }
    }
}

/// What an operation comes to.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Out {
    Bits(u64),
    Nan,
    /// The words that say what it was, up to those which are a text.
    Panic(LangItem, Vec<u64>),
}

type Answer = Box<dyn Fn(u64, u64) -> Out + Send + Sync>;

/// An operation: `text` is what it does, with `{a}` and `{b}` for its operands and `{r}`
/// for where its result goes.
struct Op {
    text: String,
    a: Kind,
    /// The second operand's, if it has one.
    b: Option<Kind>,
    result: Kind,
    answer: Answer,
}

/// An operation in one of its forms, with its operands from registers or constants.
struct Form<'a> {
    op: &'a Op,
    a: Option<u64>,
    b: Option<u64>,
}

impl Form<'_> {
    fn operand(kind: Kind, fixed: Option<u64>, local: &str) -> String {
        fixed.map_or(format!("copy {local}"), |bits| kind.text(bits))
    }

    fn body(&self, i: usize) -> String {
        let op = self.op;
        let b = op.b.unwrap_or(op.a);
        let text = (op.text)
            .replace("{a}", &Self::operand(op.a, self.a, "_7"))
            .replace("{b}", &Self::operand(b, self.b, "_8"))
            .replace("{r}", "*_6");
        format!(
            "
fn f{i}(_1: *u64, _2: *u64, _3: *u64) -> void {{
  let _4: *{a} temp;
  let _5: *{b} temp;
  let _6: *{r} temp;
  let _7: {a} temp;
  let _8: {b} temp;
  let _9: bool temp;
  let _10: *{a} temp;
  let _11: {a} temp;
  bb0: {{
    _4 = cast(raw_to_raw, copy _1, *{a});
    _5 = cast(raw_to_raw, copy _2, *{b});
    _6 = cast(raw_to_raw, copy _3, *{r});
    _7 = copy *_4;
    _8 = copy *_5;
{text}
",
            a = op.a.name,
            b = b.name,
            r = op.result.name,
        )
    }

    fn name(&self) -> String {
        let text = op_text(&self.op.text);
        let side = |kind: Kind, fixed: Option<u64>| match fixed {
            Some(bits) => kind.text(bits),
            None => kind.name.to_owned(),
        };
        let b = self.op.b.map(|b| side(b, self.b)).unwrap_or_default();
        format!("{text} with {} and {b}", side(self.op.a, self.a))
    }

    /// What it is done on.
    fn inputs(&self) -> Vec<(u64, u64)> {
        let side = |kind: Kind, fixed: Option<u64>| match fixed {
            Some(bits) => vec![bits],
            None => kind.edges(),
        };
        let b = self.op.b.map_or(vec![0], |b| side(b, self.b));
        let a = side(self.op.a, self.a);
        (a.iter())
            .flat_map(|&a| b.iter().map(move |&b| (a, b)))
            .collect()
    }
}

/// The line of an operation that says what it is.
fn op_text(text: &str) -> &str {
    text.trim().lines().next().unwrap_or_default()
}

/// Reads an operation's number and its operands, does it, and writes a record of what it
/// came to, until there is no more to read.
fn start(forms: usize) -> String {
    let arms: String = (0..forms).map(|i| format!("{i}: bb{}, ", i + 4)).collect();
    let calls: String = (0..forms)
        .map(|i| {
            format!(
                "  bb{}: {{\n    _9 = f{i}(copy _6, copy _7, copy _8) -> bb3;\n  }}\n",
                i + 4
            )
        })
        .collect();
    // `recvfrom`, which waits for all that it asks for.
    format!(
        r#"
@final class Task {{
  f: u64;
  a: u64;
  b: u64;
}}
@final class Record {{
  item: u64;
  a: u64;
  b: u64;
  c: u64;
  d: u64;
}}
@unsafe fn start() -> never {{
  let _1: Task temp;
  let _2: *Task temp;
  let _3: Record temp;
  let _4: *Record temp;
  let _5: u64 temp;
  let _6: *u64 temp;
  let _7: *u64 temp;
  let _8: *u64 temp;
  let _9: void temp;
  region r0: whole;
  region r1: asm in r0;
  bb0: {{
    _2 = addr_of _1;
    _4 = addr_of _3;
    asm("syscall", rax in const 45: u64, rdi in const 0: u64, rsi in copy _2, rdx in const 24: u64, r10 in const 256: u64, r8 in const 0: u64, r9 in const 0: u64, rax out _5, rcx out, r11 out) @ r1;
    switch copy _5 [24: bb1, otherwise: bb2];
  }}
  bb1: {{
    _3.item = const 0: u64;
    _3.a = const 0: u64;
    _3.b = const 0: u64;
    _3.c = const 0: u64;
    _3.d = const 0: u64;
    _6 = addr_of _1.a;
    _7 = addr_of _1.b;
    _8 = addr_of _3.a;
    _5 = copy _1.f;
    switch copy _5 [{arms}otherwise: bb2];
  }}
  bb2: {{
    asm("syscall", rax in const 60: u64, rdi in const 0: u64, rax out, rcx out, r11 out) @ r1;
    unreachable;
  }}
  bb3: {{
    asm("syscall", rax in const 1: u64, rdi in const 1: u64, rsi in copy _4, rdx in const 40: u64, rax out, rcx out, r11 out) @ r1;
    goto bb0;
  }}
{calls}}}
"#
    )
}

/// What the check `item` calls: it writes a record of its words and goes on with the
/// next operation, for which nothing on the stack is of use.
fn fail(item: usize) -> String {
    let first = match LangItem::HELPERS[item] {
        LangItem::PanicCastF32 => "f32",
        LangItem::PanicCastF64 => "f64",
        _ => "u64",
    };
    // A float's words are after it, among the integers.
    format!(
        r#"
@unsafe fn fail{item}(_1: {first}, _2: u64, _3: u64, _4: u64) -> never {{
  let _5: Record temp;
  let _6: *Record temp;
  let _7: *u64 temp;
  let _8: *{first} temp;
  region r0: whole;
  region r1: asm in r0;
  bb0: {{
    _5.item = const {}: u64;
    _5.a = const 0: u64;
    _6 = addr_of _5;
    _7 = addr_of _5.a;
    _8 = cast(raw_to_raw, copy _7, *{first});
    *_8 = copy _1;
    _5.b = copy _2;
    _5.c = copy _3;
    _5.d = copy _4;
    asm("syscall", rax in const 1: u64, rdi in const 1: u64, rsi in copy _6, rdx in const 40: u64, rax out, rcx out, r11 out) @ r1;
    _0 = start() -> bb1;
  }}
  bb1: {{
    unreachable;
  }}
}}
"#,
        item + 1
    )
}

/// The program of `forms`, and all that they are done on.
fn program(forms: &[Form<'_>]) -> Result<MonoProgram, String> {
    let bodies: String = forms.iter().enumerate().map(|(i, f)| f.body(i)).collect();
    let fails: String = (0..LangItem::HELPERS.len()).map(fail).collect();
    with_runtime(&format!("{}{fails}{bodies}", start(forms.len())))
}

/// Whether a record is what the answer says.
fn agrees(want: &Out, result: Kind, record: &[u64]) -> bool {
    match want {
        Out::Bits(bits) => record[..2] == [0, *bits],
        Out::Nan => record[0] == 0 && result.float(record[1]).is_nan(),
        Out::Panic(item, words) => {
            // A word of 32 bits or a `bool` has no more than its own bits.
            let own = [u64::MAX, u64::MAX, u64::from(u32::MAX), u64::from(u32::MAX)];
            let at = LangItem::HELPERS.iter().position(|i| i == item);
            let same = |i: usize| match *item {
                LangItem::PanicShift | LangItem::PanicCast if i == 1 => {
                    record[2] & 0xFF == words[1]
                }
                LangItem::PanicOverflow if i == 3 => record[4] & 0xFF == words[3],
                _ => record[i + 1] & own[i] == words[i],
            };
            at.is_some_and(|at| record[0] == at as u64 + 1) && (0..words.len()).all(same)
        }
    }
}

/// Does every form of the operations on all it can be done on, in each way to make a
/// program.
fn check(ops: &[Op]) -> Result<(), String> {
    let mut forms = Vec::new();
    for op in ops {
        let form = |a, b| Form { op, a, b };
        forms.push(form(None, None));
        forms.extend(op.a.edges().into_iter().map(|a| form(Some(a), None)));
        if let Some(b) = op.b {
            let edges = b.edges();
            forms.extend(edges.iter().map(|&b| form(None, Some(b))));
            // Both, each with one other.
            let other = |i: usize| edges[(7 * i + 3) % edges.len()];
            let each = op.a.edges().into_iter().enumerate();
            forms.extend(each.map(|(i, a)| form(Some(a), Some(other(i)))));
        }
    }
    let program = program(&forms)?;
    let mut tasks = Vec::new();
    for (i, form) in forms.iter().enumerate() {
        tasks.extend(form.inputs().into_iter().map(|(a, b)| (i, a, b)));
    }
    // One program has so many functions that two ways of `chaos` place operands in all
    // registers.
    let ways = [
        (false, AllocMode::None),
        (true, AllocMode::Linear),
        (true, AllocMode::Chaos(0)),
        (false, AllocMode::Chaos(1)),
    ];
    for (simplify, regalloc) in ways {
        let code = CodegenOptions {
            simplify,
            regalloc,
            ..CodegenOptions::default()
        };
        let options = NativeOptions {
            code,
            symbols: false,
        };
        let bytes = made(&program, &options)?;
        let file = Executable::new("edges", &bytes).map_err(|e| e.to_string())?;
        for part in tasks.chunks(RUN) {
            run(&file, &forms, part).map_err(|e| format!("with {code:?} {e}"))?;
        }
    }
    Ok(())
}

/// Has a program do `tasks`, each a form with its operands.
fn run(file: &Executable, forms: &[Form<'_>], tasks: &[(usize, u64, u64)]) -> Result<(), String> {
    let input: Vec<u8> = (tasks.iter())
        .flat_map(|&(f, a, b)| [f as u64, a, b])
        .flat_map(u64::to_le_bytes)
        .collect();
    let ran = file.run(Path::new("."), &[], Some(&[]), &input, TIME);
    let ran = ran.map_err(|e| e.to_string())?;
    let words: Vec<u64> = (ran.stdout.chunks_exact(8))
        .map(|w| u64::from_le_bytes(w.try_into().expect("eight bytes")))
        .collect();
    let shown = |f: usize, a, b| {
        let (op, name) = (forms[f].op, forms[f].name());
        let b = op.b.map(|k| k.text(b)).unwrap_or_default();
        format!("{name}: of `{}` and `{b}`", op.a.text(a))
    };
    let mut wrong = Vec::new();
    for (&(f, a, b), record) in tasks.iter().zip(words.chunks_exact(5)) {
        let op = forms[f].op;
        let want = (op.answer)(a, b);
        if !agrees(&want, op.result, record) {
            wrong.push(format!("  {}: {record:x?}, not {want:x?}", shown(f, a, b)));
        }
    }
    if !wrong.is_empty() {
        let (n, first) = (wrong.len(), wrong[..wrong.len().min(8)].join("\n"));
        return Err(format!("{n} answers are wrong:\n{first}"));
    }
    let done = words.len() / 5;
    match tasks.get(done) {
        Some(&(f, a, b)) => Err(format!("it ended with {:?} at {}", ran.how, shown(f, a, b))),
        None if ran.how != How::Exit(0) => Err(format!("it ended with {:?}", ran.how)),
        None => Ok(()),
    }
}

/// How many operations one run does: what a panic leaves on the stack stays there.
const RUN: usize = 8000;

// -----------------------------------------------------------------------------
// The operations, and what each comes to.

/// An operation that gives `rvalue`.
fn gives(rvalue: String, a: Kind, b: Option<Kind>, result: Kind, answer: Answer) -> Op {
    let text = format!("    {{r}} = {rvalue};\n    return;\n  }}\n}}");
    Op {
        text,
        a,
        b,
        result,
        answer,
    }
}

/// The value `v` of `k`, or what the check of it says.
fn fits(k: Kind, v: i128, panic: impl Fn() -> Out) -> Out {
    match k.holds(v) {
        true => Out::Bits(k.low(v)),
        false => panic(),
    }
}

fn arithmetic(k: Kind) -> Vec<Op> {
    let signs: [(&str, u64, fn(i128, i128) -> i128); 5] = [
        ("add", 0, |a, b| a + b),
        ("sub", 1, |a, b| a - b),
        // Past `i128` it wraps to less than nothing, which no `u64` is either.
        ("mul", 2, |a, b| a.wrapping_mul(b)),
        ("div", 3, |a, b| a / b),
        // Its division is what overflows.
        ("rem", 3, |a, b| a % b),
    ];
    let mut ops = Vec::new();
    for (name, sign, value) in signs {
        let divides = matches!(name, "div" | "rem");
        let answer = move |a: u64, b: u64| {
            let (x, y) = (k.value(a), k.value(b));
            if divides && y == 0 {
                return Out::Panic(LangItem::PanicZero, Vec::new());
            }
            let words = vec![k.word(a), k.word(b), sign, u64::from(k.signed)];
            let over = || Out::Panic(LangItem::PanicOverflow, words.clone());
            match divides && !k.holds(x / y) {
                true => over(),
                false => fits(k, value(x, y), over),
            }
        };
        let rvalue = format!("checked_{name}({{a}}, {{b}})");
        ops.push(gives(rvalue, k, Some(k), k, Box::new(answer)));
        if !divides {
            let answer = move |a, b| Out::Bits(k.low(value(k.value(a), k.value(b))));
            // `Int` and the operation's name.
            let title = name[..1].to_uppercase() + &name[1..];
            let rvalue = format!("intrinsic Int{title}({{a}}, {{b}})");
            ops.push(gives(rvalue, k, Some(k), k, Box::new(answer)));
        }
    }
    let neg = move |a: u64, _| {
        let over = || Out::Panic(LangItem::PanicNeg, vec![k.word(a)]);
        fits(k, -k.value(a), over)
    };
    if k.signed {
        ops.push(gives("checked_neg({a})".into(), k, None, k, Box::new(neg)));
    }
    let not = move |a: u64, _| Out::Bits(k.low(!k.value(a)));
    ops.push(gives("bit_not({a})".into(), k, None, k, Box::new(not)));
    let bits: [(&str, fn(u64, u64) -> u64); 3] = [
        ("bit_and", |a, b| a & b),
        ("bit_or", |a, b| a | b),
        ("bit_xor", |a, b| a ^ b),
    ];
    for (name, value) in bits {
        let rvalue = format!("{name}({{a}}, {{b}})");
        let answer = move |a, b| Out::Bits(value(a, b));
        ops.push(gives(rvalue, k, Some(k), k, Box::new(answer)));
    }
    ops
}

fn shifts(k: Kind, count: Kind) -> Vec<Op> {
    let all: [(&str, fn(Kind, u64, u32) -> i128); 3] = [
        ("shl", |k, a, n| k.value(a) << n),
        ("shr", |k, a, n| k.value(a) >> n),
        ("ushr", |_, a, n| i128::from(a) >> n),
    ];
    let mut ops = Vec::new();
    for (name, value) in all {
        let answer = move |a: u64, b: u64| {
            let n = count.value(b);
            if !(0..i128::from(k.bits)).contains(&n) {
                let words = vec![count.word(b), u64::from(count.signed), k.bits.into()];
                return Out::Panic(LangItem::PanicShift, words);
            }
            Out::Bits(k.low(value(k, a, n as u32)))
        };
        let rvalue = format!("checked_{name}({{a}}, {{b}})");
        ops.push(gives(rvalue, k, Some(count), k, Box::new(answer)));
    }
    ops
}

/// Each comparison, for its value and in a branch.
fn comparisons(k: Kind) -> Vec<Op> {
    let all: [(&str, fn(&f64, &f64) -> bool, fn(&i128, &i128) -> bool); 6] = [
        ("eq", f64::eq, i128::eq),
        ("ne", f64::ne, i128::ne),
        ("lt", f64::lt, i128::lt),
        ("le", f64::le, i128::le),
        ("gt", f64::gt, i128::gt),
        ("ge", f64::ge, i128::ge),
    ];
    let mut ops = Vec::new();
    for (name, floats, ints) in all {
        let answer = move |a, b| {
            Out::Bits(u64::from(match k.float {
                true => floats(&k.float(a), &k.float(b)),
                false => ints(&k.value(a), &k.value(b)),
            }))
        };
        let rvalue = format!("{name}({{a}}, {{b}})");
        ops.push(gives(rvalue.clone(), k, Some(k), BOOL, Box::new(answer)));
        for [first, second] in [["0", "otherwise"], ["1", "otherwise"]] {
            // Which of the two blocks follows is the other's to jump over.
            let when = |one: bool| match one == (first == "1") {
                true => "bb1",
                false => "bb2",
            };
            let text = format!(
                "    _9 = {rvalue};
    switch copy _9 [{first}: bb1, {second}: bb2];
  }}
  {}: {{
    {{r}} = const true: bool;
    return;
  }}
  {}: {{
    {{r}} = const false: bool;
    return;
  }}
}}",
                when(true),
                when(false)
            );
            ops.push(Op {
                text,
                a: k,
                b: Some(k),
                result: BOOL,
                answer: Box::new(answer),
            });
        }
    }
    if !k.float {
        let answer = move |a, b| Out::Bits(u64::from(k.value(a) < k.value(b)));
        let less = "intrinsic IntLess({a}, {b})".to_owned();
        ops.push(gives(less, k, Some(k), BOOL, Box::new(answer)));
    }
    ops
}

fn float_arithmetic(k: Kind) -> Vec<Op> {
    // The result of the type's own operation: that of `f64` rounded once more is the
    // same for these four, but is not what this has to say.
    let all: [(&str, fn(f64, f64) -> f64, fn(f32, f32) -> f32); 4] = [
        ("add", |a, b| a + b, |a, b| a + b),
        ("sub", |a, b| a - b, |a, b| a - b),
        ("mul", |a, b| a * b, |a, b| a * b),
        ("div", |a, b| a / b, |a, b| a / b),
    ];
    let mut ops = Vec::new();
    for (name, double, single) in all {
        let answer = move |a: u64, b: u64| {
            let single = || single(f32::from_bits(a as u32), f32::from_bits(b as u32));
            of_bits(
                match k.bits {
                    32 => single().to_bits().into(),
                    _ => double(f64::from_bits(a), f64::from_bits(b)).to_bits(),
                },
                k,
            )
        };
        let rvalue = format!("{name}({{a}}, {{b}})");
        ops.push(gives(rvalue, k, Some(k), k, Box::new(answer)));
    }
    let neg = move |a: u64, _| of_bits(a ^ 1 << (k.bits - 1), k);
    ops.push(gives("neg({a})".into(), k, None, k, Box::new(neg)));
    ops
}

fn of_bits(bits: u64, k: Kind) -> Out {
    match k.float && k.float(bits).is_nan() {
        true => Out::Nan,
        false => Out::Bits(bits),
    }
}

/// Every cast from `from`.
fn casts(from: Kind) -> Vec<Op> {
    let mut ops = Vec::new();
    for to in INTS.into_iter().chain([F32, F64]) {
        let answer = move |a: u64, _| match (from.float, to.float) {
            (true, true) => of_bits(to.of_float(from.float(a)), to),
            (false, true) => {
                let v = from.value(a);
                Out::Bits(match to.bits {
                    32 => (v as f32).to_bits().into(),
                    _ => (v as f64).to_bits(),
                })
            }
            (false, false) => fits(to, from.value(a), || {
                let words = vec![from.word(a), u64::from(from.signed)];
                Out::Panic(LangItem::PanicCast, words)
            }),
            (true, false) => {
                let item = match from.bits {
                    32 => LangItem::PanicCastF32,
                    _ => LangItem::PanicCastF64,
                };
                let v = from.float(a);
                match v.is_finite() && v.abs() < 1e30 {
                    true => fits(to, v.trunc() as i128, || Out::Panic(item, vec![a])),
                    false => Out::Panic(item, vec![a]),
                }
            }
        };
        let of = |float: bool| if float { "float" } else { "int" };
        let kind = format!("{}_to_{}", of(from.float), of(to.float));
        let rvalue = format!("cast({kind}, {{a}}, {})", to.name);
        ops.push(gives(rvalue, from, None, to, Box::new(answer)));
        if !from.float && !to.float {
            let answer = move |a, _| Out::Bits(to.low(from.value(a)));
            let rvalue = "intrinsic IntWrap({a})".to_owned();
            ops.push(gives(rvalue, from, None, to, Box::new(answer)));
        }
        if from.float && to.float {
            let answer = move |a, _| of_bits(to.of_float(from.float(a)), to);
            let rvalue = "intrinsic FloatCast({a})".to_owned();
            ops.push(gives(rvalue, from, None, to, Box::new(answer)));
        }
    }
    let same = |bits: u32, float: bool| match (bits, float) {
        (32, false) => INTS[4],
        (_, false) => INTS[6],
        (32, true) => F32,
        (_, true) => F64,
    };
    let to = same(from.bits, false);
    if from.float {
        // Every NaN has the same bits.
        let answer = move |a, _| {
            Out::Bits(match from.float(a).is_nan() {
                true => from.of_float(f64::NAN),
                false => a,
            })
        };
        let rvalue = "intrinsic ToBitsCanon({a})".to_owned();
        ops.push(gives(rvalue, from, None, to, Box::new(answer)));
    } else if from == to {
        let to = same(from.bits, true);
        let rvalue = "intrinsic FromBits({a})".to_owned();
        ops.push(gives(
            rvalue,
            from,
            None,
            to,
            Box::new(move |a, _| of_bits(a, to)),
        ));
    }
    ops
}

/// The atomic operations on a cell that holds `a`: what each gives, and what it leaves.
fn atomics(k: Kind) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut both = |what: &str, b: Kind, gives: Option<(Kind, Answer)>, leaves: Answer| {
        let cell = "    _11 = {a};\n    _10 = addr_of _11;\n";
        let end = "    return;\n  }\n}";
        // The operation is the first line, by which it is named.
        let named = format!("// {what}\n{cell}");
        let op = |text, result, answer| Op {
            text,
            a: k,
            b: Some(b),
            result,
            answer,
        };
        if let Some((result, answer)) = gives {
            let text = format!("{named}    {{r}} = intrinsic {what};\n{end}");
            ops.push(op(text, result, answer));
            // What it leaves, where what it gives is of no use.
            let unused = match result == BOOL {
                true => "_9",
                false => "_7",
            };
            let text =
                format!("{named}    {unused} = intrinsic {what};\n    {{r}} = copy _11;\n{end}");
            ops.push(op(text, k, leaves));
        } else {
            let text = format!("{named}    intrinsic {what};\n    {{r}} = copy _11;\n{end}");
            ops.push(op(text, k, leaves));
        }
    };
    let before = || -> Option<(Kind, Answer)> { Some((k, Box::new(|a, _| Out::Bits(a)))) };
    let second = || -> Answer { Box::new(|_, b| Out::Bits(b)) };
    let sum = move |a: u64, b: i128| k.low(k.value(a) + b);
    both("AtomicStore(copy _10, {b})", k, None, second());
    both("AtomicExchange(copy _10, {b})", k, before(), second());
    let added = move |a, b| Out::Bits(sum(a, k.value(b)));
    both(
        "AtomicFetchAdd(copy _10, {b})",
        k,
        before(),
        Box::new(added),
    );
    for expected in k.edges() {
        // The cell changes when it holds what is expected of it.
        let what = format!(
            "AtomicCompareExchange(copy _10, {}, {{b}})",
            k.text(expected)
        );
        let leaves = move |a, b| Out::Bits(if a == expected { b } else { a });
        both(&what, k, before(), Box::new(leaves));
    }
    let alu: [(&str, fn(i128, i128) -> i128); 5] = [
        ("add", |a, b| a + b),
        ("sub", |a, b| a - b),
        ("and", |a, b| a & b),
        ("or", |a, b| a | b),
        ("xor", |a, b| a ^ b),
    ];
    for (name, value) in alu {
        let what = format!("AtomicAlu<{name}>(copy _10, {{b}})");
        let leaves = move |a, b| Out::Bits(k.low(value(k.value(a), k.value(b))));
        both(&what, k, None, Box::new(leaves));
    }
    for (inc, by) in [(true, 1), (false, -1)] {
        let what = format!("AtomicIncDecTest<{inc}>(copy _10)");
        let zero: Answer = Box::new(move |a, _| Out::Bits(u64::from(sum(a, by) == 0)));
        let leaves = move |a, _| Out::Bits(sum(a, by));
        both(&what, k, Some((BOOL, zero)), Box::new(leaves));
    }
    if k.bits > 8 {
        for set in [true, false] {
            let what = format!("AtomicBitTest<{set}>(copy _10, {{b}})");
            // The count is taken modulo the width.
            let bit = move |b: u64| 1u64 << (b % u64::from(k.bits));
            let was: Answer = Box::new(move |a, b| Out::Bits(u64::from(a & bit(b) != 0)));
            let leaves = move |a, b| {
                Out::Bits(match set {
                    true => a | bit(b),
                    false => a & !bit(b),
                })
            };
            both(&what, INTS[4], Some((BOOL, was)), Box::new(leaves));
        }
    }
    ops
}

pub fn cases(h: &mut Harness) {
    // To the machine `usize` is `u64`, and `isize` is `i64`.
    for k in INTS.into_iter().take(8) {
        let name = k.name;
        h.case(format!("edges/{name}/arithmetic"), move || {
            check(&arithmetic(k))
        });
        h.case(format!("edges/{name}/comparisons"), move || {
            check(&comparisons(k))
        });
        h.case(format!("edges/{name}/shifts"), move || {
            let counts = [INTS[0], INTS[4], INTS[7]];
            let of = |count| shifts(k, count);
            check(&counts.into_iter().flat_map(of).collect::<Vec<_>>())
        });
    }
    for k in [F32, F64] {
        h.case(format!("edges/{}/arithmetic", k.name), move || {
            check(&float_arithmetic(k))
        });
        h.case(format!("edges/{}/comparisons", k.name), move || {
            check(&comparisons(k))
        });
    }
    for k in INTS.into_iter().chain([F32, F64]) {
        h.case(format!("edges/{}/casts", k.name), move || check(&casts(k)));
    }
    // The types that `AtomicValue` has (SPEC 11.6).
    for i in [0, 2, 4, 5, 8] {
        let k = INTS[i];
        h.case(format!("edges/{}/atomics", k.name), move || {
            check(&atomics(k))
        });
    }
}
