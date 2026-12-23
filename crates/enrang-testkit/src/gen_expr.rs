//! GenExpr, the arithmetic generator of TESTING 14: programs of typed expressions
//! whose values the generator computes itself, so an engine is compared with the
//! rules of SPEC 4.6, 8.2 and 9 rather than with another engine.
//!
//! A program is a few functions that print one expression a line. The operands are
//! parameters and `let` variables, so no value is known where it is used, and a
//! literal stands only beside one, as an immediate. Expressions call generated
//! functions of up to nine parameters, whose arguments are expressions too. Between
//! two prints a variable is sometimes assigned. A branch that is not taken may hold
//! an expression that would panic.
//!
//! The last expression of every program panics, in place or in a function it calls,
//! and [`ExprProgram::panic`] says with what message and where.
//!
//! Every expression is worked out for 32-bit and for 64-bit `isize` and `usize`, and
//! kept only when both agree, so one expectation holds on every cell.
//!
//! The conversions from float to integer at `2^31`, `2^32`, `2^63` and `2^64`, one ulp
//! below and above each, and their negatives are not left to chance: a [`GenExpr`]
//! walks through all of them, from both float types to all ten integer types, and
//! starts with those at the limits of the integer type itself. The ones that fit are
//! printed, [`EDGES_PER_PROGRAM`] a program, and two programs in three end with one
//! that does not.

use std::fmt::Write as _;

use crate::program::ExpectedPanic;
use crate::rng::{Rng, Xoshiro256};

/// How many expressions a program should hold, so that ten thousand are a hundred
/// compilations.
pub const EXPRS_PER_PROGRAM: usize = 100;

/// How many float-to-integer conversions at an edge each program prints.
pub const EDGES_PER_PROGRAM: usize = 12;

/// The most variables a generated function has, parameters and locals together.
const MOST_VARS: usize = 14;
/// The most parameters: more than there are argument registers.
const MOST_PARAMS: usize = 9;

/// A generated program and what it does on every cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExprProgram {
    pub source: String,
    /// One line for each expression but the last.
    pub stdout: String,
    pub exit: i32,
    pub panic: ExpectedPanic,
    /// How many expressions it evaluates, the one that panics included.
    pub exprs: usize,
}

/// The generator. The same [`Xoshiro256`] gives the same programs.
pub struct GenExpr {
    rng: Xoshiro256,
    funcs: Vec<Func>,
    next_id: u32,
    /// How far the walks through the edges are: those that fit, and those that panic.
    fitting: usize,
    failing: usize,
    programs: usize,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Ty {
    I8,
    I16,
    I32,
    I64,
    Isize,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
}

const INTS: [Ty; 10] = [
    Ty::I8,
    Ty::I16,
    Ty::I32,
    Ty::I64,
    Ty::Isize,
    Ty::U8,
    Ty::U16,
    Ty::U32,
    Ty::U64,
    Ty::Usize,
];

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::I8 => "i8",
            Ty::I16 => "i16",
            Ty::I32 => "i32",
            Ty::I64 => "i64",
            Ty::Isize => "isize",
            Ty::U8 => "u8",
            Ty::U16 => "u16",
            Ty::U32 => "u32",
            Ty::U64 => "u64",
            Ty::Usize => "usize",
            Ty::F32 => "f32",
            Ty::F64 => "f64",
            Ty::Bool => "bool",
        }
    }

    /// The name a message gives the type: `i32` is `int`.
    fn shown(self) -> &'static str {
        if self == Ty::I32 { "int" } else { self.name() }
    }

    fn is_int(self) -> bool {
        !matches!(self, Ty::F32 | Ty::F64 | Ty::Bool)
    }

    fn is_float(self) -> bool {
        matches!(self, Ty::F32 | Ty::F64)
    }

    fn signed(self) -> bool {
        matches!(self, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::Isize)
    }

    /// The width of an integer type, where a pointer has `word` bits.
    fn bits(self, word: u32) -> u32 {
        match self {
            Ty::I8 | Ty::U8 => 8,
            Ty::I16 | Ty::U16 => 16,
            Ty::I32 | Ty::U32 | Ty::F32 => 32,
            Ty::I64 | Ty::U64 | Ty::F64 => 64,
            Ty::Isize | Ty::Usize => word,
            Ty::Bool => 1,
        }
    }

    fn min(self, word: u32) -> i128 {
        if self.signed() {
            -(1 << (self.bits(word) - 1))
        } else {
            0
        }
    }

    fn max(self, word: u32) -> i128 {
        let bits = self.bits(word) - u32::from(self.signed());
        (1 << bits) - 1
    }

    fn holds(self, v: i128, word: u32) -> bool {
        (self.min(word)..=self.max(word)).contains(&v)
    }

    /// The value of the low bits of `v` in this type.
    fn wrap(self, v: i128, word: u32) -> i128 {
        let bits = self.bits(word);
        let low = v & ((1 << bits) - 1);
        if self.signed() && low >> (bits - 1) == 1 {
            low - (1 << bits)
        } else {
            low
        }
    }

    fn clamp(self, v: i128, word: u32) -> i128 {
        v.clamp(self.min(word), self.max(word))
    }
}

#[derive(Copy, Clone, Debug)]
enum Val {
    Int(i128),
    F32(f32),
    F64(f64),
    Bool(bool),
}

impl Val {
    fn int(self) -> i128 {
        match self {
            Val::Int(v) => v,
            Val::Bool(b) => i128::from(b),
            Val::F32(_) | Val::F64(_) => unreachable!("an integer operand is a float"),
        }
    }

    fn bool(self) -> bool {
        matches!(self, Val::Bool(true))
    }

    /// The value of a float, which `f64` holds exactly.
    fn float(self) -> f64 {
        match self {
            Val::F32(v) => f64::from(v),
            Val::F64(v) => v,
            Val::Int(_) | Val::Bool(_) => unreachable!("a float operand is not one"),
        }
    }

    /// Whether a program cannot tell the two apart.
    fn same(self, other: Val) -> bool {
        match (self, other) {
            (Val::Int(a), Val::Int(b)) => a == b,
            (Val::Bool(a), Val::Bool(b)) => a == b,
            (Val::F32(a), Val::F32(b)) => a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan(),
            (Val::F64(a), Val::F64(b)) => a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan(),
            _ => false,
        }
    }

    /// What `console.log` prints.
    fn text(self) -> String {
        match self {
            Val::Int(v) => v.to_string(),
            Val::Bool(b) => b.to_string(),
            Val::F32(v) => js_text(f64::from(v), &format!("{v:e}"), true),
            Val::F64(v) => js_text(v, &format!("{v:e}"), false),
        }
    }

    /// The value as source text of type `ty`.
    fn literal(self, ty: Ty) -> String {
        let text = self.text();
        if !ty.is_float() {
            return text;
        }
        if text.ends_with("NaN") || text.ends_with("Infinity") {
            let sign = if text.starts_with('-') { "-" } else { "" };
            let name = if text == "NaN" { "NAN" } else { "INFINITY" };
            return match ty {
                Ty::F32 => format!("(({sign}f64.{name}) as f32)"),
                _ => format!("({sign}f64.{name})"),
            };
        }
        if text.contains(['.', 'e']) {
            text
        } else {
            text + ".0"
        }
    }
}

/// JavaScript's text of `x` (SPEC 8.2). `shortest` holds the fewest digits that read
/// back as it, which `{:e}` gives for either float type; `single` says it is an `f32`.
fn js_text(x: f64, shortest: &str, single: bool) -> String {
    if x.is_nan() {
        return "NaN".to_owned();
    }
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if x.is_infinite() {
        return format!("{sign}Infinity");
    }
    if x == 0.0 {
        return format!("{sign}0");
    }
    let (digits, exponent) = significant(shortest);
    let digits = even_digits(x, digits, exponent, single);
    let count = i32::try_from(digits.len()).unwrap_or(i32::MAX);
    // The digits before the decimal point.
    let whole = exponent + 1;
    let zeros = |n: i32| "0".repeat(usize::try_from(n).unwrap_or(0));
    let split = usize::try_from(whole).unwrap_or(0);
    match whole {
        1..=21 if whole >= count => format!("{sign}{digits}{}", zeros(whole - count)),
        1..=21 => format!("{sign}{}.{}", &digits[..split], &digits[split..]),
        -5..=0 => format!("{sign}0.{}{digits}", zeros(-whole)),
        _ => {
            let point = if count > 1 { "." } else { "" };
            let plus = if exponent > 0 { "+" } else { "" };
            let (first, rest) = digits.split_at(1);
            format!("{sign}{first}{point}{rest}e{plus}{exponent}")
        }
    }
}

/// The digits of a number in `{:e}` form, without the point and the zeros at the end,
/// and its exponent.
fn significant(text: &str) -> (String, i32) {
    let (mantissa, exponent) = text.split_once('e').unwrap_or((text, "0"));
    let digits: String = mantissa.chars().filter(char::is_ascii_digit).collect();
    let kept = digits.trim_end_matches('0').to_owned();
    (kept, exponent.parse().unwrap_or(0))
}

/// Of two texts of the same length that are equally near to `x`, JavaScript takes the
/// one that ends in an even digit, and Rust the upper one: 127372.784423828125 is
/// 127372.78442382812 there.
fn even_digits(x: f64, digits: String, exponent: i32, single: bool) -> String {
    // No `f64` has more than 767 digits, so this is all of them.
    let (exact, _) = significant(&format!("{:.800e}", x.abs()));
    let Some(lower) = exact.strip_suffix('5') else {
        return digits;
    };
    if lower.len() != digits.len() || lower == digits || !lower.ends_with(['0', '2', '4', '6', '8'])
    {
        return digits;
    }
    let (first, rest) = lower.split_at(1);
    let text = format!("{first}.{rest}e{exponent}");
    let back = if single {
        text.parse::<f32>().map(f64::from)
    } else {
        text.parse::<f64>()
    };
    if back == Ok(x.abs()) {
        lower.to_owned()
    } else {
        digits
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Op {
    // Integers and floats.
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Neg,
    Min,
    Max,
    Abs,
    // Integers.
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    Wrapping(Arith),
    Saturating(Arith),
    /// `a.checkedAdd(b) ?? c`, whose `c` is not evaluated when `a + b` fits.
    CheckedOr(Arith),
    /// `a.checkedAdd(b) == null`.
    CheckedNull(Arith),
    /// `a.overflowingAdd(b).value`.
    Overflowing(Arith),
    /// `a.overflowingAdd(b).overflowed`.
    Overflowed(Arith),
    RotateLeft,
    RotateRight,
    SwapBytes,
    LeadingZeros,
    TrailingZeros,
    CountOnes,
    IsPowerOfTwo,
    Compare,
    /// `x.wrap<T>()`.
    Wrap,
    // Floats.
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    Round,
    Sign,
    IsNan,
    IsFinite,
    IsInfinite,
    ToBits,
    FromBits,
    // Any type.
    Cast,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// `c ? a : b`.
    Pick,
    AndAlso,
    OrElse,
    Invert,
}

/// The operations each family of integer methods has.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Arith {
    Add,
    Sub,
    Mul,
    Neg,
    Shl,
    Shr,
}

const ARITHS: [Arith; 6] = [
    Arith::Add,
    Arith::Sub,
    Arith::Mul,
    Arith::Neg,
    Arith::Shl,
    Arith::Shr,
];

impl Arith {
    fn name(self) -> &'static str {
        match self {
            Arith::Add => "Add",
            Arith::Sub => "Sub",
            Arith::Mul => "Mul",
            Arith::Neg => "Neg",
            Arith::Shl => "Shl",
            Arith::Shr => "Shr",
        }
    }
}

#[derive(Clone, Debug)]
enum Expr {
    /// A parameter or a local, by its place in the function's list.
    Var(usize, Ty),
    Lit(Val, Ty),
    /// `id` finds the text of the operation that panics.
    Op {
        op: Op,
        ty: Ty,
        id: u32,
        args: Vec<Expr>,
    },
    Call {
        func: usize,
        ty: Ty,
        args: Vec<Expr>,
    },
}

impl Expr {
    fn ty(&self) -> Ty {
        match self {
            Expr::Var(_, ty) | Expr::Lit(_, ty) | Expr::Op { ty, .. } | Expr::Call { ty, .. } => {
                *ty
            }
        }
    }

    /// Renames the variables, by `to[old]`.
    fn rename(&mut self, to: &[usize]) {
        match self {
            Expr::Var(i, _) => *i = to[*i],
            Expr::Lit(..) => {}
            Expr::Op { args, .. } | Expr::Call { args, .. } => {
                for arg in args {
                    arg.rename(to);
                }
            }
        }
    }

    fn mark(&self, used: &mut [bool]) {
        match self {
            Expr::Var(i, _) => used[*i] = true,
            Expr::Lit(..) => {}
            Expr::Op { args, .. } | Expr::Call { args, .. } => {
                for arg in args {
                    arg.mark(used);
                }
            }
        }
    }
}

/// A function of one expression.
#[derive(Clone, Debug)]
struct Func {
    params: Vec<Ty>,
    /// Arguments the body does not panic for.
    good: Vec<Val>,
    body: Expr,
}

/// A panic: the message, and the operation it is in.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Stop {
    message: String,
    id: u32,
}

/// Evaluates `e` where a pointer has `word` bits.
fn eval(e: &Expr, vars: &[Val], funcs: &[Func], word: u32) -> Result<Val, Stop> {
    match e {
        Expr::Var(i, _) => Ok(vars[*i]),
        Expr::Lit(v, _) => Ok(*v),
        Expr::Call { func, args, .. } => {
            let mut given = Vec::with_capacity(args.len());
            for arg in args {
                given.push(eval(arg, vars, funcs, word)?);
            }
            eval(&funcs[*func].body, &given, funcs, word)
        }
        Expr::Op { op, ty, id, args } => {
            let arg = |i: usize| eval(&args[i], vars, funcs, word);
            // The operators that leave an operand out.
            match op {
                Op::Pick => return if arg(0)?.bool() { arg(1) } else { arg(2) },
                Op::AndAlso => return if arg(0)?.bool() { arg(1) } else { arg(0) },
                Op::OrElse => return if arg(0)?.bool() { arg(0) } else { arg(1) },
                _ => {}
            }
            let a = arg(0)?;
            if let Op::CheckedOr(kind) = op {
                let last = args.len() - 1;
                let b = if last > 1 { arg(1)?.int() } else { 0 };
                let (exact, wrapped) = arith(*kind, args[0].ty(), a.int(), b, word);
                return if exact {
                    Ok(Val::Int(wrapped))
                } else {
                    arg(last)
                };
            }
            let b = if args.len() > 1 { Some(arg(1)?) } else { None };
            apply(*op, args[0].ty(), a, b, *ty, word).map_err(|message| Stop { message, id: *id })
        }
    }
}

/// Whether the mathematical result fits `ty`, and its low bits. A shift fits when its
/// count is below the width (SPEC 8.2).
fn arith(kind: Arith, ty: Ty, a: i128, b: i128, word: u32) -> (bool, i128) {
    let bits = i128::from(ty.bits(word));
    let exact = match kind {
        Arith::Add => Some(a + b),
        Arith::Sub => Some(a - b),
        Arith::Mul => a.checked_mul(b),
        Arith::Neg => Some(-a),
        Arith::Shl => return (b < bits, ty.wrap(a << (b & (bits - 1)), word)),
        Arith::Shr => return (b < bits, a >> (b & (bits - 1))),
    };
    match exact {
        Some(v) => (ty.holds(v, word), ty.wrap(v, word)),
        // Only two large `u64` get here. The product is right in its low 128 bits.
        None => (false, ty.wrap(a.wrapping_mul(b), word)),
    }
}

fn saturating(kind: Arith, ty: Ty, a: i128, b: i128, word: u32) -> i128 {
    match kind {
        Arith::Add => ty.clamp(a + b, word),
        Arith::Sub => ty.clamp(a - b, word),
        Arith::Mul => a.checked_mul(b).map_or(ty.max(word), |v| ty.clamp(v, word)),
        Arith::Neg => ty.clamp(-a, word),
        // By 64 places or more, every value but 0 goes past an end.
        Arith::Shl if b >= 64 => match a.signum() {
            0 => 0,
            1 => ty.max(word),
            _ => ty.min(word),
        },
        Arith::Shl => ty.clamp(a << b, word),
        Arith::Shr => a >> b.min(64),
    }
}

/// One operation on the operands' values: `from` is the type of `a`, `ty` that of the
/// result.
fn apply(op: Op, from: Ty, a: Val, b: Option<Val>, ty: Ty, word: u32) -> Result<Val, String> {
    match (a, b) {
        (Val::F32(x), Some(Val::F32(y))) => {
            if let Some(v) = f32_pair(op, x, y) {
                return Ok(Val::F32(v));
            }
        }
        (Val::F64(x), Some(Val::F64(y))) => {
            if let Some(v) = f64_pair(op, x, y) {
                return Ok(Val::F64(v));
            }
        }
        (Val::F32(_) | Val::F64(_), None) => return float_alone(op, a, ty, word),
        _ => {}
    }
    if from.is_float() {
        let (x, y) = (a.float(), b.map_or(0.0, Val::float));
        return Ok(Val::Bool(match op {
            Op::Eq => x == y,
            Op::Ne => x != y,
            Op::Lt => x < y,
            Op::Le => x <= y,
            Op::Gt => x > y,
            _ => x >= y,
        }));
    }
    let (x, y) = (a.int(), b.map_or(0, Val::int));
    int_op(op, from, x, y, ty, word)
}

fn int_op(op: Op, from: Ty, x: i128, y: i128, ty: Ty, word: u32) -> Result<Val, String> {
    let bits = from.bits(word);
    let raw = x & ((1 << bits) - 1);
    let checked = |v: Option<i128>, sign: &str| match v {
        Some(v) if ty.holds(v, word) => Ok(v),
        _ => Err(format!("integer overflow: {x} {sign} {y}")),
    };
    let negated = |v: i128| {
        if ty.holds(v, word) {
            Ok(v)
        } else {
            Err(format!("integer overflow: neg {x}"))
        }
    };
    let counted = || {
        u32::try_from(y)
            .ok()
            .filter(|n| *n < bits)
            .ok_or_else(|| format!("shift count {y} out of range for {bits} bits"))
    };
    let turned = |n: i128| {
        let n = u32::try_from(n.rem_euclid(i128::from(bits))).unwrap_or(0);
        ty.wrap(raw << n | raw >> (bits - n), word)
    };
    let value = match op {
        Op::Add => checked(Some(x + y), "+")?,
        Op::Sub => checked(Some(x - y), "-")?,
        Op::Mul => checked(x.checked_mul(y), "*")?,
        Op::Div | Op::Rem if y == 0 => return Err("division by zero".to_owned()),
        // A remainder by -1 of the least value panics as the division does (SPEC 9.1).
        Op::Div | Op::Rem if !ty.holds(x / y, word) => {
            return Err(format!("integer overflow: {x} / {y}"));
        }
        Op::Div => x / y,
        Op::Rem => x % y,
        Op::Neg => negated(-x)?,
        Op::Abs => negated(x.abs())?,
        Op::Min => x.min(y),
        Op::Max => x.max(y),
        Op::And => x & y,
        Op::Or => x | y,
        Op::Xor => x ^ y,
        Op::Not => ty.wrap(!x, word),
        Op::Shl => ty.wrap(x << counted()?, word),
        Op::Shr => x >> counted()?,
        Op::Wrapping(kind) | Op::Overflowing(kind) => arith(kind, from, x, y, word).1,
        Op::Saturating(kind) => saturating(kind, from, x, y, word),
        Op::RotateLeft => turned(y),
        Op::RotateRight => turned(-y),
        Op::SwapBytes => {
            let bytes = (0..bits / 8).fold(0, |sum, i| sum << 8 | (raw >> (8 * i) & 0xFF));
            ty.wrap(bytes, word)
        }
        Op::LeadingZeros => i128::from(raw.leading_zeros()) - (128 - i128::from(bits)),
        Op::TrailingZeros => i128::from(raw.trailing_zeros().min(bits)),
        Op::CountOnes => i128::from(raw.count_ones()),
        Op::Compare => x.cmp(&y) as i128,
        Op::Wrap => ty.wrap(x, word),
        Op::FromBits => {
            return Ok(if ty == Ty::F32 {
                Val::F32(f32::from_bits(u32::try_from(raw).unwrap_or(0)))
            } else {
                Val::F64(f64::from_bits(u64::try_from(raw).unwrap_or(0)))
            });
        }
        Op::Cast => match ty {
            Ty::F32 => return Ok(Val::F32(x as f32)),
            Ty::F64 => return Ok(Val::F64(x as f64)),
            _ if ty.holds(x, word) => x,
            _ => {
                return Err(format!("conversion out of range: {x} as {}", ty.shown()));
            }
        },
        _ => {
            return Ok(Val::Bool(match op {
                Op::CheckedNull(kind) | Op::Overflowed(kind) => !arith(kind, from, x, y, word).0,
                Op::IsPowerOfTwo => x > 0 && x.count_ones() == 1,
                Op::Eq => x == y,
                Op::Ne => x != y,
                Op::Lt => x < y,
                Op::Le => x <= y,
                Op::Gt => x > y,
                Op::Ge => x >= y,
                Op::Invert => x == 0,
                _ => unreachable!("{op:?} is no integer operation"),
            }));
        }
    };
    Ok(Val::Int(value))
}

/// The two-operand operations that give a float, once for each float type, so that an
/// `f32` result is rounded once.
macro_rules! float_pair {
    ($name:ident, $float:ty) => {
        fn $name(op: Op, x: $float, y: $float) -> Option<$float> {
            // JavaScript's `Math.min` and `Math.max`: a `NaN` wins, and -0 is below 0.
            let below = x < y || x == y && x.is_sign_negative();
            Some(match op {
                Op::Add => x + y,
                Op::Sub => x - y,
                Op::Mul => x * y,
                Op::Div => x / y,
                Op::Rem => x % y,
                Op::Min | Op::Max if x.is_nan() || y.is_nan() => <$float>::NAN,
                Op::Min => {
                    if below {
                        x
                    } else {
                        y
                    }
                }
                Op::Max => {
                    if below {
                        y
                    } else {
                        x
                    }
                }
                _ => return None,
            })
        }
    };
}

float_pair!(f32_pair, f32);
float_pair!(f64_pair, f64);

/// The operations on one float. Each is exact in `f64` for an `f32` but `sqrt`, which
/// rounds to `f32` as if it had been computed there.
fn float_alone(op: Op, a: Val, ty: Ty, word: u32) -> Result<Val, String> {
    let x = a.float();
    let value = match op {
        Op::Neg => -x,
        Op::Abs => x.abs(),
        Op::Sqrt => x.sqrt(),
        Op::Floor => x.floor(),
        Op::Ceil => x.ceil(),
        Op::Trunc => x.trunc(),
        Op::Round => {
            // Halves go up, and a zero keeps the operand's sign.
            let down = x.floor();
            let near = if x - down >= 0.5 { down + 1.0 } else { down };
            if near == 0.0 { near.copysign(x) } else { near }
        }
        Op::Sign if x == 0.0 || x.is_nan() => x,
        Op::Sign => 1f64.copysign(x),
        Op::IsNan => return Ok(Val::Bool(x.is_nan())),
        Op::IsFinite => return Ok(Val::Bool(x.is_finite())),
        Op::IsInfinite => return Ok(Val::Bool(x.is_infinite())),
        // Every `NaN` has the same bits (SPEC 9.3).
        Op::ToBits => {
            return Ok(Val::Int(match a {
                Val::F32(v) if v.is_nan() => 0x7FC0_0000,
                Val::F32(v) => i128::from(v.to_bits()),
                _ if x.is_nan() => 0x7FF8_0000_0000_0000,
                _ => i128::from(x.to_bits()),
            }));
        }
        Op::Cast if ty.is_int() => {
            let whole = x.trunc();
            // The cast is exact where it matters, and saturates far outside any type.
            if x.is_nan() || !ty.holds(whole as i128, word) {
                return Err(format!(
                    "conversion out of range: {} as {}",
                    a.text(),
                    ty.shown()
                ));
            }
            return Ok(Val::Int(whole as i128));
        }
        Op::Cast => x,
        _ => unreachable!("{op:?} is no operation on one float"),
    };
    Ok(if ty == Ty::F32 {
        Val::F32(value as f32)
    } else {
        Val::F64(value)
    })
}

/// A variable of the function being generated.
#[derive(Copy, Clone, Debug)]
struct Var {
    ty: Ty,
    /// Its value now, and the one it is made with.
    now: Val,
    first: Val,
    param: bool,
    /// Whether an assignment changes it, which a parameter must declare.
    set: bool,
}

/// The function being generated.
struct Scope {
    vars: Vec<Var>,
    /// Whether every variable is a parameter, as in a function of one expression.
    params_only: bool,
    /// How many functions being generated this one is inside.
    depth: u32,
}

impl Scope {
    fn new(params_only: bool, depth: u32) -> Scope {
        Scope {
            vars: Vec::new(),
            params_only,
            depth,
        }
    }

    fn values(&self) -> Vec<Val> {
        self.vars.iter().map(|v| v.now).collect()
    }

    /// A new variable that holds `v`.
    fn hold(&mut self, ty: Ty, v: Val, rng: &mut Xoshiro256) -> Expr {
        let params = self.vars.iter().filter(|v| v.param).count();
        let param = self.params_only || params < MOST_PARAMS && rng.below(2) == 0;
        self.vars.push(Var {
            ty,
            now: v,
            first: v,
            param,
            set: false,
        });
        Expr::Var(self.vars.len() - 1, ty)
    }

    fn full(&self) -> bool {
        let most = if self.params_only {
            MOST_PARAMS
        } else {
            MOST_VARS
        };
        self.vars.len() >= most
    }
}

enum Stmt {
    Print(Expr),
    /// `v = e`, or `v op= e`.
    Set(usize, Option<Op>, Expr),
}

/// A function that prints: its variables and statements.
struct Part {
    vars: Vec<Var>,
    stmts: Vec<Stmt>,
}

/// A conversion from float to integer at an edge.
#[derive(Copy, Clone, Debug)]
struct Edge {
    value: Val,
    from: Ty,
    to: Ty,
}

/// Every edge: both float types and both signs of four powers of two, and one ulp to
/// each side of them, to all the integer types. The limits of each integer type come
/// first, -1 of an unsigned one included: the last value that fits and the first that
/// does not.
fn edges() -> Vec<Edge> {
    let mut out = Vec::new();
    for to in INTS {
        for power in [0, 7, 8, 15, 16, 31, 32, 63, 64] {
            for negative in [false, true] {
                let own = if negative && !to.signed() {
                    power == 0
                } else {
                    [32, 64]
                        .map(|word| to.max(word) + 1)
                        .contains(&(1 << power))
                };
                if !own && !matches!(power, 31 | 32 | 63 | 64) {
                    continue;
                }
                let (single, double) = (2f32.powi(power), 2f64.powi(power));
                for (single, double) in [
                    (single.next_down(), double.next_down()),
                    (single, double),
                    (single.next_up(), double.next_up()),
                ] {
                    let sign = if negative { -1.0 } else { 1.0 };
                    let from_single = (Ty::F32, Val::F32(single * sign as f32));
                    for (from, value) in [from_single, (Ty::F64, Val::F64(double * sign))] {
                        out.push((own, Edge { value, from, to }));
                    }
                }
            }
        }
    }
    // Neighbours in the list are alike, so each part of it is walked in long steps.
    let count = out.len();
    let mut order: Vec<usize> = (0..count).map(|i| i * STEP % count).collect();
    order.sort_by_key(|i| !out[*i].0);
    order.into_iter().map(|i| out[i].1).collect()
}

/// A prime that does not divide the number of edges.
const STEP: usize = 37;

impl GenExpr {
    pub fn new(rng: Xoshiro256) -> GenExpr {
        GenExpr {
            rng,
            funcs: Vec::new(),
            next_id: 0,
            fitting: 0,
            failing: 0,
            programs: 0,
        }
    }

    /// The next program, of `exprs` expressions, the last of which panics.
    ///
    /// # Panics
    ///
    /// If `exprs` is zero.
    pub fn program(&mut self, exprs: usize) -> ExprProgram {
        assert!(
            exprs > 0,
            "a program has at least the expression that panics"
        );
        self.funcs.clear();
        self.next_id = 0;
        self.programs += 1;
        let mut left = exprs - 1;
        let mut edges = EDGES_PER_PROGRAM.min(left / 2);
        let mut stdout = String::new();
        let mut parts = Vec::new();
        while left > 0 || parts.is_empty() {
            let count = left.min(8 + self.pick(18));
            left -= count;
            let mut scope = Scope::new(false, 0);
            let mut stmts = Vec::new();
            for i in 0..count {
                // Spreads the edges evenly over the expressions that are left.
                let e = if self.chance(edges as u64, (left + count - i) as u64) {
                    edges -= 1;
                    self.fitting_edge(&mut scope)
                } else {
                    let ty = self.any_ty();
                    self.grow(&mut scope, ty, 4)
                };
                let value = self
                    .agreed(&e, &scope)
                    .expect("a grown expression has a value");
                let _ = writeln!(stdout, "{}", value.text());
                stmts.push(Stmt::Print(e));
                if self.chance(1, 5) {
                    stmts.extend(self.assignment(&mut scope));
                }
            }
            if left == 0 {
                stmts.push(Stmt::Print(self.last(&mut scope)));
            }
            parts.push(Part {
                vars: scope.vars,
                stmts,
            });
        }
        let stop = self.stop_of(&parts);
        let (source, places) = Printer::print(&parts, &self.funcs);
        let at = places
            .iter()
            .find(|(id, _)| *id == stop.id)
            .map_or(0, |(_, at)| *at);
        let before = &source[..at];
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        ExprProgram {
            panic: ExpectedPanic {
                message: stop.message,
                line: before.matches('\n').count() + 1,
                col: at - line_start + 1,
            },
            source,
            stdout,
            exit: 101,
            exprs,
        }
    }

    /// The panic of the last statement, whose variables hold their last values.
    fn stop_of(&self, parts: &[Part]) -> Stop {
        let part = parts.last().expect("a program has a part");
        let vars: Vec<Val> = part.vars.iter().map(|v| v.now).collect();
        let Some(Stmt::Print(e)) = part.stmts.last() else {
            unreachable!("a program ends with an expression");
        };
        eval(e, &vars, &self.funcs, 64).expect_err("the last expression panics")
    }

    fn pick(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn one_of<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.pick(from.len())]
    }

    fn chance(&mut self, times: u64, of: u64) -> bool {
        self.rng.below(of) < times
    }

    fn any_ty(&mut self) -> Ty {
        match self.pick(20) {
            0..=2 => Ty::Bool,
            3..=5 => Ty::F64,
            6..=7 => Ty::F32,
            _ => self.one_of(&INTS),
        }
    }

    /// The value of `e`, if it is the same for both widths of a pointer.
    fn agreed(&self, e: &Expr, scope: &Scope) -> Option<Val> {
        let vars = scope.values();
        let narrow = eval(e, &vars, &self.funcs, 32).ok()?;
        let wide = eval(e, &vars, &self.funcs, 64).ok()?;
        narrow.same(wide).then_some(wide)
    }

    /// The panic of `e`, if both widths have the same one.
    fn agreed_stop(&self, e: &Expr, scope: &Scope) -> Option<Stop> {
        let vars = scope.values();
        let narrow = eval(e, &vars, &self.funcs, 32).err()?;
        let wide = eval(e, &vars, &self.funcs, 64).err()?;
        (narrow == wide).then_some(wide)
    }

    fn op(&mut self, op: Op, ty: Ty, args: Vec<Expr>) -> Expr {
        self.next_id += 1;
        Expr::Op {
            op,
            ty,
            id: self.next_id,
            args,
        }
    }

    /// A value of `ty`: often small, so that checked operations fit, else at an edge.
    fn value(&mut self, ty: Ty) -> Val {
        match ty {
            Ty::Bool => Val::Bool(self.chance(1, 2)),
            Ty::F32 | Ty::F64 => self.float_value(ty),
            _ => {
                let v = match self.pick(5) {
                    0 | 1 => i128::from(self.rng.below(24)) - 8,
                    2 => i128::from(self.rng.below(2000)) - 1000,
                    _ => i128::from(self.rng.edge_u64()),
                };
                // A variable of a pointer's width holds what fits 32 bits.
                Val::Int(ty.wrap(v, 32))
            }
        }
    }

    fn float_value(&mut self, ty: Ty) -> Val {
        const CHOSEN: [f64; 18] = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            -2.5,
            0.1,
            1e21,
            1e-7,
            123_456_789.125,
            4_503_599_627_370_497.5,
            9_007_199_254_740_993.0,
            16_777_217.0,
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::MAX,
            f64::MIN_POSITIVE,
        ];
        let bits = self.rng.next_u64();
        if ty == Ty::F32 {
            const ENDS: [f32; 3] = [f32::MAX, f32::MIN_POSITIVE, 1e-45];
            return Val::F32(match self.pick(8) {
                0 => f32::from_bits((bits >> 32) as u32),
                1 => self.one_of(&ENDS),
                2 | 3 => (bits % 4000) as f32 / 16.0 - 100.0,
                4 => self.rng.edge_u64() as i64 as f32,
                _ => self.one_of(&CHOSEN) as f32,
            });
        }
        Val::F64(match self.pick(8) {
            0 => f64::from_bits(bits),
            1 => f64::from_bits(bits >> 12),
            2 | 3 => (bits % 4000) as f64 / 16.0 - 100.0,
            4 => self.rng.edge_u64() as i64 as f64,
            5 => self.rng.edge_u64() as f64 / 3.0,
            _ => self.one_of(&CHOSEN),
        })
    }

    /// A variable of `ty`, an old one or a new one.
    fn leaf(&mut self, scope: &mut Scope, ty: Ty) -> Expr {
        let old: Vec<usize> = (0..scope.vars.len())
            .filter(|i| scope.vars[*i].ty == ty)
            .collect();
        if !old.is_empty() && (scope.full() || self.chance(2, 3)) {
            return Expr::Var(self.one_of(&old), ty);
        }
        let value = self.value(ty);
        scope.hold(ty, value, &mut self.rng)
    }

    /// An operand beside one that is not a literal, so it may be one.
    fn beside(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Expr {
        if ty != Ty::Bool && self.chance(1, 4) {
            let value = self.value(ty);
            let finite = !ty.is_float() || value.float().is_finite();
            if finite {
                return Expr::Lit(value, ty);
            }
        }
        self.grow(scope, ty, depth)
    }

    /// An expression of `ty` that has a value, the same on every cell. It is never a
    /// bare literal.
    fn grow(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Expr {
        if depth == 0 || depth < 4 && self.chance(1, 5) {
            return self.leaf(scope, ty);
        }
        for _ in 0..6 {
            let e = match self.pick(12) {
                0 => self.call(scope, ty, depth - 1),
                1 => self.choice(scope, ty, depth - 1),
                2 | 3 => self.converted(scope, ty, depth - 1),
                _ if ty == Ty::Bool => self.truth(scope, depth - 1),
                _ if ty.is_float() => self.float(scope, ty, depth - 1),
                _ => self.integer(scope, ty, depth - 1),
            };
            if let Some(e) = e
                && self.agreed(&e, scope).is_some()
            {
                return e;
            }
        }
        self.leaf(scope, ty)
    }

    /// The first of `ops` on `args` that has a value.
    fn first_that_fits(
        &mut self,
        scope: &Scope,
        ty: Ty,
        ops: &[Op],
        args: Vec<Expr>,
    ) -> Option<Expr> {
        let mut e = self.op(ops[0], ty, args);
        for next in ops {
            if let Expr::Op { op, .. } = &mut e {
                *op = *next;
            }
            if self.agreed(&e, scope).is_some() {
                return Some(e);
            }
        }
        None
    }

    fn integer(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Option<Expr> {
        let a = self.grow(scope, ty, depth);
        match self.pick(14) {
            // A checked operation if it fits, else one of a family that always does.
            0..=5 => {
                let b = self.beside(scope, ty, depth);
                let (op, kind) = self.one_of(&[
                    (Op::Add, Arith::Add),
                    (Op::Sub, Arith::Sub),
                    (Op::Mul, Arith::Mul),
                    (Op::Div, Arith::Sub),
                    (Op::Rem, Arith::Add),
                ]);
                // A divisor of 0 is only ever in a variable.
                let zero = matches!(b, Expr::Lit(Val::Int(0), _));
                let op = if zero { Op::Add } else { op };
                let other = self.one_of(&[
                    Op::Wrapping(kind),
                    Op::Saturating(kind),
                    Op::Overflowing(kind),
                ]);
                let mut args = vec![a, b];
                if !matches!(args[1], Expr::Lit(..)) && self.chance(1, 6) {
                    // `7 - x`: the immediate on the left.
                    args[0] = Expr::Lit(self.value(ty), ty);
                    return self.first_that_fits(scope, ty, &[op, Op::Xor], args);
                }
                self.first_that_fits(scope, ty, &[op, other], args)
            }
            6 | 7 => {
                let b = self.beside(scope, ty, depth);
                let op = self.one_of(&[Op::And, Op::Or, Op::Xor, Op::Min, Op::Max]);
                Some(self.op(op, ty, vec![a, b]))
            }
            8 | 9 => {
                let op = self.one_of(&[Op::Shl, Op::Shr]);
                let n = self.count(scope, ty);
                self.first_that_fits(scope, ty, &[op], vec![a, n])
            }
            10 => {
                let op = self.one_of(&[
                    Op::RotateLeft,
                    Op::RotateRight,
                    Op::Wrapping(Arith::Shl),
                    Op::Wrapping(Arith::Shr),
                    Op::Saturating(Arith::Shl),
                    Op::Saturating(Arith::Shr),
                    Op::Overflowing(Arith::Shl),
                    Op::Overflowing(Arith::Shr),
                ]);
                let n = self.grow(scope, Ty::U32, depth.min(1));
                Some(self.op(op, ty, vec![a, n]))
            }
            11 => {
                let kind = self.one_of(&ARITHS);
                let mut args = vec![a];
                args.extend(self.second(scope, kind, ty, depth));
                args.push(self.beside(scope, ty, depth));
                let fits = self.op(
                    Op::CheckedNull(kind),
                    Ty::Bool,
                    args[..args.len() - 1].to_vec(),
                );
                // Where the operation fits, what stands after `??` may panic.
                if !self.agreed(&fits, scope)?.bool() && self.chance(1, 3) {
                    args.pop();
                    args.push(self.panicking(scope, Some(ty))?);
                }
                Some(self.op(Op::CheckedOr(kind), ty, args))
            }
            12 if ty == Ty::I32 => {
                let of = self.one_of(&INTS);
                let a = self.grow(scope, of, depth);
                let b = self.grow(scope, of, 0);
                Some(self.op(Op::Compare, ty, vec![a, b]))
            }
            _ => {
                let negate = if ty.signed() { Op::Neg } else { Op::Not };
                let op = self.one_of(&[negate, Op::Not, Op::Abs, Op::SwapBytes]);
                let other = Op::Wrapping(Arith::Neg);
                self.first_that_fits(scope, ty, &[op, other], vec![a])
            }
        }
    }

    /// The second operand of a method of `kind`, if it takes one.
    fn second(&mut self, scope: &mut Scope, kind: Arith, ty: Ty, depth: u32) -> Option<Expr> {
        match kind {
            Arith::Neg => None,
            Arith::Shl | Arith::Shr => Some(self.grow(scope, Ty::U32, 0)),
            _ => Some(self.beside(scope, ty, depth)),
        }
    }

    /// A shift count that is in range for `ty`: a literal, or of any integer type.
    fn count(&mut self, scope: &mut Scope, ty: Ty) -> Expr {
        let n = Val::Int(i128::from(self.rng.below(u64::from(ty.bits(32)))));
        if self.chance(1, 3) {
            return Expr::Lit(n, Ty::I32);
        }
        let of = self.one_of(&INTS);
        if self.chance(1, 3) {
            // Its low bits, masked in the program.
            let a = self.grow(scope, of, 1);
            let mask = Expr::Lit(Val::Int(i128::from(ty.bits(32)) - 1), of);
            return self.op(Op::And, of, vec![a, mask]);
        }
        scope.hold(of, n, &mut self.rng)
    }

    fn float(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Option<Expr> {
        let a = self.grow(scope, ty, depth);
        if self.chance(2, 3) {
            let b = self.beside(scope, ty, depth);
            let op = self.one_of(&[
                Op::Add,
                Op::Sub,
                Op::Mul,
                Op::Div,
                Op::Rem,
                Op::Min,
                Op::Max,
            ]);
            let method = matches!(op, Op::Min | Op::Max);
            let swap = !method && self.chance(1, 4);
            return Some(self.op(op, ty, if swap { vec![b, a] } else { vec![a, b] }));
        }
        let op = self.one_of(&[
            Op::Neg,
            Op::Abs,
            Op::Sqrt,
            Op::Floor,
            Op::Ceil,
            Op::Trunc,
            Op::Round,
            Op::Sign,
        ]);
        Some(self.op(op, ty, vec![a]))
    }

    fn truth(&mut self, scope: &mut Scope, depth: u32) -> Option<Expr> {
        const ORDER: [Op; 6] = [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge];
        match self.pick(10) {
            0..=3 => {
                let (ty, other) = (self.one_of(&INTS), self.one_of(&INTS));
                // Two integer types compare by their true values (SPEC 4.6).
                let mixed = ty != other && self.chance(1, 3);
                let (a, b) = if mixed {
                    let a = self.grow(scope, ty, depth);
                    (a, self.grow(scope, other, depth))
                } else {
                    let a = self.grow(scope, ty, depth);
                    (a, self.beside(scope, ty, depth))
                };
                let op = self.one_of(&ORDER);
                Some(self.op(op, Ty::Bool, vec![a, b]))
            }
            4 | 5 => {
                let ty = self.one_of(&[Ty::F32, Ty::F64]);
                let a = self.grow(scope, ty, depth);
                let b = self.beside(scope, ty, depth);
                let op = self.one_of(&ORDER);
                Some(self.op(op, Ty::Bool, vec![a, b]))
            }
            6 => {
                let ty = self.one_of(&INTS);
                let kind = self.one_of(&ARITHS);
                let mut args = vec![self.grow(scope, ty, depth)];
                args.extend(self.second(scope, kind, ty, depth));
                let op = self.one_of(&[Op::CheckedNull(kind), Op::Overflowed(kind)]);
                Some(self.op(op, Ty::Bool, args))
            }
            7 => {
                let (of, op) = if self.chance(1, 3) {
                    (self.one_of(&INTS), Op::IsPowerOfTwo)
                } else {
                    let of = self.one_of(&[Ty::F32, Ty::F64]);
                    (of, self.one_of(&[Op::IsNan, Op::IsFinite, Op::IsInfinite]))
                };
                let a = self.grow(scope, of, depth);
                Some(self.op(op, Ty::Bool, vec![a]))
            }
            8 => {
                let a = self.grow(scope, Ty::Bool, depth);
                Some(self.op(Op::Invert, Ty::Bool, vec![a]))
            }
            _ => {
                let a = self.grow(scope, Ty::Bool, depth);
                let op = self.one_of(&[Op::AndAlso, Op::OrElse]);
                let first = self.agreed(&a, scope)?.bool();
                let skipped = first == (op == Op::OrElse);
                let b = if skipped && self.chance(1, 3) {
                    let panics = self.panicking(scope, None)?;
                    let zero = Expr::Lit(self.plain(panics.ty()), panics.ty());
                    self.op(Op::Lt, Ty::Bool, vec![panics, zero])
                } else {
                    self.grow(scope, Ty::Bool, depth)
                };
                Some(self.op(op, Ty::Bool, vec![a, b]))
            }
        }
    }

    /// A small value of a number type.
    fn plain(&mut self, ty: Ty) -> Val {
        let v = 1 + self.rng.below(9) as u8;
        match ty {
            Ty::F32 => Val::F32(f32::from(v)),
            Ty::F64 => Val::F64(f64::from(v)),
            _ => Val::Int(i128::from(v)),
        }
    }

    /// `c ? a : b`. What is not evaluated may panic.
    fn choice(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Option<Expr> {
        let c = self.grow(scope, Ty::Bool, depth);
        let taken = self.agreed(&c, scope)?.bool();
        let a = self.grow(scope, ty, depth);
        let b = if ty.is_int() && self.chance(1, 3) {
            self.panicking(scope, Some(ty))?
        } else {
            self.beside(scope, ty, depth)
        };
        let args = if taken { vec![c, a, b] } else { vec![c, b, a] };
        Some(self.op(Op::Pick, ty, args))
    }

    /// An expression that ends in a conversion to `ty`.
    fn converted(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Option<Expr> {
        if ty == Ty::Bool {
            return self.truth(scope, depth);
        }
        let from = match self.pick(8) {
            0 if ty.is_int() => Ty::Bool,
            1..=3 => self.one_of(&[Ty::F32, Ty::F64]),
            _ => self.one_of(&INTS),
        };
        if from == ty {
            return None;
        }
        let bits = match ty {
            Ty::F32 => Some((Op::FromBits, Ty::U32)),
            Ty::F64 => Some((Op::FromBits, Ty::U64)),
            Ty::U32 if from == Ty::F32 => Some((Op::ToBits, from)),
            Ty::U64 if from == Ty::F64 => Some((Op::ToBits, from)),
            Ty::U32 if from.is_int() => {
                let op = self.one_of(&[Op::LeadingZeros, Op::TrailingZeros, Op::CountOnes]);
                Some((op, from))
            }
            _ => None,
        };
        if let Some((op, of)) = bits
            && self.chance(1, 3)
        {
            let a = self.grow(scope, of, depth);
            return Some(self.op(op, ty, vec![a]));
        }
        let a = self.grow(scope, from, depth);
        let other = if from.is_int() && ty.is_int() {
            Op::Wrap
        } else {
            Op::Cast
        };
        self.first_that_fits(scope, ty, &[Op::Cast, other], vec![a])
    }

    /// A call of a function that gives a `ty`, an old one or a new one.
    fn call(&mut self, scope: &mut Scope, ty: Ty, depth: u32) -> Option<Expr> {
        let old: Vec<usize> = (0..self.funcs.len())
            .filter(|i| self.funcs[*i].body.ty() == ty)
            .collect();
        let func = if !old.is_empty() && self.chance(2, 3) {
            self.one_of(&old)
        } else if scope.depth < 2 {
            self.function(ty, scope.depth + 1)
        } else {
            return None;
        };
        let params = self.funcs[func].params.clone();
        let args: Vec<Expr> = params
            .iter()
            .map(|ty| self.beside(scope, *ty, depth.min(2)))
            .collect();
        let e = Expr::Call { func, ty, args };
        if self.agreed(&e, scope).is_some() {
            return Some(e);
        }
        let good = self.funcs[func].good.clone();
        let args = good.iter().zip(params).map(|(v, ty)| Expr::Lit(*v, ty));
        Some(Expr::Call {
            func,
            ty,
            args: args.collect(),
        })
    }

    /// Makes a function of one expression, and gives its number.
    fn function(&mut self, ty: Ty, depth: u32) -> usize {
        let mut scope = Scope::new(true, depth);
        let mut body = self.grow(&mut scope, ty, 3);
        let mut used = vec![false; scope.vars.len()];
        body.mark(&mut used);
        let to = renumbered(&used);
        body.rename(&to);
        let kept = || scope.vars.iter().zip(&used).filter(|(_, used)| **used);
        self.funcs.push(Func {
            params: kept().map(|(v, _)| v.ty).collect(),
            good: kept().map(|(v, _)| v.now).collect(),
            body,
        });
        self.funcs.len() - 1
    }

    /// `v = e` or `v op= e` on a variable there already is.
    fn assignment(&mut self, scope: &mut Scope) -> Option<Stmt> {
        if scope.vars.is_empty() {
            return None;
        }
        let i = self.pick(scope.vars.len());
        let ty = scope.vars[i].ty;
        let e = self.grow(scope, ty, 2);
        let mut ops = vec![None];
        if ty != Ty::Bool {
            let number = [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem];
            ops.insert(0, Some(self.one_of(&number)));
        }
        if ty.is_int() {
            let bits = [Op::And, Op::Or, Op::Xor];
            ops.insert(1, Some(self.one_of(&bits)));
        }
        let first = self.pick(ops.len());
        for op in ops.split_off(first) {
            let whole = match op {
                Some(op) => self.op(op, ty, vec![Expr::Var(i, ty), e.clone()]),
                None => e.clone(),
            };
            if let Some(v) = self.agreed(&whole, scope) {
                scope.vars[i].now = v;
                scope.vars[i].set = true;
                return Some(Stmt::Set(i, op, e));
            }
        }
        None
    }

    /// The next conversion at an edge that fits on every cell.
    fn fitting_edge(&mut self, scope: &mut Scope) -> Expr {
        let all = edges();
        loop {
            let edge = all[self.fitting % all.len()];
            self.fitting += 1;
            let v = scope.hold(edge.from, edge.value, &mut self.rng);
            let e = self.op(Op::Cast, edge.to, vec![v]);
            if self.agreed(&e, scope).is_some() {
                return e;
            }
            scope.vars.pop();
        }
    }

    /// The next conversion at an edge that fits on no cell.
    fn failing_edge(&mut self, scope: &mut Scope) -> Expr {
        let all = edges();
        loop {
            let edge = all[self.failing % all.len()];
            self.failing += 1;
            let v = scope.hold(edge.from, edge.value, &mut self.rng);
            let e = self.op(Op::Cast, edge.to, vec![v]);
            if self.agreed_stop(&e, scope).is_some() {
                return e;
            }
            scope.vars.pop();
        }
    }

    /// An operation that panics, of type `ty` or of any number type. Its operands have
    /// values.
    fn panicking(&mut self, scope: &mut Scope, ty: Option<Ty>) -> Option<Expr> {
        for _ in 0..40 {
            let vars = scope.vars.len();
            let ty = ty.unwrap_or_else(|| self.one_of(&INTS));
            let e = self.maybe_panicking(scope, ty);
            if self.agreed_stop(&e, scope).is_some() {
                return Some(e);
            }
            scope.vars.truncate(vars);
        }
        None
    }

    fn maybe_panicking(&mut self, scope: &mut Scope, ty: Ty) -> Expr {
        // The ends of a pointer's type differ from cell to cell, so 32 bits are no use.
        let low = Val::Int(ty.min(64));
        match self.pick(8) {
            0..=2 => {
                let a = self.leaf(scope, ty);
                let b = self.beside(scope, ty, 1);
                let op = self.one_of(&[Op::Add, Op::Sub, Op::Mul]);
                self.op(op, ty, vec![a, b])
            }
            3 => {
                let a = self.grow(scope, ty, 1);
                let zero = scope.hold(ty, Val::Int(0), &mut self.rng);
                let op = self.one_of(&[Op::Div, Op::Rem]);
                self.op(op, ty, vec![a, zero])
            }
            4 if ty.signed() && ty != Ty::Isize => {
                let a = scope.hold(ty, low, &mut self.rng);
                let one = scope.hold(ty, Val::Int(-1), &mut self.rng);
                let op = self.one_of(&[Op::Div, Op::Rem, Op::Mul, Op::Neg, Op::Abs]);
                let two = matches!(op, Op::Div | Op::Rem | Op::Mul);
                self.op(op, ty, if two { vec![a, one] } else { vec![a] })
            }
            5 => {
                let a = self.grow(scope, ty, 1);
                let of = self.one_of(&INTS);
                let bits = i128::from(ty.bits(64));
                let n = self.one_of(&[bits, bits + 1, -1, 2 * bits, 1 << 32, (1 << 32) + 1]);
                let n = scope.hold(of, Val::Int(of.wrap(n, 32)), &mut self.rng);
                let op = self.one_of(&[Op::Shl, Op::Shr]);
                self.op(op, ty, vec![a, n])
            }
            _ => {
                let from = self.one_of(&[Ty::I64, Ty::U64, Ty::I32, Ty::U32, Ty::F32, Ty::F64]);
                let a = self.leaf(scope, from);
                self.op(Op::Cast, ty, vec![a])
            }
        }
    }

    /// The expression a program ends with: one operation in it panics.
    fn last(&mut self, scope: &mut Scope) -> Expr {
        let mut e = if !self.programs.is_multiple_of(3) {
            self.failing_edge(scope)
        } else {
            self.panicking_call(scope)
                .or_else(|| self.panicking(scope, None))
                .unwrap_or_else(|| self.failing_edge(scope))
        };
        // What stands around it never runs.
        for _ in 0..self.pick(3) {
            let ty = e.ty();
            let around = if self.chance(1, 2) {
                let b = self.beside(scope, ty, 1);
                let op = self.one_of(&[Op::Xor, Op::Wrapping(Arith::Add), Op::Lt, Op::Max]);
                let to = if op == Op::Lt { Ty::Bool } else { ty };
                if ty.is_int() {
                    self.op(op, to, vec![e.clone(), b])
                } else {
                    continue;
                }
            } else if ty.is_int() {
                let a = self.grow(scope, ty, 1);
                let op = self.one_of(&[Op::Or, Op::Saturating(Arith::Sub), Op::Ne, Op::Min]);
                let to = if op == Op::Ne { Ty::Bool } else { ty };
                self.op(op, to, vec![a, e.clone()])
            } else {
                continue;
            };
            if self.agreed_stop(&around, scope).is_some() {
                e = around;
            }
        }
        e
    }

    /// A call, with values of its parameters for which the body panics.
    fn panicking_call(&mut self, scope: &mut Scope) -> Option<Expr> {
        if self.funcs.is_empty() || self.chance(1, 2) {
            return None;
        }
        for _ in 0..60 {
            let func = self.pick(self.funcs.len());
            let params = self.funcs[func].params.clone();
            let vars = scope.vars.len();
            let mut args = Vec::new();
            for ty in params {
                let v = self.value(ty);
                args.push(scope.hold(ty, v, &mut self.rng));
            }
            let ty = self.funcs[func].body.ty();
            let e = Expr::Call { func, ty, args };
            if self.agreed_stop(&e, scope).is_some() {
                return Some(e);
            }
            scope.vars.truncate(vars);
        }
        None
    }
}

/// Where each variable goes when the unused ones are left out.
fn renumbered(used: &[bool]) -> Vec<usize> {
    let mut next = 0;
    let mut to = Vec::with_capacity(used.len());
    for used in used {
        to.push(next);
        next += usize::from(*used);
    }
    to
}

/// Writes a program, and notes where each operation starts.
#[derive(Default)]
struct Printer {
    out: String,
    places: Vec<(u32, usize)>,
}

impl Printer {
    fn print(parts: &[Part], funcs: &[Func]) -> (String, Vec<(u32, usize)>) {
        let mut p = Printer::default();
        for (i, part) in parts.iter().enumerate() {
            let args: Vec<String> = part
                .kept()
                .filter(|(_, v)| v.param)
                .map(|(_, v)| v.first.literal(v.ty))
                .collect();
            let _ = writeln!(p.out, "part{i}({});", args.join(", "));
        }
        for (i, part) in parts.iter().enumerate() {
            p.part(i, part);
        }
        for (i, func) in funcs.iter().enumerate() {
            let params: Vec<String> = func
                .params
                .iter()
                .enumerate()
                .map(|(i, ty)| format!("v{i}: {}", ty.name()))
                .collect();
            let ty = func.body.ty().name();
            let _ = write!(
                p.out,
                "\nprivate function g{i}({}): {ty} {{\n  return ",
                params.join(", ")
            );
            p.expr(&func.body);
            p.out.push_str(";\n}\n");
        }
        (p.out, p.places)
    }

    fn part(&mut self, i: usize, part: &Part) {
        let params: Vec<String> = part
            .kept()
            .filter(|(_, v)| v.param)
            .map(|(i, v)| {
                let set = if v.set { "let " } else { "" };
                format!("{set}v{i}: {}", v.ty.name())
            })
            .collect();
        let _ = writeln!(
            self.out,
            "\nprivate function part{i}({}): void {{",
            params.join(", ")
        );
        for (i, v) in part.kept().filter(|(_, v)| !v.param) {
            let value = v.first.literal(v.ty);
            let _ = writeln!(self.out, "  let v{i}: {} = {value};", v.ty.name());
        }
        for stmt in &part.stmts {
            match stmt {
                Stmt::Print(e) => {
                    self.out.push_str("  console.log(");
                    self.expr(e);
                    self.out.push_str(");\n");
                }
                Stmt::Set(i, op, e) => {
                    let sign = op.map_or("", sign);
                    let _ = write!(self.out, "  v{i} {sign}= ");
                    self.expr(e);
                    self.out.push_str(";\n");
                }
            }
        }
        self.out.push_str("}\n");
    }

    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(i, _) => {
                let _ = write!(self.out, "v{i}");
            }
            Expr::Lit(v, ty) => self.out.push_str(&v.literal(*ty)),
            Expr::Call { func, args, .. } => {
                let _ = write!(self.out, "g{func}");
                self.args(args);
            }
            Expr::Op { op, ty, id, args } => self.op(*op, *ty, *id, args),
        }
    }

    fn args(&mut self, args: &[Expr]) {
        self.out.push('(');
        self.list(args);
        self.out.push(')');
    }

    fn list(&mut self, args: &[Expr]) {
        for (i, arg) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.expr(arg);
        }
    }

    /// A panic's place is where its expression starts, without the parentheses around
    /// it.
    fn op(&mut self, op: Op, ty: Ty, id: u32, args: &[Expr]) {
        let method = method(op, ty);
        let alone = method.is_some() && !matches!(op, Op::CheckedOr(_) | Op::CheckedNull(_));
        if !alone {
            self.out.push('(');
        }
        self.places.push((id, self.out.len()));
        match (op, method) {
            (Op::FromBits, Some(name)) => {
                self.out.push_str(&name);
                self.args(args);
            }
            (_, Some(name)) => {
                let last = args.len() - usize::from(matches!(op, Op::CheckedOr(_)));
                self.expr(&args[0]);
                let _ = write!(self.out, ".{name}(");
                // `Ord` takes the other operand by reference.
                if op == Op::Compare {
                    self.out.push('&');
                }
                self.list(&args[1..last]);
                self.out.push(')');
                match op {
                    Op::CheckedOr(_) => {
                        self.out.push_str(" ?? ");
                        self.expr(&args[last]);
                    }
                    Op::CheckedNull(_) => self.out.push_str(" == null"),
                    Op::Overflowing(_) => self.out.push_str(".value"),
                    Op::Overflowed(_) => self.out.push_str(".overflowed"),
                    _ => {}
                }
            }
            (Op::Cast, None) => {
                self.expr(&args[0]);
                let _ = write!(self.out, " as {}", ty.name());
            }
            (Op::Pick, None) => {
                self.expr(&args[0]);
                self.out.push_str(" ? ");
                self.expr(&args[1]);
                self.out.push_str(" : ");
                self.expr(&args[2]);
            }
            (_, None) if args.len() == 1 => {
                self.out.push_str(sign(op));
                self.expr(&args[0]);
            }
            (_, None) => {
                self.expr(&args[0]);
                let _ = write!(self.out, " {} ", sign(op));
                self.expr(&args[1]);
            }
        }
        if !alone {
            self.out.push(')');
        }
    }
}

impl Part {
    /// The variables that some statement uses, with their numbers.
    fn kept(&self) -> impl Iterator<Item = (usize, &Var)> {
        let mut used = vec![false; self.vars.len()];
        for stmt in &self.stmts {
            match stmt {
                Stmt::Print(e) => e.mark(&mut used),
                Stmt::Set(i, _, e) => {
                    used[*i] = true;
                    e.mark(&mut used);
                }
            }
        }
        self.vars
            .iter()
            .enumerate()
            .zip(used)
            .filter_map(|(var, used)| used.then_some(var))
    }
}

/// The operator of an operation that is written with one.
fn sign(op: Op) -> &'static str {
    match op {
        Op::Add => "+",
        Op::Sub | Op::Neg => "-",
        Op::Mul => "*",
        Op::Div => "/",
        Op::Rem => "%",
        Op::And => "&",
        Op::Or => "|",
        Op::Xor => "^",
        Op::Not => "~",
        Op::Shl => "<<",
        Op::Shr => ">>",
        Op::Eq => "==",
        Op::Ne => "!=",
        Op::Lt => "<",
        Op::Le => "<=",
        Op::Gt => ">",
        Op::Ge => ">=",
        Op::AndAlso => "&&",
        Op::OrElse => "||",
        Op::Invert => "!",
        _ => unreachable!("{op:?} has no operator"),
    }
}

/// The method of an operation that is written as a call and gives a `ty`.
fn method(op: Op, ty: Ty) -> Option<String> {
    let name = match op {
        Op::Wrapping(kind) => format!("wrapping{}", kind.name()),
        Op::Saturating(kind) => format!("saturating{}", kind.name()),
        Op::CheckedOr(kind) | Op::CheckedNull(kind) => format!("checked{}", kind.name()),
        Op::Overflowing(kind) | Op::Overflowed(kind) => format!("overflowing{}", kind.name()),
        Op::Wrap => format!("wrap<{}>", ty.name()),
        Op::FromBits => format!("{}.fromBits", ty.name()),
        _ => {
            let name = match op {
                Op::Min => "min",
                Op::Max => "max",
                Op::Abs => "abs",
                Op::RotateLeft => "rotateLeft",
                Op::RotateRight => "rotateRight",
                Op::SwapBytes => "swapBytes",
                Op::LeadingZeros => "leadingZeros",
                Op::TrailingZeros => "trailingZeros",
                Op::CountOnes => "countOnes",
                Op::IsPowerOfTwo => "isPowerOfTwo",
                Op::Compare => "compare",
                Op::Sqrt => "sqrt",
                Op::Floor => "floor",
                Op::Ceil => "ceil",
                Op::Trunc => "trunc",
                Op::Round => "round",
                Op::Sign => "sign",
                Op::IsNan => "isNaN",
                Op::IsFinite => "isFinite",
                Op::IsInfinite => "isInfinite",
                Op::ToBits => "toBits",
                _ => return None,
            };
            name.to_owned()
        }
    };
    Some(name)
}
