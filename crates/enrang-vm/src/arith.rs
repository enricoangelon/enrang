//! Integer and float operations, the panics of the checked ones, casts, and the
//! text of a number in a panic (M4 plan c.4; SPEC 9.2, S:1497-1501, S:1526-1531).
//!
//! An integer is its low bits, zero-extended to 64; [`wide`] reads it by its type.

use std::cmp::Ordering;

use enrang_mir::{BinOp, CheckedOp, UnOp};

use crate::code::{Cast, Num};

/// An integer's value, sign-extended when its type is signed.
pub fn wide(bits: u64, num: Num) -> i128 {
    match num {
        Num::Int {
            bits: n,
            signed: true,
        } => {
            let shift = 64 - u32::from(n);
            i128::from(((bits << shift) as i64) >> shift)
        }
        _ => i128::from(bits),
    }
}

/// The low bits of `v` at an integer type's width.
pub fn low(v: i128, num: Num) -> u64 {
    match num {
        Num::Int { bits, .. } | Num::Ptr { bits } if bits < 64 => v as u64 & ((1 << bits) - 1),
        _ => v as u64,
    }
}

fn float(bits: u64, num: Num) -> f64 {
    match num {
        Num::F32 => f64::from(f32::from_bits(bits as u32)),
        _ => f64::from_bits(bits),
    }
}

fn compare(op: BinOp, o: Option<Ordering>) -> Option<bool> {
    use Ordering::{Equal, Greater, Less};
    Some(match op {
        BinOp::Eq => o == Some(Equal),
        BinOp::Ne => o != Some(Equal),
        BinOp::Lt => o == Some(Less),
        BinOp::Le => matches!(o, Some(Less | Equal)),
        BinOp::Gt => o == Some(Greater),
        BinOp::Ge => matches!(o, Some(Greater | Equal)),
        _ => return None,
    })
}

/// A wrapping operation or a comparison; `None` where the type has no such one.
pub fn binary(op: BinOp, num: Num, a: u64, b: u64, shift: Num) -> Option<u64> {
    match num {
        Num::F32 | Num::F64 => return float_binary(op, num, a, b),
        _ if op.is_comparison() => {
            let o = wide(a, num).cmp(&wide(b, num));
            return compare(op, Some(o)).map(u64::from);
        }
        _ => {}
    }
    let (x, y) = (wide(a, num), wide(b, num));
    let width = num.size() as i128 * 8;
    let by = wide(b, shift).rem_euclid(width) as u32;
    let v = match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x.wrapping_mul(y),
        BinOp::Shl => x << by,
        BinOp::Shr => x >> by,
        BinOp::Ushr => i128::from(a) >> by,
        BinOp::BitAnd => x & y,
        BinOp::BitOr => x | y,
        BinOp::BitXor => x ^ y,
        _ => return None,
    };
    Some(low(v, num))
}

fn float_binary(op: BinOp, num: Num, a: u64, b: u64) -> Option<u64> {
    let (x, y) = (float(a, num), float(b, num));
    if op.is_comparison() {
        return compare(op, x.partial_cmp(&y)).map(u64::from);
    }
    if num == Num::F32 {
        let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
        let v = match op {
            BinOp::Add => x + y,
            BinOp::Sub => x - y,
            BinOp::Mul => x * y,
            BinOp::Div => x / y,
            BinOp::Rem => x % y,
            _ => return None,
        };
        return Some(u64::from(v.to_bits()));
    }
    let v = match op {
        BinOp::Add => x + y,
        BinOp::Sub => x - y,
        BinOp::Mul => x * y,
        BinOp::Div => x / y,
        BinOp::Rem => x % y,
        _ => return None,
    };
    Some(v.to_bits())
}

fn fits(v: i128, num: Num) -> bool {
    wide(low(v, num), num) == v
}

/// An operation that panics where its result has no value (S:1497-1499).
pub fn checked(op: CheckedOp, num: Num, a: u64, b: u64, shift: Num) -> Result<u64, String> {
    let (x, y) = (wide(a, num), wide(b, num));
    let whole = |v: Option<i128>, sign: &str| match v.filter(|&v| fits(v, num)) {
        Some(v) => Ok(low(v, num)),
        None => Err(format!("integer overflow: {x} {sign} {y}")),
    };
    let by = || {
        let (n, width) = (wide(b, shift), num.size() as i128 * 8);
        match (0..width).contains(&n) {
            true => Ok(n as u32),
            false => Err(format!("shift count {n} out of range for {width} bits")),
        }
    };
    match op {
        CheckedOp::Add => whole(x.checked_add(y), "+"),
        CheckedOp::Sub => whole(x.checked_sub(y), "-"),
        CheckedOp::Mul => whole(x.checked_mul(y), "*"),
        CheckedOp::Div | CheckedOp::Rem if y == 0 => Err("division by zero".to_owned()),
        CheckedOp::Div => whole(x.checked_div(y), "/"),
        // `MIN % -1` has a value and still panics, as the division would (S:1499).
        CheckedOp::Rem if !fits(x / y, num) => Err(format!("integer overflow: {x} / {y}")),
        CheckedOp::Rem => Ok(low(x % y, num)),
        CheckedOp::Shl => Ok(low(x << by()?, num)),
        CheckedOp::Shr => Ok(low(x >> by()?, num)),
        CheckedOp::Ushr => Ok(a >> by()?),
    }
}

pub fn unary(op: UnOp, num: Num, a: u64) -> Option<u64> {
    match (op, num) {
        (UnOp::Not, Num::Bool) => Some(a ^ 1),
        (UnOp::BitNot, Num::Int { .. }) => Some(low(i128::from(!a), num)),
        (UnOp::Neg, Num::F32) => Some(a ^ 1 << 31),
        (UnOp::Neg, Num::F64) => Some(a ^ 1 << 63),
        _ => None,
    }
}

pub fn checked_neg(num: Num, a: u64) -> Result<u64, String> {
    let v = wide(a, num);
    match fits(-v, num) {
        true => Ok(low(-v, num)),
        false => Err(format!("integer overflow: neg {v}")),
    }
}

/// A cast that needs no memory; `name` is the target type's.
pub fn cast(c: &Cast, a: u64, name: &str) -> Result<u64, String> {
    let refuse = |v: String| Err(format!("conversion out of range: {v} as {name}"));
    let from_f64 = |v: f64, to: Num| match to {
        Num::F32 => u64::from((v as f32).to_bits()),
        _ => v.to_bits(),
    };
    Ok(match c {
        Cast::Int { from, to } => {
            let v = wide(a, *from);
            match fits(v, *to) {
                true => low(v, *to),
                false => return refuse(v.to_string()),
            }
        }
        Cast::Wrap { from, to } => low(wide(a, *from), *to),
        Cast::IntToFloat { from, to } => match to {
            // Straight to the narrower type: through `f64` it would round twice.
            Num::F32 => u64::from((wide(a, *from) as f32).to_bits()),
            _ => (wide(a, *from) as f64).to_bits(),
        },
        Cast::FloatToFloat { from, to } => from_f64(float(a, *from), *to),
        Cast::FloatToInt { from, to } => {
            let v = float(a, *from);
            let whole = v.trunc();
            // Every value of a type of 64 bits is below 2^64, so `i128` holds it.
            match v.is_finite() && whole.abs() < 2f64.powi(100) && fits(whole as i128, *to) {
                true => low(whole as i128, *to),
                false => return refuse(float_text(a, *from)),
            }
        }
        Cast::Enum { cases, to } => {
            let case = cases.iter().find(|c| c.0 == a);
            let v = case.map_or(0, |c| c.1);
            match fits(v, *to) {
                true => low(v, *to),
                false => return refuse(v.to_string()),
            }
        }
        Cast::Bits | Cast::RawToUsize | Cast::UsizeToRaw => a,
    })
}

/// A float as JavaScript prints it, the shortest digits that read back the same
/// (S:1399).
pub fn float_text(bits: u64, num: Num) -> String {
    let v = float(bits, num);
    if v.is_nan() {
        return "NaN".to_owned();
    }
    let sign = if v.is_sign_negative() { "-" } else { "" };
    if v.is_infinite() {
        return format!("{sign}Infinity");
    }
    let text = match num {
        Num::F32 => format!("{:e}", f32::from_bits(bits as u32).abs()),
        _ => format!("{:e}", v.abs()),
    };
    let (mantissa, exp) = text.split_once('e').expect("an exponent");
    let digits: String = mantissa.chars().filter(|c| *c != '.').collect();
    let point = exp.parse::<i32>().expect("a number") + 1;
    let count = digits.len() as i32;
    let body = match point {
        _ if v == 0.0 => "0".to_owned(),
        p if (count..=21).contains(&p) => digits + &"0".repeat((p - count) as usize),
        p if (1..=21).contains(&p) => {
            let (whole, part) = digits.split_at(p as usize);
            format!("{whole}.{part}")
        }
        p if (-5..=0).contains(&p) => format!("0.{}{digits}", "0".repeat(-p as usize)),
        p => {
            let (first, rest) = digits.split_at(1);
            let dot = if rest.is_empty() { "" } else { "." };
            format!("{first}{dot}{rest}e{:+}", p - 1)
        }
    };
    format!("{sign}{body}")
}
