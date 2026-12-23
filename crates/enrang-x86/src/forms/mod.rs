//! The form table, one file per family. `form.rs` says how to read a row.
//!
//! Where two forms of an instruction are equally short, the row that comes first wins,
//! and it is the one GAS picks.

use crate::form::Row;

mod alu;
mod bits;
mod data;
mod flow;
mod sse;
mod stack;
mod string;
mod system;
mod x87;

/// Every row, and whether only the compiler's own code may use it.
pub(crate) const FAMILIES: &[(&[Row], bool)] = &[
    (alu::BINARY, false),
    (alu::OTHER, false),
    (bits::SHIFTS, false),
    (bits::TESTS, false),
    (bits::OTHER, false),
    (bits::SET, false),
    (data::MOVES, false),
    (data::CMOVCC, false),
    (stack::ROWS, false),
    (flow::ROWS, false),
    (flow::JUMPS, false),
    (string::ROWS, false),
    (system::ROWS, false),
    (sse::ARITHMETIC, false),
    (sse::OTHER, false),
    (x87::PROBES, false),
    (x87::ARITHMETIC, true),
    (x87::STACK_ARITHMETIC, true),
];

/// Calls `$rows` with each condition and its number.
macro_rules! per_condition {
    ($rows:ident) => {
        $rows! {
            O 0, No 1, B 2, Ae 3, E 4, Ne 5, Be 6, A 7,
            S 8, Ns 9, P 10, Np 11, L 12, Ge 13, Le 14, G 15,
        }
    };
}

pub(crate) use per_condition;
