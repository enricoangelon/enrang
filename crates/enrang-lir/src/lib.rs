//! The low-level form between MIR and machine code (ARCHITECTURE 7.2): what the
//! target can execute, over virtual registers and frame slots, with its text form,
//! verifier, simplifier and register allocators.
#![forbid(unsafe_code)]

mod abi;
mod alloc;
mod inst;
mod live;
mod parse;
mod print;
mod simplify;
mod slots;
mod verify;

pub use abi::{ArgLoc, assign};
pub use enrang_target::{Cond, Width};

pub use alloc::{AllocMode, Allocation, Loc, allocate, arg_class};
pub use inst::*;
pub use live::{BitSet, Liveness, liveness, step};
pub use parse::parse;
pub use print::{Names, print};
pub use simplify::simplify;
pub use slots::fill_unwritten;
pub use verify::{LirError, verify};
