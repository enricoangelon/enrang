//! Monomorphisation (ARCHITECTURE 2.6, A:586-656; M4 plan b).
#![forbid(unsafe_code)]

mod display;
mod emit;
mod forms;
mod glue;
mod lower;
mod program;
mod reach;
mod resolve;
mod shape;
mod statics;
mod strform;
mod subst;
mod tables;
mod testglue;
mod worklist;

pub use program::*;
pub use worklist::{BodyProvider, MonoError, Root, monomorphise};
