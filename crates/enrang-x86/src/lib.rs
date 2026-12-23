//! The x86 encoder and assembler (ARCHITECTURE 7.12-7.14): one table of forms, each
//! with the features it needs, read by the compiler's own code and by inline
//! assembly alike.
#![forbid(unsafe_code)]

mod assembler;
mod encode;
mod form;
mod forms;
mod inline;
mod mnemonic;
mod operand;
mod print;

pub use assembler::{
    Assembler, CodeBlob, EmitError, Fixup, FixupKind, LayoutError, Prefix, Record, UNBOUND,
};
pub use encode::select;
pub use form::{Form, Kind, forms};
pub use inline::{Inline, InlineError, InlineErrorKind, InlineOptions, Symbols, parse_inline};
pub use mnemonic::Mnemonic;
pub use operand::{Cond, HighReg, Label, Mem, MemSize, Mode, Operand, SegReg, SymbolRef, Width};
pub use print::Names;
