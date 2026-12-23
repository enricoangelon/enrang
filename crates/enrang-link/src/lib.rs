//! Puts the pieces of a program at their addresses (ARCHITECTURE 9.1): order,
//! removal of what nothing refers to, and relocation.
#![forbid(unsafe_code)]

mod image;
mod object;

pub use image::{LinkError, LinkedImage, PlacedSection, PlacedSymbol, SPAN_MAX, Segment, link};
pub use object::{
    LinkerSym, Object, Piece, PieceId, Place, Reloc, RelocKind, Section, SymId, SymbolDef,
};
