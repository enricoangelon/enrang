//! `.enr.trace` (ARCHITECTURE 7.8): where each call that a stack can show returns to,
//! for the program itself to read when it panics. `lib/core/trace.en` has the format.

use std::collections::HashMap;

use enrang_link::{Piece, Reloc, RelocKind, Section, SymId};
use enrang_lir::{SrcLoc, Sym};
use enrang_mono::MonoProgram;
use enrang_target::TraceLevel;

use crate::symbols::Symbols;

/// A function's part of the table; one with no name is the library's.
pub struct Function {
    pub sym: Sym,
    pub name: Option<String>,
    pub returns: Vec<Return>,
}

/// Where a call returns to, from the start of its function.
#[derive(Copy, Clone, Debug)]
pub struct Return {
    pub offset: u32,
    pub loc: SrcLoc,
    /// Whether it is the call of a failed check, which comes back to nothing.
    pub panics: bool,
}

/// Texts with a zero after each, every one once.
struct Texts {
    bytes: Vec<u8>,
    at: HashMap<String, u32>,
}

impl Texts {
    fn add(&mut self, text: &str) -> u32 {
        if let Some(&at) = self.at.get(text) {
            return at;
        }
        let at = self.bytes.len() as u32;
        self.bytes.extend(text.bytes().filter(|&b| b != 0));
        self.bytes.push(0);
        self.at.insert(text.to_owned(), at);
        at
    }
}

fn uleb(out: &mut Vec<u8>, mut n: u32) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

pub fn table(m: &MonoProgram, syms: &Symbols, functions: &[Function], level: TraceLevel) -> Piece {
    let mut texts = Texts {
        bytes: vec![0],
        at: HashMap::new(),
    };
    let mut files: Vec<u32> = Vec::new();
    let mut sites = Vec::new();
    let mut starts: Vec<(Sym, u32)> = Vec::new();
    for f in functions {
        let Some(name) = &f.name else {
            // Of functions with no name in a row, the first stands for all.
            if starts.last().is_none_or(|s| s.1 != 0) {
                starts.push((f.sym, 0));
                uleb(&mut sites, 0);
            }
            continue;
        };
        starts.push((f.sym, texts.add(name)));
        let shown = |r: &&Return| level == TraceLevel::Full || r.panics;
        let returns: Vec<&Return> = f.returns.iter().filter(shown).collect();
        uleb(&mut sites, returns.len() as u32);
        let (mut offset, mut line) = (0, 0);
        for r in returns {
            let span = syms.spans.list[r.loc.index()];
            let (at, column, file) = if span.is_dummy() {
                (0, 0, "")
            } else {
                let at = m.map.loc(span.lo);
                (
                    at.line,
                    at.col,
                    &*m.map.file_of(span.lo).path.to_string_lossy(),
                )
            };
            let file = texts.add(file);
            let file = files.iter().position(|&f| f == file).unwrap_or_else(|| {
                files.push(file);
                files.len() - 1
            });
            let by = at as i32 - line;
            uleb(&mut sites, r.offset - offset);
            uleb(&mut sites, (by << 1 ^ by >> 31) as u32);
            uleb(&mut sites, column);
            uleb(&mut sites, file as u32);
            (offset, line) = (r.offset, at as i32);
        }
    }
    // The files' names are read as words.
    sites.resize(sites.len().next_multiple_of(4), 0);
    let first_site = 16 + 8 * starts.len();
    let first_file = first_site + sites.len();
    let first_text = (first_file + 4 * files.len()) as u32;
    let mut bytes = b"ENRT".to_vec();
    for n in [starts.len(), first_site, first_file] {
        bytes.extend((n as u32).to_le_bytes());
    }
    let mut relocs = Vec::new();
    for (sym, name) in starts {
        relocs.push(Reloc {
            offset: bytes.len() as u32,
            kind: RelocKind::TextOff32,
            sym: SymId(sym.0),
            addend: 0,
        });
        bytes.extend([0; 4]);
        let name = if name == 0 { 0 } else { first_text + name };
        bytes.extend(name.to_le_bytes());
    }
    bytes.extend(sites);
    for file in files {
        bytes.extend((first_text + file).to_le_bytes());
    }
    bytes.extend(texts.bytes);
    Piece {
        section: Section::Trace,
        align: 4,
        bytes,
        zeros: 0,
        relocs,
    }
}
