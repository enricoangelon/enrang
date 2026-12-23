//! Machine code for a mono program (ARCHITECTURE 7): each function that the entry
//! reaches goes from MIR to LIR, its values to registers, and out as the bytes of a
//! piece for the linker. Only `x86_64` so far.
#![forbid(unsafe_code)]

mod emit;
mod levels;
mod lower;
mod probe;
mod symbols;
mod trace;

use std::collections::{BTreeMap, BTreeSet};

use enrang_hir::LangItem;
use enrang_link::{
    LinkerSym, Object, Piece, PieceId, Place, Reloc, RelocKind, Section, SymId, SymbolDef,
};
use enrang_lir::{AllocMode, LirFn, Sym, allocate, print, simplify, verify};
use enrang_mir::{InstanceId, StaticId};
use enrang_mono::MonoProgram;
use enrang_target::{Reg, TraceLevel, Width};
use enrang_x86::{Assembler, CodeBlob, FixupKind, Mem, Mnemonic, Mode, Names, Operand, SymbolRef};

pub use levels::check_levels;
pub use probe::probe_at;
use symbols::{Named, Symbols};

/// Something this compiler did wrong, not the program.
pub type Res<T> = Result<T, String>;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct CodegenOptions {
    /// Whether to run the simplifier (`--opt=1`).
    pub simplify: bool,
    pub regalloc: AllocMode,
    /// Whether the program tells at its end what it allocated.
    pub alloc_stats: bool,
    /// Whether the program tells which of its blocks run (TESTING 18).
    pub probes: bool,
}

impl Default for CodegenOptions {
    fn default() -> CodegenOptions {
        CodegenOptions {
            simplify: true,
            regalloc: AllocMode::Linear,
            alloc_stats: false,
            probes: false,
        }
    }
}

/// The program as pieces for the linker.
pub fn generate(m: &MonoProgram, options: &CodegenOptions) -> Res<Object> {
    let mut g = Generator::new(m, options);
    g.run()?;
    Ok(g.object())
}

/// What a listing has of each function.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Listing {
    /// As `--emit=lir` prints it.
    Lir,
    /// Its instructions, as `as` reads them (`--emit=asm`).
    Asm,
}

/// Every function of the program, in the order they have in it.
pub fn listing(m: &MonoProgram, options: &CodegenOptions, of: Listing) -> Res<String> {
    let mut g = Generator::new(m, options);
    g.listing = Some(of);
    if of == Listing::Asm {
        g.text.push_str(".intel_syntax noprefix\n");
    }
    g.run()?;
    Ok(g.text)
}

struct Generator<'a> {
    m: &'a MonoProgram,
    options: &'a CodegenOptions,
    syms: Symbols,
    pieces: Vec<Piece>,
    /// Where each symbol that something refers to is, by its number.
    places: BTreeMap<u32, Place>,
    functions: Vec<trace::Function>,
    listing: Option<Listing>,
    /// The listing so far.
    text: String,
}

impl<'a> Generator<'a> {
    fn new(m: &'a MonoProgram, options: &'a CodegenOptions) -> Generator<'a> {
        Generator {
            m,
            options,
            syms: Symbols::new(),
            pieces: Vec::new(),
            places: BTreeMap::new(),
            functions: Vec::new(),
            listing: None,
            text: String::new(),
        }
    }

    /// Makes `_start` and then what the pieces made so far refer to, that named first
    /// first. What only simplified code named is not made.
    fn run(&mut self) -> Res<()> {
        let start = self.syms.sym(Named::Start);
        let mut wanted = BTreeSet::from([start.0]);
        while let Some(number) = wanted.pop_first() {
            let sym = Sym(number);
            let piece = match self.syms.named.list[sym.index()].clone() {
                Named::Linker(place) => {
                    self.places.insert(number, Place::Linker(place));
                    continue;
                }
                Named::Start => self.start(sym)?,
                Named::Inst(i) => (self.function(sym, i))
                    .map_err(|e| format!("{e}, in `{}`", symbols::inst_name(self.m, i)))?,
                Named::Static(s) => self.data(s),
                Named::Probe => self.probe(sym)?,
                Named::Probed => self.probed(),
                Named::Text(text) => {
                    let mut bytes = vec![0; 8];
                    bytes.extend((text.len() as u64).to_le_bytes());
                    bytes.extend(text.as_bytes());
                    Piece {
                        section: Section::Rodata,
                        align: 8,
                        bytes,
                        zeros: 0,
                        relocs: vec![address(0, sym, 16)],
                    }
                }
            };
            let id = PieceId(self.pieces.len() as u32);
            self.places.insert(number, Place::Piece(id, 0));
            let named = piece.relocs.iter().map(|r| r.sym.0);
            wanted.extend(named.filter(|n| !self.places.contains_key(n)));
            self.pieces.push(piece);
        }
        if self.m.target.trace != TraceLevel::None {
            let table = trace::table(self.m, &self.syms, &self.functions, self.m.target.trace);
            self.pieces.push(table);
        }
        Ok(())
    }

    /// The pieces, with the symbols that have a place numbered one after the other.
    fn object(mut self) -> Object {
        let numbers: BTreeMap<u32, u32> = self.places.keys().copied().zip(0..).collect();
        for reloc in self.pieces.iter_mut().flat_map(|p| &mut p.relocs) {
            reloc.sym = SymId(numbers[&reloc.sym.0]);
        }
        let symbols = (self.places.iter())
            .map(|(&n, &place)| SymbolDef {
                name: self.syms.name(self.m, Sym(n)),
                place,
            })
            .collect();
        Object {
            symbols,
            pieces: self.pieces,
            entry: SymId(0),
        }
    }

    /// Where the system enters: the first frame, of no function, and the call of
    /// `os_start`, which does not return.
    fn start(&mut self, sym: Sym) -> Res<Piece> {
        let main = self.syms.helper(self.m, LangItem::OsStart)?;
        let mode = Mode::M64;
        let mut asm = Assembler::new(mode, self.m.target.allowed);
        let q = |r| Operand::Reg(r, Width::Q);
        let d = |r| Operand::Reg(r, Width::D);
        let mut at = |s: LinkerSym| {
            let sym = self.syms.sym(Named::Linker(s));
            Operand::Mem(Mem::sym(mode, SymbolRef(sym.0), 0))
        };
        let table = match self.m.target.trace {
            TraceLevel::None => (Mnemonic::Xor, d(Reg::Si), d(Reg::Si)),
            _ => {
                let table = at(LinkerSym::Start(Section::Trace));
                (Mnemonic::Lea, q(Reg::Si), table)
            }
        };
        let stats = Operand::Imm(i64::from(self.options.alloc_stats));
        for (m, a, b) in [
            (Mnemonic::Xor, d(Reg::Bp), d(Reg::Bp)),
            (Mnemonic::Mov, q(Reg::Di), q(Reg::Sp)),
            table,
            (
                Mnemonic::Lea,
                q(Reg::Dx),
                at(LinkerSym::Start(Section::Text)),
            ),
            (Mnemonic::Mov, d(Reg::Cx), stats),
            (Mnemonic::And, q(Reg::Sp), Operand::Imm(-16)),
        ] {
            asm.emit(m, &[a, b]).map_err(|e| format!("{e:?}"))?;
        }
        asm.call_sym(SymbolRef(main.0));
        asm.emit(Mnemonic::Int3, &[])
            .map_err(|e| format!("{e:?}"))?;
        self.functions.push(trace::Function {
            sym,
            name: None,
            returns: Vec::new(),
        });
        self.code(sym, asm.finish())
    }

    fn function(&mut self, sym: Sym, i: InstanceId) -> Res<Piece> {
        let first = self.options.probes.then(|| probe::first(self.m, i));
        let mut f = lower::lower(self.m, &mut self.syms, i, first)?;
        self.check(&f, "lowering")?;
        if self.options.simplify {
            simplify(&mut f);
            self.check(&f, "simplifying")?;
        }
        if self.listing == Some(Listing::Lir) {
            self.text.push_str(&self.print(&f));
        }
        let spec = &self.m.target;
        let a = allocate(&f, &spec.cc, self.options.regalloc);
        let made = emit::emit(&f, &a, spec)?;
        self.functions.push(trace::Function {
            sym,
            name: self.m.names[i].clone(),
            returns: made.returns,
        });
        let mut piece = self.code(sym, made.blob)?;
        piece.align = piece.align.max(made.align);
        Ok(piece)
    }

    /// A function's code as a piece, which starts where a line of the cache may.
    fn code(&mut self, sym: Sym, blob: CodeBlob) -> Res<Piece> {
        if self.listing == Some(Listing::Asm) {
            let name = |s: u32| format!("{:?}", self.syms.name(self.m, Sym(s)));
            let names = Names {
                symbol: &|s| name(s.0),
                places: &format!(".L{}.", sym.0),
            };
            let text = format!("\n{}:\n{}", name(sym.0), blob.text(&names));
            self.text.push_str(&text);
        }
        let relocs = blob.fixups.iter().map(|f| {
            let kind = match f.kind {
                FixupKind::Abs32 => RelocKind::Abs32,
                FixupKind::Abs64 => RelocKind::Abs64,
                FixupKind::Rel32 => RelocKind::Rel32,
                FixupKind::RipRel32 { trailing } => RelocKind::RipRel32 { trailing },
                kind => return Err(format!("a fixup of kind {kind:?} in 64-bit code")),
            };
            Ok(Reloc {
                offset: f.offset,
                kind,
                sym: SymId(f.sym.0),
                addend: f.addend,
            })
        });
        Ok(Piece {
            section: Section::Text,
            align: 16,
            relocs: relocs.collect::<Res<_>>()?,
            zeros: 0,
            bytes: blob.bytes,
        })
    }

    fn check(&self, f: &LirFn, after: &str) -> Res<()> {
        verify(f).map_err(|errors| {
            let errors: Vec<String> = errors.iter().map(|e| e.to_string()).collect();
            let text = self.print(f);
            format!("bad LIR after {after}: {}\n{text}", errors.join("; "))
        })
    }

    fn print(&self, f: &LirFn) -> String {
        let sym = |s: Sym| self.syms.name(self.m, s);
        print(f, &sym)
    }

    fn data(&mut self, s: StaticId) -> Piece {
        let def = &self.m.statics[s];
        let relocs: Vec<Reloc> = (def.relocs.iter())
            .map(|&(at, to)| {
                let named = match to {
                    enrang_mono::Reloc::Static(s) => Named::Static(s),
                    enrang_mono::Reloc::Inst(i) => Named::Inst(i),
                };
                let sym = self.syms.sym(named);
                // What the bytes hold is added to the address.
                let word = &def.bytes[at as usize..at as usize + 8];
                let addend = u64::from_le_bytes(word.try_into().expect("8 bytes"));
                address(at, sym, addend as i64)
            })
            .collect();
        let empty = !def.rodata && relocs.is_empty() && def.bytes.iter().all(|&b| b == 0);
        let section = match (def.rodata, empty) {
            (true, _) => Section::Rodata,
            (_, true) => Section::Bss,
            _ => Section::Data,
        };
        Piece {
            section,
            align: def.align as u32,
            zeros: if empty { def.bytes.len() as u64 } else { 0 },
            bytes: if empty { Vec::new() } else { def.bytes.clone() },
            relocs,
        }
    }
}

fn address(offset: u32, sym: Sym, addend: i64) -> Reloc {
    Reloc {
        offset,
        kind: RelocKind::Abs64,
        sym: SymId(sym.0),
        addend,
    }
}
