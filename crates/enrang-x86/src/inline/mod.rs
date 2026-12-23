//! Inline assembly (SPEC 7.4 and 7.5, ARCHITECTURE 7.13): a template in Intel syntax,
//! read into the instructions of the same table the compiler's own code uses.
//!
//! [`parse_inline`] finds everything that can be wrong with a template, for it also lays
//! the code out once. So [`Assembler::inline`] has no error to give, and checking a
//! template needs no code generation.

mod names;
mod parse;
mod tokens;

use std::ops::Range;

use enrang_target::FeatureSet;

use crate::assembler::{Assembler, Count, FixupKind, Prefix};
use crate::encode::Refusal;
use crate::mnemonic::Mnemonic;
use crate::operand::{Label, Mode, Operand, SymbolRef};

pub use parse::parse_inline;

/// Gives the symbol a name stands for, if any.
pub type Symbols<'a> = &'a dyn Fn(&str) -> Option<SymbolRef>;

/// What a template may do.
#[derive(Copy, Clone)]
pub struct InlineOptions<'a> {
    pub mode: Mode,
    /// The features its instructions may need.
    pub allowed: FeatureSet,
    /// Whether it is the body of a `@naked` function, and may hold `db`, `dw`, `dd`, `dq`,
    /// `align` and `times`.
    pub naked: bool,
    /// Whether to put a `nop` after each `popa`, for the 386 erratum.
    pub nop_after_popa: bool,
    /// Without it a template can have no symbol operands.
    pub symbols: Option<Symbols<'a>>,
    /// The symbol at offset 0 of the [`Assembler`] the template will go to. With it a
    /// template may take the address of one of its own labels.
    pub origin: Option<SymbolRef>,
}

impl InlineOptions<'_> {
    /// Instructions only, without symbols, as user code has them.
    pub fn new(mode: Mode, allowed: FeatureSet) -> InlineOptions<'static> {
        InlineOptions {
            mode,
            allowed,
            naked: false,
            nop_after_popa: false,
            symbols: None,
            origin: None,
        }
    }
}

/// Something wrong with a template.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct InlineError {
    /// The bytes of the template it is about. None of them, at the end of a statement, if
    /// something is missing there.
    pub range: Range<usize>,
    pub kind: InlineErrorKind,
}

/// A `name` is as written, and in the case of an instruction its mnemonic alone;
/// [`InlineError::range`] has all of it.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum InlineErrorKind {
    /// The text cannot be read. This says why, as part of a sentence.
    Syntax(&'static str),
    /// `candidates` are all the names that could stand there.
    UnknownMnemonic {
        name: String,
        candidates: Vec<&'static str>,
    },
    /// Of a name that is almost one of `candidates`, which are the registers of the mode.
    UnknownRegister {
        name: String,
        candidates: Vec<&'static str>,
    },
    /// A register that only 64-bit code has.
    RegisterMode {
        name: String,
    },
    /// An instruction that this mode has no form of.
    InstructionMode {
        name: String,
    },
    /// No form of the instruction takes these operands.
    Operands {
        name: String,
    },
    /// The memory operand needs a size, such as `dword ptr`.
    MemorySize {
        name: String,
    },
    /// `lock` before an instruction that does not change memory, or `rep` or `repne` before
    /// one that repeats nothing.
    Prefix {
        name: String,
    },
    /// An MMX, 3DNow! or packed SSE instruction, or an MMX register.
    Vector {
        name: String,
    },
    /// x87 arithmetic, which is for the compiler's own code.
    X87 {
        name: String,
    },
    /// The instruction needs these features, which are not allowed.
    Level {
        name: String,
        /// The instruction with the kinds of its operands, such as `bswap r32`.
        form: String,
        missing: FeatureSet,
    },
    /// `cmpxchg8b` of a register, which hangs a Pentium with `lock` before it (F00F).
    Cmpxchg8bRegister,
    /// A data directive outside a `@naked` body.
    Data {
        name: String,
    },
    /// A name that is no label of the template, and no symbol either or not allowed to be.
    Symbol {
        name: String,
    },
    /// The address of a label, where [`InlineOptions::origin`] gives none.
    LabelAddress {
        name: String,
    },
    DuplicateLabel {
        name: String,
    },
    /// A `loop`, a `jcxz` or a jump marked `short` is more than 128 bytes from its target.
    TooFar,
    /// A `times` came to this many repetitions.
    Times(i64),
}

/// A template that has been read and checked.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct Inline {
    items: Vec<Item>,
    labels: u32,
    /// Where the template has a `popa` or `popad`, which corrupts `eax` on a 386.
    pub popa: Vec<Range<usize>>,
    /// The largest `align`. It counts from the start of the template, so that has to be
    /// placed at a multiple of it.
    pub align: u32,
}

/// A label here has its number in the template.
#[derive(Clone, Eq, PartialEq, Debug)]
enum Item {
    Label(Label),
    Instruction {
        prefix: Option<Prefix>,
        m: Mnemonic,
        ops: Vec<Operand>,
        /// A label whose offset goes into the address of [`InlineOptions::origin`].
        label: Option<Label>,
    },
    ShortBranch {
        m: Mnemonic,
        target: Label,
    },
    Bytes(Vec<u8>),
    Address {
        kind: FixupKind,
        sym: SymbolRef,
        addend: i64,
        label: Option<Label>,
    },
    Align(u32),
    Times {
        unit: Vec<u8>,
        count: Count,
    },
}

/// The labels of a template in the assembler it goes to.
struct Labels {
    /// What `$$` stands for.
    start: Label,
    all: Vec<Label>,
}

impl Labels {
    fn new(code: &mut Assembler, count: u32) -> Labels {
        let start = code.label();
        code.bind(start);
        Labels {
            start,
            all: (0..count).map(|_| code.label()).collect(),
        }
    }

    fn get(&self, label: Label) -> Label {
        self.all[label.0 as usize]
    }
}

impl Assembler {
    /// Writes a template that was read for this assembler's mode and for features it allows.
    ///
    /// # Panics
    ///
    /// If it was not.
    pub fn inline(&mut self, code: &Inline) {
        let labels = Labels::new(self, code.labels);
        for item in &code.items {
            self.item(item, &labels)
                .expect("the template was read for other options");
        }
    }

    fn item(&mut self, item: &Item, labels: &Labels) -> Result<(), Refusal> {
        match item {
            Item::Label(label) => self.bind(labels.get(*label)),
            Item::Instruction {
                prefix,
                m,
                ops,
                label,
            } => {
                let ops: Vec<Operand> = (ops.iter())
                    .map(|op| match op {
                        Operand::Label(label) => Operand::Label(labels.get(*label)),
                        op => *op,
                    })
                    .collect();
                return self.instruction(*prefix, *m, &ops, label.map(|l| labels.get(l)));
            }
            Item::ShortBranch { m, target } => return self.branch(*m, labels.get(*target), true),
            Item::Bytes(bytes) => self.bytes(bytes),
            Item::Address {
                kind,
                sym,
                addend,
                label,
            } => self.address(*kind, *sym, *addend, label.map(|l| labels.get(l))),
            Item::Align(to) => self.align(*to, labels.start),
            Item::Times { unit, count } => self.times(unit.clone(), *count, labels.start),
        }
        Ok(())
    }
}
