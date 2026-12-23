//! Code being written: instructions, labels, branches and what the linker fills in.

use enrang_target::FeatureSet;

use crate::encode::{Code, Refusal, choose};
use crate::form::{Form, Kind, forms_of};
use crate::mnemonic::Mnemonic;
use crate::operand::{Cond, Label, Mode, Operand, SymbolRef};

/// What may stand before an instruction.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Prefix {
    Lock,
    Rep,
    Repne,
}

/// Why an instruction was not written.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum EmitError {
    /// No form of the instruction takes these operands in this mode.
    NoForm,
    /// It needs features that this code may not use: those missing.
    Level(FeatureSet),
}

/// What the linker writes at a fixup.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum FixupKind {
    /// An address that has to be below 64 KiB. Any mode can ask for one.
    Abs16,
    /// Zero-extended or sign-extended to 64 bits, by the instruction. The two are the same
    /// below 2 GiB, where the addresses of 64-bit code have to be.
    Abs32,
    Abs64,
    /// The target of a call or jump in 16-bit code, from the end of the field.
    Rel16,
    /// The same in 32- and 64-bit code.
    Rel32,
    /// The displacement of a `[rip + sym]`, from the end of the instruction, which
    /// lies `trailing` bytes after the end of the field.
    RipRel32 {
        trailing: u8,
    },
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Fixup {
    /// Where the field starts in [`CodeBlob::bytes`].
    pub offset: u32,
    pub kind: FixupKind,
    pub sym: SymbolRef,
    /// Added to the symbol's address. The field itself is zero.
    pub addend: i64,
}

/// One instruction as written: where it is and what its form and operands need.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Record {
    pub offset: u32,
    pub len: u32,
    pub prefix: Option<Prefix>,
    pub mnemonic: Mnemonic,
    pub ops: Vec<Operand>,
    pub features: FeatureSet,
}

/// The offset of a label that was never bound.
pub const UNBOUND: u32 = u32::MAX;

/// Finished code.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct CodeBlob {
    pub bytes: Vec<u8>,
    pub fixups: Vec<Fixup>,
    /// Where each label was bound, by the label's number, and [`UNBOUND`] for one that
    /// was not.
    pub labels: Vec<u32>,
    pub records: Vec<Record>,
}

impl CodeBlob {
    /// Where `label` was bound.
    ///
    /// # Panics
    ///
    /// If it was not bound.
    pub fn offset(&self, label: Label) -> u32 {
        let offset = self.labels[label.0 as usize];
        assert!(offset != UNBOUND, "label {} was never bound", label.0);
        offset
    }
}

/// Why the pieces of the code do not fit together.
#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub enum LayoutError {
    /// A branch that has only a short form is more than 128 bytes from its target.
    TooFar,
    /// A branch needs its long form, and that needs these features.
    Level(FeatureSet),
    /// A `times` came to this many repetitions.
    Times(i64),
}

/// A place in code not yet laid out: so many settled bytes, and so many pieces of
/// unsettled size, come before it.
#[derive(Copy, Clone, Default, Debug)]
struct Place {
    bytes: usize,
    pieces: usize,
}

/// A piece of the code whose size depends on where things end up.
#[derive(Debug)]
enum Piece {
    /// A branch to a label: the opcodes of its forms, and what the long one needs beyond
    /// what is allowed.
    Branch {
        short: Option<&'static Form>,
        long: Option<&'static Form>,
        missing: FeatureSet,
        target: Label,
        /// Whether it takes the long form.
        grown: bool,
    },
    /// `nop`s up to a multiple of `to` bytes from `start`.
    Align { to: u32, start: Place },
    /// `unit`, `count + per_byte * (here - start)` times.
    Times {
        unit: Vec<u8>,
        count: i64,
        per_byte: i64,
        start: Place,
    },
}

/// The most bytes one `times` may write, so that a slip does not fill the memory.
const TIMES_LIMIT: i64 = 1 << 24;

/// The number of repetitions of a [`Piece::Times`], as the parser reads it.
#[derive(Copy, Clone, Eq, PartialEq, Default, Debug)]
pub(crate) struct Count {
    pub(crate) constant: i64,
    /// How many times `$ - $$` is in it.
    pub(crate) per_byte: i64,
}

struct Hole {
    place: Place,
    kind: FixupKind,
    sym: SymbolRef,
    addend: i64,
    /// A label whose offset is part of the addend.
    label: Option<Label>,
}

struct Written {
    place: Place,
    end: Place,
    prefix: Option<Prefix>,
    mnemonic: Mnemonic,
    ops: Vec<Operand>,
    features: FeatureSet,
}

/// Writes the instructions of one stretch of code, such as a function.
///
/// Branches to labels start short, and [`Assembler::finish`] makes long the ones that do
/// not reach. A label also serves as a mark: [`CodeBlob::offset`] says where it ended up.
pub struct Assembler {
    mode: Mode,
    allowed: FeatureSet,
    /// The code without its pieces of unsettled size.
    bytes: Vec<u8>,
    pieces: Vec<(usize, Piece)>,
    labels: Vec<Option<Place>>,
    holes: Vec<Hole>,
    written: Vec<Written>,
}

impl Assembler {
    /// Code for `mode` that may use the forms whose features are all in `allowed`.
    pub fn new(mode: Mode, allowed: FeatureSet) -> Assembler {
        Assembler {
            mode,
            allowed,
            bytes: Vec::new(),
            pieces: Vec::new(),
            labels: Vec::new(),
            holes: Vec::new(),
            written: Vec::new(),
        }
    }

    /// Writes the shortest form that takes `ops`.
    pub fn emit(&mut self, m: Mnemonic, ops: &[Operand]) -> Result<(), EmitError> {
        self.instruction(None, m, ops, None)
            .map_err(EmitError::from)
    }

    /// [`Assembler::emit`] with a prefix. `lock` goes with the instructions that read,
    /// change and write memory, and `rep` and `repne` with the string instructions.
    pub fn emit_with(
        &mut self,
        prefix: Prefix,
        m: Mnemonic,
        ops: &[Operand],
    ) -> Result<(), EmitError> {
        self.instruction(Some(prefix), m, ops, None)
            .map_err(EmitError::from)
    }

    /// Writes an instruction. The offset of `label`, if there is one, is added to whatever
    /// the linker fills in.
    pub(crate) fn instruction(
        &mut self,
        prefix: Option<Prefix>,
        m: Mnemonic,
        ops: &[Operand],
        label: Option<Label>,
    ) -> Result<(), Refusal> {
        if let (&[Operand::Label(target)], None) = (ops, prefix) {
            return self.branch(m, target, false);
        }
        let (_, features, code) = choose(self.mode, self.allowed, prefix, m, ops)?;
        let place = self.here();
        self.write(&code, label);
        self.written.push(Written {
            place,
            end: self.here(),
            prefix,
            mnemonic: m,
            ops: ops.to_vec(),
            features,
        });
        Ok(())
    }

    fn write(&mut self, code: &Code, label: Option<Label>) {
        let place = self.here();
        for hole in code.holes.iter().flatten() {
            self.holes.push(Hole {
                place: Place {
                    bytes: place.bytes + hole.at,
                    ..place
                },
                kind: hole.kind,
                sym: hole.sym,
                addend: hole.addend,
                label,
            });
        }
        self.bytes.extend_from_slice(code.bytes());
    }

    /// A branch to a label of this code. With `stay_short` it has to reach as it is.
    pub(crate) fn branch(
        &mut self,
        m: Mnemonic,
        target: Label,
        stay_short: bool,
    ) -> Result<(), Refusal> {
        let mut forms = forms_of(m)
            .iter()
            .filter(|f| f.valid_in(self.mode))
            .peekable();
        if forms.peek().is_none() {
            return Err(Refusal::Mode);
        }
        let (mut short, mut long) = (None, None);
        for form in forms {
            match form.kinds() {
                [Kind::Rel8] => short = Some(form),
                [Kind::Rel] if !stay_short => long = Some(form),
                _ => {}
            }
        }
        let first = short.or(long).ok_or(Refusal::Operands)?;
        let missing = self.allowed.missing(first.features());
        if !missing.is_empty() {
            return Err(Refusal::Level(missing));
        }
        let place = self.here();
        self.piece(Piece::Branch {
            short,
            long,
            missing: long.map_or(FeatureSet::EMPTY, |f| self.allowed.missing(f.features())),
            target,
            grown: short.is_none(),
        });
        self.written.push(Written {
            place,
            end: self.here(),
            prefix: None,
            mnemonic: m,
            ops: vec![Operand::Label(target)],
            features: first.features(),
        });
        Ok(())
    }

    fn piece(&mut self, piece: Piece) {
        self.pieces.push((self.bytes.len(), piece));
    }

    fn here(&self) -> Place {
        Place {
            bytes: self.bytes.len(),
            pieces: self.pieces.len(),
        }
    }

    pub fn label(&mut self) -> Label {
        self.labels.push(None);
        Label(self.labels.len() as u32 - 1)
    }

    /// Puts `l` here. A label is bound once, and before `finish` if it is used.
    pub fn bind(&mut self, l: Label) {
        let here = self.here();
        let old = self.labels[l.0 as usize].replace(here);
        assert!(old.is_none(), "label {} is bound twice", l.0);
    }

    /// A jump that starts short and grows if it must.
    pub fn jcc(&mut self, cc: Cond, l: Label) {
        let short = self.branch(Mnemonic::J(cc), l, false);
        short.expect("every mode and level has a short `jcc`");
    }

    pub fn jmp(&mut self, l: Label) {
        let short = self.branch(Mnemonic::Jmp, l, false);
        short.expect("every mode and level has a short `jmp`");
    }

    pub fn call_sym(&mut self, s: SymbolRef) {
        let call = self.emit(Mnemonic::Call, &[Operand::Sym(s)]);
        call.expect("every mode and level has a near `call`");
    }

    /// Bytes as they are.
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    /// The address of a symbol as data, plus the offset of `label` if there is one.
    pub(crate) fn address(
        &mut self,
        kind: FixupKind,
        sym: SymbolRef,
        addend: i64,
        label: Option<Label>,
    ) {
        let size = match kind {
            FixupKind::Abs16 | FixupKind::Rel16 => 2,
            FixupKind::Abs32 | FixupKind::Rel32 | FixupKind::RipRel32 { .. } => 4,
            FixupKind::Abs64 => 8,
        };
        self.holes.push(Hole {
            place: self.here(),
            kind,
            sym,
            addend,
            label,
        });
        self.bytes(&[0; 8][..size]);
    }

    /// `nop`s up to a multiple of `to` bytes from `start`, a bound label.
    pub(crate) fn align(&mut self, to: u32, start: Label) {
        if to > 1 {
            let start = self.bound(start);
            self.piece(Piece::Align { to, start });
        }
    }

    /// `unit` so many times. `start`, a bound label, is what `$$` stands for.
    pub(crate) fn times(&mut self, unit: Vec<u8>, count: Count, start: Label) {
        let start = self.bound(start);
        self.piece(Piece::Times {
            unit,
            count: count.constant,
            per_byte: count.per_byte,
            start,
        });
    }

    fn bound(&self, l: Label) -> Place {
        self.labels[l.0 as usize].unwrap_or_else(|| panic!("label {} was never bound", l.0))
    }

    /// How many pieces of unsettled size there are so far, which is how
    /// [`Assembler::layout`] names them.
    pub(crate) fn pieces(&self) -> usize {
        self.pieces.len()
    }

    /// Settles the branches and gives the code.
    ///
    /// # Panics
    ///
    /// If [`Assembler::try_finish`] has an error, which takes a branch with no long form or,
    /// without `ia32` allowed, a far `jcc`; or if a branch goes to a label that was never
    /// bound.
    pub fn finish(self) -> CodeBlob {
        self.try_finish()
            .unwrap_or_else(|error| panic!("the code cannot be laid out: {error:?}"))
    }

    /// Settles the branches and gives the code, or the first thing that does not fit.
    pub fn try_finish(mut self) -> Result<CodeBlob, LayoutError> {
        let (before, errors) = self.layout();
        if let Some(&(_, error)) = errors.first() {
            return Err(error);
        }
        let written = std::mem::take(&mut self.written);
        let offset = |place: Place| (place.bytes + before[place.pieces]) as u32;
        let label = |l: Label| offset(self.bound(l));

        let mut bytes = Vec::with_capacity(self.bytes.len() + before[self.pieces.len()]);
        let mut copied = 0;
        for (i, (at, piece)) in self.pieces.iter().enumerate() {
            bytes.extend_from_slice(&self.bytes[copied..*at]);
            copied = *at;
            let end = at + before[i + 1];
            match piece {
                Piece::Branch {
                    short,
                    long,
                    target,
                    grown,
                    ..
                } => {
                    let form = if *grown { long } else { short };
                    let opcode = form.expect("the form was there to settle on").row.opcode;
                    bytes.extend_from_slice(opcode);
                    let distance = i64::from(label(*target)) - end as i64;
                    let field = end - bytes.len();
                    bytes.extend_from_slice(&distance.to_le_bytes()[..field]);
                }
                Piece::Align { .. } => bytes.resize(end, 0x90),
                Piece::Times { unit, .. } => {
                    while bytes.len() < end {
                        bytes.extend_from_slice(unit);
                    }
                }
            }
        }
        bytes.extend_from_slice(&self.bytes[copied..]);

        let grown = |place: Place| match self.pieces.get(place.pieces) {
            Some((
                at,
                Piece::Branch {
                    long, grown: true, ..
                },
            )) if *at == place.bytes => *long,
            _ => None,
        };
        Ok(CodeBlob {
            fixups: (self.holes.iter())
                .map(|hole| Fixup {
                    offset: offset(hole.place),
                    kind: hole.kind,
                    sym: hole.sym,
                    addend: hole.addend + hole.label.map_or(0, |l| i64::from(label(l))),
                })
                .collect(),
            labels: (self.labels.iter())
                .map(|place| place.map_or(UNBOUND, offset))
                .collect(),
            records: (written.into_iter())
                .map(|w| Record {
                    offset: offset(w.place),
                    len: offset(w.end) - offset(w.place),
                    prefix: w.prefix,
                    mnemonic: w.mnemonic,
                    ops: w.ops,
                    features: grown(w.place).map_or(w.features, Form::features),
                })
                .collect(),
            bytes,
        })
    }

    /// Grows the branches until every one reaches. Gives how many bytes the first `n`
    /// pieces take, for each `n`, and what does not fit, by the number of its piece.
    ///
    /// A branch never shrinks again, so this ends, even where an `align` or a `times` gets
    /// shorter because a branch before it grew. Then more than one layout can be right, and
    /// going through the pieces the way `as` does gives the one it finds.
    pub(crate) fn layout(&mut self) -> (Vec<usize>, Vec<(usize, LayoutError)>) {
        // How many of the pieces before each one take up some of what others grow by.
        let mut slack = vec![0; self.pieces.len() + 1];
        for (i, (_, piece)) in self.pieces.iter().enumerate() {
            let takes_up = match piece {
                Piece::Branch { .. } => false,
                Piece::Align { .. } => true,
                Piece::Times { per_byte, .. } => *per_byte != 0,
            };
            slack[i + 1] = slack[i] + usize::from(takes_up);
        }
        // The first pass finds where things are with every branch as short as it can be.
        let mut old: Option<Vec<usize>> = None;
        loop {
            let mut errors = Vec::new();
            let mut before = vec![0; self.pieces.len() + 1];
            for i in 0..self.pieces.len() {
                let (at, ref piece) = self.pieces[i];
                let distance = match (piece, &old) {
                    (
                        &Piece::Branch {
                            target,
                            grown: false,
                            ..
                        },
                        Some(old),
                    ) => {
                        let to = self.bound(target);
                        let end = at + before[i] + piece_size(piece, 0, self.mode).unwrap_or(0);
                        if to.pieces <= i {
                            (to.bytes + before[to.pieces]) as i64 - end as i64
                        } else {
                            // What comes later moves as far as this did, unless something
                            // between the two may take that up.
                            let moved = before[i] as i64 - old[i] as i64;
                            let taken_up = moved > 0 && slack[i] != slack[to.pieces];
                            let to = (to.bytes + old[to.pieces]) as i64 - end as i64;
                            if taken_up { to.max(0) } else { to + moved }
                        }
                    }
                    _ => 0,
                };
                if i8::try_from(distance).is_err()
                    && let Piece::Branch {
                        long,
                        missing,
                        grown,
                        ..
                    } = &mut self.pieces[i].1
                {
                    if long.is_none() {
                        errors.push((i, LayoutError::TooFar));
                    } else if !missing.is_empty() {
                        errors.push((i, LayoutError::Level(*missing)));
                    } else {
                        *grown = true;
                    }
                }
                let piece = &self.pieces[i].1;
                let from = match piece {
                    Piece::Branch { .. } => 0,
                    Piece::Align { start, .. } | Piece::Times { start, .. } => {
                        at + before[i] - start.bytes - before[start.pieces]
                    }
                };
                let size = piece_size(piece, from, self.mode).unwrap_or_else(|error| {
                    errors.push((i, error));
                    0
                });
                before[i + 1] = before[i] + size;
            }
            if old.as_ref() == Some(&before) {
                return (before, errors);
            }
            old = Some(before);
        }
    }
}

/// How many bytes a piece takes that is `from` bytes from the start it counts from.
fn piece_size(piece: &Piece, from: usize, mode: Mode) -> Result<usize, LayoutError> {
    match piece {
        Piece::Branch {
            short, long, grown, ..
        } => {
            let form = if *grown { long } else { short };
            Ok(branch_size(*form, mode))
        }
        Piece::Align { to, .. } => Ok(from.wrapping_neg() & (*to as usize - 1)),
        Piece::Times {
            unit,
            count,
            per_byte,
            ..
        } => {
            let count = per_byte.saturating_mul(from as i64).saturating_add(*count);
            let size = count.saturating_mul(unit.len() as i64);
            if count >= 0 && size <= TIMES_LIMIT {
                Ok(size as usize)
            } else {
                Err(LayoutError::Times(count))
            }
        }
    }
}

fn branch_size(form: Option<&Form>, mode: Mode) -> usize {
    let form = form.expect("a branch has the form it takes");
    let field = match (form.kinds(), mode) {
        ([Kind::Rel8], _) => 1,
        (_, Mode::M16) => 2,
        (_, Mode::M32 | Mode::M64) => 4,
    };
    form.row.opcode.len() + field
}

impl From<Refusal> for EmitError {
    fn from(refusal: Refusal) -> EmitError {
        match refusal {
            Refusal::Level(missing) => EmitError::Level(missing),
            Refusal::Mode | Refusal::Operands | Refusal::MemorySize | Refusal::Prefix => {
                EmitError::NoForm
            }
        }
    }
}
