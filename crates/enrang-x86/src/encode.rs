//! One instruction from a form and its operands, and the choice of the form
//! (ARCHITECTURE 7.12).
//!
//! The bytes go in the order GAS writes them: segment override, `67`, `66`, `lock` or
//! `rep`, the form's mandatory prefix, REX, opcode, ModRM, SIB, displacement, immediate.
//! A mandatory prefix after REX would void the REX.

use enrang_target::{Feature, FeatureSet, Reg};

use crate::assembler::{FixupKind, Prefix};
use crate::form::{Form, Kind, ModRm, forms_of};
use crate::mnemonic::Mnemonic;
use crate::operand::{Mem, MemSize, Mode, Operand, SegReg, SymbolRef, Width};

/// Why no form was chosen.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum Refusal {
    /// The instruction has no form in this mode, whatever its operands.
    Mode,
    /// No form takes these operands.
    Operands,
    /// Forms of several sizes take the memory operand, which gives none.
    MemorySize,
    /// `lock` or `rep` has no business there.
    Prefix,
    /// The form needs these features, which are not allowed.
    Level(FeatureSet),
}

/// A place in an instruction for the linker to fill in.
#[derive(Copy, Clone)]
pub(crate) struct Hole {
    pub(crate) at: usize,
    pub(crate) kind: FixupKind,
    pub(crate) sym: SymbolRef,
    pub(crate) addend: i64,
}

/// One encoded instruction.
#[derive(Copy, Clone, Default)]
pub(crate) struct Code {
    bytes: [u8; 24],
    len: usize,
    pub(crate) holes: [Option<Hole>; 2],
}

impl Code {
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    fn push(&mut self, byte: u8) {
        self.bytes[self.len] = byte;
        self.len += 1;
    }

    fn field(&mut self, field: Field) {
        if let Some((kind, sym)) = field.symbol {
            let hole = Hole {
                at: self.len,
                kind,
                sym,
                addend: field.value,
            };
            let free = self.holes.iter_mut().find(|hole| hole.is_none());
            *free.expect("an instruction has at most two symbols") = Some(hole);
        }
        let value = if field.symbol.is_some() {
            0
        } else {
            field.value
        };
        for byte in &value.to_le_bytes()[..usize::from(field.bytes)] {
            self.push(*byte);
        }
    }
}

/// A displacement or immediate. With a symbol its value is the addend.
#[derive(Copy, Clone)]
struct Field {
    value: i64,
    bytes: u8,
    symbol: Option<(FixupKind, SymbolRef)>,
}

/// The form for an instruction, and its bytes: the shortest of the forms that take the
/// operands and need nothing beyond `allowed`, and of equally short ones the first.
pub(crate) fn choose(
    mode: Mode,
    allowed: FeatureSet,
    prefix: Option<Prefix>,
    m: Mnemonic,
    ops: &[Operand],
) -> Result<(&'static Form, FeatureSet, Code), Refusal> {
    let mut forms = forms_of(m).iter().filter(|f| f.valid_in(mode)).peekable();
    if forms.peek().is_none() {
        return Err(Refusal::Mode);
    }
    if !prefix_fits(prefix, m, ops) {
        return Err(Refusal::Prefix);
    }
    let mut best: Option<(&Form, Encoding, Code)> = None;
    let mut refused: Option<FeatureSet> = None;
    let mut sizes: Option<MemSize> = None;
    let mut ambiguous = false;
    for form in forms {
        let Some(encoding) = Encoding::of(form, mode, ops) else {
            continue;
        };
        // `add [ebx], 0x10000` could only be the 32-bit form, but nothing but the size of
        // the number says so, and that is not enough.
        if let Some(size) = encoding.assumed {
            ambiguous |= sizes.is_some_and(|other| other != size);
            sizes = Some(size);
        }
        if encoding.overflows {
            continue;
        }
        let missing = allowed.missing(encoding.features);
        if !missing.is_empty() {
            if refused.is_none_or(|r| missing.iter().count() < r.iter().count()) {
                refused = Some(missing);
            }
            continue;
        }
        let Some(code) = encoding.code(form, mode, prefix) else {
            continue;
        };
        // A form that asks for no size is what an operand with none means.
        let rank = |e: &Encoding, c: &Code| (e.assumed.is_some(), c.len);
        if (best.as_ref()).is_none_or(|(_, e, c)| rank(&encoding, &code) < rank(e, c)) {
            best = Some((form, encoding, code));
        }
    }
    match (best, refused) {
        (Some((_, encoding, _)), _) if ambiguous && encoding.assumed.is_some() => {
            Err(Refusal::MemorySize)
        }
        (Some((form, encoding, code)), _) => Ok((form, encoding.features, code)),
        (None, Some(missing)) => Err(Refusal::Level(missing)),
        (None, None) => Err(Refusal::Operands),
    }
}

/// The form [`Assembler::emit`] writes when every feature is allowed.
///
/// [`Assembler::emit`]: crate::Assembler::emit
pub fn select(m: Mnemonic, ops: &[Operand], mode: Mode) -> Option<&'static Form> {
    let everything = FeatureSet::of(Feature::ALL);
    let chosen = choose(mode, everything, None, m, ops).ok()?;
    Some(chosen.0)
}

/// Whether `prefix` may stand before `m`. `lock` needs memory to write, which is the first
/// operand but for `xchg`, whose operands may come in either order.
fn prefix_fits(prefix: Option<Prefix>, m: Mnemonic, ops: &[Operand]) -> bool {
    let memory = |op: Option<&Operand>| matches!(op, Some(Operand::Mem(_)));
    match prefix {
        None => true,
        Some(Prefix::Lock) => {
            m.lockable() && (memory(ops.first()) || m == Mnemonic::Xchg && memory(ops.get(1)))
        }
        Some(Prefix::Rep) => m.repeats() && ops.is_empty(),
        Some(Prefix::Repne) => m.compares_strings() && ops.is_empty(),
    }
}

/// What the operands put into the encoding of a form.
#[derive(Default)]
struct Encoding {
    features: FeatureSet,
    /// The size this form gives to a memory operand that was written with none.
    assumed: Option<MemSize>,
    /// Whether an immediate is too large for the form, which would take a smaller one.
    overflows: bool,
    segment: Option<SegReg>,
    /// `67`.
    address_size: bool,
    /// ModRM.reg, with bit 3 for REX.
    reg: u8,
    /// ModRM.mod and ModRM.rm.
    modrm: u8,
    sib: Option<u8>,
    /// REX.X and REX.B.
    rex_xb: u8,
    /// `spl`, `bpl`, `sil` or `dil`, which are `ah` to `bh` with no REX.
    needs_rex: bool,
    /// `ah` to `bh`, which are `spl` to `dil` with one.
    bars_rex: bool,
    /// What is added to the opcode.
    low: u8,
    displacement: Option<Field>,
    immediates: [Option<Field>; 2],
}

impl Encoding {
    fn of(form: &Form, mode: Mode, ops: &[Operand]) -> Option<Encoding> {
        if form.kinds().len() != ops.len() {
            return None;
        }
        let mut encoding = Encoding {
            features: form.features(),
            ..Encoding::default()
        };
        for (&kind, op) in form.kinds().iter().zip(ops) {
            encoding.operand(kind, op, form.width(), mode)?;
        }
        Some(encoding)
    }

    /// Takes `op` as `kind`, or `None` if it is not one.
    fn operand(
        &mut self,
        kind: Kind,
        op: &Operand,
        form_width: Option<Width>,
        mode: Mode,
    ) -> Option<()> {
        // A form without a width has no kind that asks for it.
        let wide = form_width.unwrap_or(Width::B);
        match (kind, op) {
            (Kind::Reg(w), op) => self.reg = self.register(op, w.unwrap_or(wide), mode)?,
            (Kind::RmReg(w), op) => self.rm_register(op, w.unwrap_or(wide), mode)?,
            (Kind::Both, op) => {
                self.reg = self.register(op, wide, mode)?;
                self.rm_register(op, wide, mode)?;
            }
            (Kind::Rm(w), Operand::Mem(mem)) => {
                self.sized_memory(mem, w.unwrap_or(wide).into(), mode)?;
            }
            (Kind::Rm(w), op) => self.rm_register(op, w.unwrap_or(wide), mode)?,
            (Kind::Low(w), op) => {
                let number = self.register(op, w.unwrap_or(wide), mode)?;
                self.low_register(number);
            }
            (Kind::LowNotAcc, op) => {
                let number = self.register(op, wide, mode)?;
                if number == 0 {
                    return None;
                }
                self.low_register(number);
            }
            (Kind::Acc, op) => return (*op == Operand::Reg(Reg::Ax, wide)).then_some(()),
            (Kind::Ax, op) => return (*op == Operand::Reg(Reg::Ax, Width::W)).then_some(()),
            (Kind::Cl, op) => return (*op == Operand::Reg(Reg::Cx, Width::B)).then_some(()),
            (Kind::Dx, op) => return (*op == Operand::Reg(Reg::Dx, Width::W)).then_some(()),
            (Kind::Mem(size), Operand::Mem(mem)) => self.sized_memory(mem, size, mode)?,
            (Kind::MemWide, Operand::Mem(mem)) => self.sized_memory(mem, wide.into(), mode)?,
            (Kind::MemAny, Operand::Mem(mem)) => self.memory(mem, mode)?,
            (Kind::MemBare, Operand::Mem(mem)) if mem.size.is_none() => self.memory(mem, mode)?,
            (Kind::Moffs, Operand::Mem(mem)) if mem.base.is_none() && mem.index.is_none() => {
                self.size(mem, wide.into())?;
                self.around_memory(mem, mode)?;
                self.displacement = Some(address(mem)?);
            }
            (Kind::Imm(w), op) => match immediate(op, w.unwrap_or(wide)) {
                Some(field) => self.immediate(field),
                None if matches!(op, Operand::Imm(_)) => self.overflows = true,
                None => return None,
            },
            (Kind::ImmU(w), &Operand::Imm(value)) => {
                if value < 0 {
                    return None;
                }
                self.immediate(immediate(op, w)?);
            }
            (Kind::ImmS8, &Operand::Imm(value)) => {
                let value = match (wide, narrow(value, wide)) {
                    (Width::W, Some(value)) => i64::from(value as i16),
                    (Width::D, Some(value)) => i64::from(value as i32),
                    _ => value,
                };
                self.overflows = i8::try_from(value).is_err();
                self.immediate(Field::number(value, 1));
            }
            (Kind::Imm64, &Operand::Imm(value)) => self.immediate(Field::number(value, 8)),
            (Kind::Imm64, &Operand::SymImm(sym, addend)) => {
                self.immediate(Field::symbol(FixupKind::Abs64, sym, addend, 8));
            }
            (Kind::Const(n), op) => return (*op == Operand::Imm(n)).then_some(()),
            (Kind::Seg | Kind::SegLoad, &Operand::Seg(seg)) => {
                if kind == Kind::SegLoad && seg == SegReg::Cs {
                    return None;
                }
                self.use_segment(seg);
                self.reg = seg as u8;
            }
            (Kind::SegIs(seg), op) => return (*op == Operand::Seg(seg)).then_some(()),
            (Kind::Cr, &Operand::Cr(n @ (0 | 2 | 3)))
            | (Kind::Cr4, &Operand::Cr(n @ 4))
            | (Kind::Cr8, &Operand::Cr(n @ 8))
            | (Kind::Dr, &Operand::Dr(n @ 0..8)) => self.reg = n,
            (Kind::Xmm, &Operand::Xmm(x)) => self.reg = xmm(x.number(), mode)?,
            (Kind::XmmRm(_), &Operand::Xmm(x)) => self.rm(xmm(x.number(), mode)?),
            (Kind::XmmRm(size), Operand::Mem(mem)) => self.sized_memory(mem, size, mode)?,
            (Kind::St0, Operand::St(0)) => {}
            (Kind::St, &Operand::St(n @ 0..8)) => self.low = n,
            (Kind::Rel, &Operand::Sym(sym)) => {
                self.immediate(match mode {
                    Mode::M16 => Field::symbol(FixupKind::Rel16, sym, 0, 2),
                    Mode::M32 | Mode::M64 => Field::symbol(FixupKind::Rel32, sym, 0, 4),
                });
            }
            (Kind::Far, &Operand::Far(selector, offset)) => {
                self.immediate(immediate(&Operand::Imm(offset.into()), wide)?);
                self.immediate(Field::number(selector.into(), 2));
            }
            (Kind::Far, &Operand::FarSym(selector, sym, addend)) => {
                self.immediate(immediate(&Operand::SymImm(sym, addend), wide)?);
                self.immediate(Field::number(selector.into(), 2));
            }
            _ => return None,
        }
        Some(())
    }

    /// The number of a general register of `width`.
    fn register(&mut self, op: &Operand, width: Width, mode: Mode) -> Option<u8> {
        match *op {
            Operand::Reg(reg, w) if w == width => {
                let number = reg.number();
                let low_byte = w == Width::B && (4..8).contains(&number);
                if mode != Mode::M64 && (number >= 8 || w == Width::Q || low_byte) {
                    return None;
                }
                self.needs_rex |= low_byte;
                Some(number)
            }
            Operand::High(reg) if width == Width::B => {
                self.bars_rex = true;
                Some(4 + reg as u8)
            }
            _ => None,
        }
    }

    fn rm_register(&mut self, op: &Operand, width: Width, mode: Mode) -> Option<()> {
        let number = self.register(op, width, mode)?;
        self.rm(number);
        Some(())
    }

    fn rm(&mut self, number: u8) {
        self.modrm = 0xC0 | number & 7;
        self.rex_xb = number >> 3;
    }

    fn low_register(&mut self, number: u8) {
        self.low = number & 7;
        self.rex_xb = number >> 3;
    }

    fn immediate(&mut self, field: Field) {
        let free = self.immediates.iter_mut().find(|field| field.is_none());
        *free.expect("a form has at most two immediates") = Some(field);
    }

    /// `fs` and `gs` came with the 386.
    fn use_segment(&mut self, seg: SegReg) {
        if matches!(seg, SegReg::Fs | SegReg::Gs) {
            self.features = self.features.union(FeatureSet::of(&[Feature::Ia32]));
        }
    }

    fn size(&mut self, mem: &Mem, size: MemSize) -> Option<()> {
        match mem.size {
            Some(written) => return (written == size).then_some(()),
            None => self.assumed = Some(size),
        }
        Some(())
    }

    fn sized_memory(&mut self, mem: &Mem, size: MemSize, mode: Mode) -> Option<()> {
        self.size(mem, size)?;
        self.memory(mem, mode)
    }

    /// The prefixes of a memory operand.
    fn around_memory(&mut self, mem: &Mem, mode: Mode) -> Option<()> {
        self.address_size = match (mode, mem.addr) {
            (Mode::M16, Width::W) | (Mode::M32, Width::D) | (Mode::M64, Width::Q) => false,
            (Mode::M16, Width::D) | (Mode::M32, Width::W) | (Mode::M64, Width::D) => true,
            _ => return None,
        };
        if mem.addr != Width::W {
            self.features = self.features.union(FeatureSet::of(&[Feature::Ia32]));
        }
        if let Some(seg) = mem.seg {
            self.use_segment(seg);
            let stack = match mem.addr {
                Width::W => [mem.base, mem.index.map(|(reg, _)| reg)].contains(&Some(Reg::Bp)),
                _ => matches!(mem.base, Some(Reg::Sp | Reg::Bp)),
            };
            let default = if stack { SegReg::Ss } else { SegReg::Ds };
            self.segment = (seg != default).then_some(seg);
        }
        Some(())
    }

    /// A memory operand in ModRM.
    fn memory(&mut self, mem: &Mem, mode: Mode) -> Option<()> {
        self.around_memory(mem, mode)?;
        let reachable = |reg: Reg| mode == Mode::M64 || reg.number() < 8;
        if !mem.base.is_none_or(reachable) || !mem.index.is_none_or(|(reg, _)| reachable(reg)) {
            return None;
        }
        let whole = address(mem)?;
        if mem.addr == Width::W {
            let rm = match (mem.base, mem.index) {
                (None, None) => {
                    self.modrm = 6;
                    self.displacement = Some(whole);
                    return Some(());
                }
                (Some(reg), None) => match reg {
                    Reg::Si => 4,
                    Reg::Di => 5,
                    Reg::Bp => 6,
                    Reg::Bx => 7,
                    _ => return None,
                },
                (Some(a), Some((b, 1))) => match (a, b) {
                    (Reg::Bx, Reg::Si) | (Reg::Si, Reg::Bx) => 0,
                    (Reg::Bx, Reg::Di) | (Reg::Di, Reg::Bx) => 1,
                    (Reg::Bp, Reg::Si) | (Reg::Si, Reg::Bp) => 2,
                    (Reg::Bp, Reg::Di) | (Reg::Di, Reg::Bp) => 3,
                    _ => return None,
                },
                _ => return None,
            };
            self.displaced(rm, rm == 6, whole);
            return Some(());
        }
        let index = match mem.index {
            // Its number in the SIB byte means no index.
            Some((Reg::Sp, _)) => return None,
            Some((reg, scale @ (1 | 2 | 4 | 8))) => {
                self.rex_xb |= reg.number() >> 3 << 1;
                Some((scale.trailing_zeros() as u8) << 6 | (reg.number() & 7) << 3)
            }
            Some(_) => return None,
            None => None,
        };
        let Some(base) = mem.base else {
            self.displacement = Some(whole);
            match (index, mode) {
                (Some(_), Mode::M64) if mem.sym.is_some() => return None,
                (Some(index), _) => {
                    self.modrm = 4;
                    self.sib = Some(index | 5);
                }
                (None, Mode::M64) if mem.addr == Width::D => return None,
                // With no SIB this would be relative to `rip`, which is how a symbol is
                // reached.
                (None, Mode::M64) if mem.sym.is_none() => {
                    self.modrm = 4;
                    self.sib = Some(0x25);
                }
                (None, _) => self.modrm = 5,
            }
            return Some(());
        };
        if mode == Mode::M64 && mem.sym.is_some() {
            return None;
        }
        let low = base.number() & 7;
        self.rex_xb |= base.number() >> 3;
        if index.is_some() || low == 4 {
            self.sib = Some(index.unwrap_or(4 << 3) | low);
        }
        let rm = if self.sib.is_some() { 4 } else { low };
        self.displaced(rm, low == 5, whole);
        Some(())
    }

    /// ModRM and the displacement of memory with a base: none if it is 0 and the base can
    /// do without, a byte if it fits, else `whole`.
    fn displaced(&mut self, rm: u8, needs_one: bool, whole: Field) {
        let (mode, displacement) = match i8::try_from(whole.value) {
            _ if whole.symbol.is_some() => (2, Some(whole)),
            Ok(0) if !needs_one => (0, None),
            Ok(byte) => (1, Some(Field::number(byte.into(), 1))),
            Err(_) => (2, Some(whole)),
        };
        self.modrm = mode << 6 | rm;
        self.displacement = displacement;
    }

    /// The instruction, or `None` if it names one of `ah` to `bh` and needs a REX.
    fn code(&self, form: &Form, mode: Mode, prefix: Option<Prefix>) -> Option<Code> {
        let mut code = Code::default();
        if let Some(seg) = self.segment {
            code.push([0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65][seg as usize]);
        }
        if self.address_size {
            code.push(0x67);
        }
        let other_size = match mode {
            Mode::M16 => Width::D,
            Mode::M32 | Mode::M64 => Width::W,
        };
        if form.width() == Some(other_size) {
            code.push(0x66);
        }
        match prefix {
            Some(Prefix::Lock) => code.push(0xF0),
            Some(Prefix::Rep) => code.push(0xF3),
            Some(Prefix::Repne) => code.push(0xF2),
            None => {}
        }
        let (mut opcode, last) = (form.row.opcode, form.last_opcode_byte());
        if let [mandatory @ (0x66 | 0xF2 | 0xF3), rest @ ..] = opcode {
            code.push(*mandatory);
            opcode = rest;
        }
        let rex = u8::from(form.rex_w) << 3 | self.reg >> 3 << 2 | self.rex_xb;
        if rex != 0 || self.needs_rex {
            if self.bars_rex {
                return None;
            }
            code.push(0x40 | rex);
        }
        for byte in &opcode[..opcode.len() - 1] {
            code.push(*byte);
        }
        code.push(last + self.low);
        match form.row.modrm {
            ModRm::None => {}
            ModRm::Reg => code.push(self.modrm | (self.reg & 7) << 3),
            ModRm::Digit(digit) => code.push(self.modrm | digit << 3),
        }
        if let Some(sib) = self.sib {
            code.push(sib);
        }
        for field in [self.displacement].iter().chain(&self.immediates).flatten() {
            code.field(*field);
        }
        // Only now is it known how much follows the field.
        let len = code.len;
        for hole in code.holes.iter_mut().flatten() {
            if let FixupKind::RipRel32 { trailing } = &mut hole.kind {
                *trailing = (len - hole.at - 4) as u8;
            }
        }
        // `xmm` and `st` operands reach neither REX nor these in 16- and 32-bit code.
        debug_assert!(mode == Mode::M64 || rex == 0 && !self.needs_rex);
        Some(code)
    }
}

impl Field {
    fn number(value: i64, bytes: u8) -> Field {
        Field {
            value,
            bytes,
            symbol: None,
        }
    }

    fn symbol(kind: FixupKind, sym: SymbolRef, addend: i64, bytes: u8) -> Field {
        Field {
            value: addend,
            bytes,
            symbol: Some((kind, sym)),
        }
    }
}

fn xmm(number: u8, mode: Mode) -> Option<u8> {
    (mode == Mode::M64 || number < 8).then_some(number)
}

/// `value` as an operand of `width`, signed or not, or `None` if it is neither. At 64 bits
/// only what a sign-extended 32-bit immediate can say.
fn narrow(value: i64, width: Width) -> Option<i64> {
    let (low, high) = match width {
        Width::B => (i8::MIN.into(), u8::MAX.into()),
        Width::W => (i16::MIN.into(), u16::MAX.into()),
        Width::D => (i32::MIN.into(), u32::MAX.into()),
        Width::Q => (i32::MIN.into(), i32::MAX.into()),
    };
    (low..=high).contains(&value).then_some(value)
}

/// An immediate of `width`.
fn immediate(op: &Operand, width: Width) -> Option<Field> {
    let bytes = width.bytes().min(4) as u8;
    match *op {
        Operand::Imm(value) => Some(Field::number(narrow(value, width)?, bytes)),
        Operand::SymImm(sym, addend) => match width {
            Width::B => None,
            Width::W => Some(Field::symbol(FixupKind::Abs16, sym, addend, bytes)),
            Width::D | Width::Q => Some(Field::symbol(FixupKind::Abs32, sym, addend, bytes)),
        },
        _ => None,
    }
}

/// The whole displacement of a memory operand, with its symbol.
fn address(mem: &Mem) -> Option<Field> {
    let disp = i64::from(mem.disp);
    Some(match (mem.addr, mem.sym) {
        (Width::W, None) => Field::number((narrow(disp, Width::W)? as i16).into(), 2),
        (Width::W, Some(sym)) => Field::symbol(FixupKind::Abs16, sym, disp, 2),
        (_, None) => Field::number(disp, 4),
        (Width::Q, Some(sym)) => Field::symbol(FixupKind::RipRel32 { trailing: 0 }, sym, disp, 4),
        (_, Some(sym)) => Field::symbol(FixupKind::Abs32, sym, disp, 4),
    })
}
