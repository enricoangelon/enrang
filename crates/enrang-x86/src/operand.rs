//! What an instruction is made of: modes, widths, operands and symbols.
//!
//! These types are the contract between the encoder, the inline assembler and
//! `enrang-codegen`.

use enrang_target::{CodeMode, Reg, Xmm};
pub use enrang_target::{Cond, Width};

/// What the processor decodes the bytes as.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Mode {
    M16,
    M32,
    M64,
}

impl From<CodeMode> for Mode {
    fn from(mode: CodeMode) -> Mode {
        match mode {
            CodeMode::M32 => Mode::M32,
            CodeMode::M64 => Mode::M64,
        }
    }
}

/// The second byte of `ax`, `cx`, `dx` and `bx`, by hardware number less 4.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum HighReg {
    Ah,
    Ch,
    Dh,
    Bh,
}

/// A segment register, by hardware number.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum SegReg {
    Es,
    Cs,
    Ss,
    Ds,
    Fs,
    Gs,
}

impl SegReg {
    pub const ALL: [SegReg; 6] = [
        SegReg::Es,
        SegReg::Cs,
        SegReg::Ss,
        SegReg::Ds,
        SegReg::Fs,
        SegReg::Gs,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            SegReg::Es => "es",
            SegReg::Cs => "cs",
            SegReg::Ss => "ss",
            SegReg::Ds => "ds",
            SegReg::Fs => "fs",
            SegReg::Gs => "gs",
        }
    }
}

/// How many bytes a memory operand is of.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum MemSize {
    Byte,
    Word,
    Dword,
    Qword,
    /// 6 bytes: a far pointer, a descriptor-table register.
    Fword,
    /// 10 bytes: an x87 extended value.
    Tbyte,
    /// 16 bytes: what `cmpxchg16b` compares.
    Oword,
}

impl From<Width> for MemSize {
    fn from(w: Width) -> MemSize {
        match w {
            Width::B => MemSize::Byte,
            Width::W => MemSize::Word,
            Width::D => MemSize::Dword,
            Width::Q => MemSize::Qword,
        }
    }
}

/// A symbol, numbered by whoever drives the assembler; a [`Fixup`] gives the number
/// back.
///
/// [`Fixup`]: crate::Fixup
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct SymbolRef(pub u32);

/// A place in the code of one [`Assembler`].
///
/// [`Assembler`]: crate::Assembler
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct Label(pub(crate) u32);

/// `size ptr seg:[base + index * scale + disp + sym]`.
///
/// With `sym` in 64-bit mode the operand is RIP-relative and has no base or index;
/// in the other modes the symbol's address is added to the displacement.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Mem {
    /// `None` where the instruction does not need it (`lea`), or fixes it.
    pub size: Option<MemSize>,
    pub seg: Option<SegReg>,
    pub base: Option<Reg>,
    /// The scale is 1, 2, 4 or 8.
    pub index: Option<(Reg, u8)>,
    pub disp: i32,
    pub sym: Option<SymbolRef>,
    /// The width of `base` and `index`.
    pub addr: Width,
}

impl Mem {
    /// `[base + disp]`, at the mode's own address width.
    pub fn base(mode: Mode, base: Reg, disp: i32) -> Mem {
        Mem {
            base: Some(base),
            disp,
            ..Mem::absolute(mode)
        }
    }

    /// `[sym + disp]`.
    pub fn sym(mode: Mode, sym: SymbolRef, disp: i32) -> Mem {
        Mem {
            sym: Some(sym),
            disp,
            ..Mem::absolute(mode)
        }
    }

    /// `[0]`, to be filled in.
    pub fn absolute(mode: Mode) -> Mem {
        Mem {
            size: None,
            seg: None,
            base: None,
            index: None,
            disp: 0,
            sym: None,
            addr: match mode {
                Mode::M16 => Width::W,
                Mode::M32 => Width::D,
                Mode::M64 => Width::Q,
            },
        }
    }

    pub fn sized(self, size: impl Into<MemSize>) -> Mem {
        Mem {
            size: Some(size.into()),
            ..self
        }
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Operand {
    /// A general register. At `Width::B`, `Sp`, `Bp`, `Si` and `Di` are `spl`, `bpl`,
    /// `sil` and `dil`, which only 64-bit mode has.
    Reg(Reg, Width),
    High(HighReg),
    Xmm(Xmm),
    Seg(SegReg),
    Cr(u8),
    Dr(u8),
    St(u8),
    /// An immediate as the instruction reads it: `-1` and `0xFFFFFFFF` are the same
    /// 32-bit one.
    Imm(i64),
    /// The address of a symbol as an immediate.
    SymImm(SymbolRef, i64),
    Mem(Mem),
    /// The target of a jump or call: a place in this code.
    Label(Label),
    /// The target of a jump or call elsewhere.
    Sym(SymbolRef),
    /// `selector:offset`.
    Far(u16, u32),
    /// `selector:symbol + addend`.
    FarSym(u16, SymbolRef, i64),
}

impl MemSize {
    pub const fn bits(self) -> u32 {
        match self {
            MemSize::Byte => 8,
            MemSize::Word => 16,
            MemSize::Dword => 32,
            MemSize::Fword => 48,
            MemSize::Qword => 64,
            MemSize::Tbyte => 80,
            MemSize::Oword => 128,
        }
    }
}

impl Operand {
    /// What a manual calls such an operand: `r32`, `m64`, `imm`.
    pub fn kind(&self) -> String {
        match self {
            Operand::Reg(_, w) => format!("r{}", w.bits()),
            Operand::High(_) => "r8".to_owned(),
            Operand::Xmm(_) => "xmm".to_owned(),
            Operand::Seg(_) => "sreg".to_owned(),
            Operand::Cr(_) => "cr".to_owned(),
            Operand::Dr(_) => "dr".to_owned(),
            Operand::St(_) => "st".to_owned(),
            Operand::Imm(_) | Operand::SymImm(..) => "imm".to_owned(),
            Operand::Mem(m) => match m.size {
                Some(size) => format!("m{}", size.bits()),
                None => "m".to_owned(),
            },
            Operand::Label(_) | Operand::Sym(_) => "rel".to_owned(),
            Operand::Far(..) | Operand::FarSym(..) => "far".to_owned(),
        }
    }
}
