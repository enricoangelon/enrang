//! What the table says of an instruction form (ARCHITECTURE 7.12).
//!
//! A row of `forms/` stands for one form per operand width it lists, so `add r/m, r`
//! is one row and four forms. The columns of a row, in order:
//!
//! - the mnemonic;
//! - the operand kinds, which also say where each operand goes in the encoding;
//! - the opcode, a mandatory prefix first. It is the opcode of the wide forms: bit 0 of
//!   its last byte is clear in the byte form;
//! - what ModRM.reg holds: `r` an operand, a digit itself, `-` no ModRM at all;
//! - the operand widths, the modes, and the features the instruction needs.

use std::collections::BTreeMap;
use std::fmt;
use std::ops::Range;
use std::sync::LazyLock;

use enrang_target::{Feature, FeatureSet};

use crate::forms::FAMILIES;
use crate::mnemonic::Mnemonic;
use crate::operand::{MemSize, Mode, SegReg, Width};

/// What an operand may be, and where the encoding has it. A width of `None` is the
/// width of the form.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Kind {
    /// A register, in ModRM.reg.
    Reg(Option<Width>),
    /// A register or memory, in ModRM.rm.
    Rm(Option<Width>),
    /// A register, in ModRM.rm.
    RmReg(Option<Width>),
    /// A register, in both.
    Both,
    /// A register, in the low bits of the opcode.
    Low(Option<Width>),
    /// The same, but not the accumulator.
    LowNotAcc,
    /// `al`, `ax`, `eax` or `rax`, by the form's width.
    Acc,
    /// `ax`, whatever the width.
    Ax,
    Cl,
    Dx,
    /// Memory, in ModRM.rm.
    Mem(MemSize),
    /// Memory of the form's width.
    MemWide,
    /// Memory whose size does not matter.
    MemAny,
    /// Memory written with no size.
    MemBare,
    /// Memory at a constant address, which follows the opcode. The form's width.
    Moffs,
    /// An immediate as wide as the operand, and at 64 bits a sign-extended 32-bit one.
    Imm(Option<Width>),
    /// A count or a number, which has no sign.
    ImmU(Width),
    /// A sign-extended byte.
    ImmS8,
    Imm64,
    /// This constant, which the opcode implies.
    Const(i64),
    /// A segment register, in ModRM.reg.
    Seg,
    /// The same, but not `cs`, which cannot be loaded.
    SegLoad,
    /// This segment register, which the opcode implies.
    SegIs(SegReg),
    /// `cr0`, `cr2` or `cr3`.
    Cr,
    Cr4,
    Cr8,
    Dr,
    Xmm,
    /// An SSE register or memory, in ModRM.rm.
    XmmRm(MemSize),
    /// `st(0)`, which the opcode implies.
    St0,
    /// `st(i)`, in the low bits of the opcode.
    St,
    /// A branch target up to 128 bytes away.
    Rel8,
    /// A branch target anywhere: 16 bits in 16-bit code, else 32.
    Rel,
    /// `selector:offset`, the offset of the form's width.
    Far,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum ModRm {
    None,
    Reg,
    Digit(u8),
}

/// One row of the table.
#[derive(Debug)]
pub(crate) struct Row {
    pub(crate) mnemonic: Mnemonic,
    pub(crate) ops: &'static [Kind],
    pub(crate) opcode: &'static [u8],
    pub(crate) modrm: ModRm,
    pub(crate) widths: u8,
    pub(crate) modes: u8,
    pub(crate) needs: FeatureSet,
}

macro_rules! rows {
    ($($name:tt [$($op:tt)*] [$($byte:tt)+] $modrm:tt $widths:tt $modes:tt $needs:tt;)*) => {
        &[$(crate::form::Row {
            mnemonic: $name,
            ops: &[$($op),*],
            opcode: &[$($byte),+],
            modrm: crate::form::modrm!($modrm),
            widths: $widths,
            modes: $modes,
            needs: $needs,
        }),*]
    };
}

macro_rules! modrm {
    (-) => {
        crate::form::ModRm::None
    };
    (r) => {
        crate::form::ModRm::Reg
    };
    ($digit:tt) => {
        crate::form::ModRm::Digit($digit)
    };
}

pub(crate) use {modrm, rows};

/// The names the columns are written with.
pub(crate) mod columns {
    use super::*;

    pub(crate) const R: Kind = Kind::Reg(None);
    pub(crate) const R16: Kind = Kind::Reg(Some(Width::W));
    pub(crate) const RM: Kind = Kind::Rm(None);
    pub(crate) const RM8: Kind = Kind::Rm(Some(Width::B));
    pub(crate) const RM16: Kind = Kind::Rm(Some(Width::W));
    pub(crate) const RM32: Kind = Kind::Rm(Some(Width::D));
    pub(crate) const RR: Kind = Kind::RmReg(None);
    pub(crate) const RR32: Kind = Kind::RmReg(Some(Width::D));
    pub(crate) const RR64: Kind = Kind::RmReg(Some(Width::Q));
    pub(crate) const R2: Kind = Kind::Both;
    pub(crate) const O: Kind = Kind::Low(None);
    pub(crate) const O8: Kind = Kind::Low(Some(Width::B));
    pub(crate) const OX: Kind = Kind::LowNotAcc;
    pub(crate) const A: Kind = Kind::Acc;
    pub(crate) const AX: Kind = Kind::Ax;
    pub(crate) const CL: Kind = Kind::Cl;
    pub(crate) const DX: Kind = Kind::Dx;
    pub(crate) const M: Kind = Kind::MemAny;
    pub(crate) const MB: Kind = Kind::MemBare;
    pub(crate) const MW: Kind = Kind::MemWide;
    pub(crate) const M16: Kind = Kind::Mem(MemSize::Word);
    pub(crate) const M32: Kind = Kind::Mem(MemSize::Dword);
    pub(crate) const M48: Kind = Kind::Mem(MemSize::Fword);
    pub(crate) const M64: Kind = Kind::Mem(MemSize::Qword);
    pub(crate) const M80: Kind = Kind::Mem(MemSize::Tbyte);
    pub(crate) const M128: Kind = Kind::Mem(MemSize::Oword);
    pub(crate) const MO: Kind = Kind::Moffs;
    pub(crate) const I: Kind = Kind::Imm(None);
    pub(crate) const I8: Kind = Kind::Imm(Some(Width::B));
    pub(crate) const U8: Kind = Kind::ImmU(Width::B);
    pub(crate) const U16: Kind = Kind::ImmU(Width::W);
    pub(crate) const I64: Kind = Kind::Imm64;
    pub(crate) const S8: Kind = Kind::ImmS8;
    pub(crate) const ONE: Kind = Kind::Const(1);
    pub(crate) const THREE: Kind = Kind::Const(3);
    pub(crate) const SEG: Kind = Kind::Seg;
    pub(crate) const SEGL: Kind = Kind::SegLoad;
    pub(crate) const ES: Kind = Kind::SegIs(SegReg::Es);
    pub(crate) const CS: Kind = Kind::SegIs(SegReg::Cs);
    pub(crate) const SS: Kind = Kind::SegIs(SegReg::Ss);
    pub(crate) const DS: Kind = Kind::SegIs(SegReg::Ds);
    pub(crate) const FS: Kind = Kind::SegIs(SegReg::Fs);
    pub(crate) const GS: Kind = Kind::SegIs(SegReg::Gs);
    pub(crate) const CR: Kind = Kind::Cr;
    pub(crate) const CR4: Kind = Kind::Cr4;
    pub(crate) const CR8: Kind = Kind::Cr8;
    pub(crate) const DR: Kind = Kind::Dr;
    pub(crate) const X: Kind = Kind::Xmm;
    pub(crate) const XM32: Kind = Kind::XmmRm(MemSize::Dword);
    pub(crate) const XM64: Kind = Kind::XmmRm(MemSize::Qword);
    pub(crate) const ST0: Kind = Kind::St0;
    pub(crate) const ST: Kind = Kind::St;
    pub(crate) const REL8: Kind = Kind::Rel8;
    pub(crate) const REL: Kind = Kind::Rel;
    pub(crate) const FAR: Kind = Kind::Far;

    pub(crate) const B: u8 = 1;
    pub(crate) const W: u8 = 1 << 1;
    pub(crate) const D: u8 = 1 << 2;
    pub(crate) const Q: u8 = 1 << 3;
    /// 64 bits without REX.W, which the instruction does not need.
    pub(crate) const Z: u8 = 1 << 4;
    /// One form, which has no operand-size attribute.
    pub(crate) const N: u8 = 1 << 5;
    pub(crate) const BWD: u8 = B | W | D;
    pub(crate) const BWDQ: u8 = BWD | Q;
    pub(crate) const WD: u8 = W | D;
    pub(crate) const WDQ: u8 = WD | Q;
    pub(crate) const WDZ: u8 = WD | Z;
    pub(crate) const WZ: u8 = W | Z;
    pub(crate) const DZ: u8 = D | Z;
    pub(crate) const DQ: u8 = D | Q;

    pub(crate) const ONLY16: u8 = 1 << Mode::M16 as u8;
    pub(crate) const ONLY32: u8 = 1 << Mode::M32 as u8;
    pub(crate) const ONLY64: u8 = 1 << Mode::M64 as u8;
    pub(crate) const ANY: u8 = ONLY16 | ONLY32 | ONLY64;
    pub(crate) const NO16: u8 = ONLY32 | ONLY64;
    pub(crate) const NO32: u8 = ONLY16 | ONLY64;
    pub(crate) const NO64: u8 = ONLY16 | ONLY32;

    const fn on_386(feature: Feature) -> FeatureSet {
        FeatureSet::of(&[Feature::Ia32, feature])
    }

    /// The 8086 subset. A 32-bit form of such a row needs [`I386`] all the same, and a
    /// 64-bit one [`LM`].
    pub(crate) const I86: FeatureSet = FeatureSet::EMPTY;
    /// Whatever the 80186, the 80286 and the 80386 added.
    pub(crate) const I386: FeatureSet = FeatureSet::of(&[Feature::Ia32]);
    pub(crate) const BSWAP: FeatureSet = on_386(Feature::Bswap);
    pub(crate) const CMPXCHG: FeatureSet = on_386(Feature::Cmpxchg);
    pub(crate) const XADD: FeatureSet = on_386(Feature::Xadd);
    pub(crate) const INVLPG: FeatureSet = on_386(Feature::Invlpg);
    pub(crate) const CPUID: FeatureSet = on_386(Feature::Cpuid);
    pub(crate) const CMPXCHG8B: FeatureSet = on_386(Feature::Cmpxchg8b);
    pub(crate) const RDTSC: FeatureSet = on_386(Feature::Rdtsc);
    pub(crate) const MSR: FeatureSet = on_386(Feature::Msr);
    pub(crate) const HAS_CR4: FeatureSet = on_386(Feature::Cr4);
    pub(crate) const CMOV: FeatureSet = on_386(Feature::Cmov);
    pub(crate) const UD2: FeatureSet = on_386(Feature::Ud2);
    pub(crate) const FPU: FeatureSet = on_386(Feature::Fpu);
    pub(crate) const FCOMI: FeatureSet = FPU.union(on_386(Feature::Fcomi));
    pub(crate) const FCMOV: FeatureSet = FPU.union(CMOV);
    pub(crate) const SSE: FeatureSet = on_386(Feature::Sse);
    pub(crate) const SSE2: FeatureSet = on_386(Feature::Sse2);
    pub(crate) const SSSE3: FeatureSet = on_386(Feature::Ssse3);
    pub(crate) const POPCNT: FeatureSet = on_386(Feature::Popcnt);
    pub(crate) const FXSAVE: FeatureSet = on_386(Feature::Fxsave);
    pub(crate) const NOPL: FeatureSet = on_386(Feature::Nopl);
    pub(crate) const LM: FeatureSet = on_386(Feature::Lm);
}

/// One instruction form: a row at one operand width.
#[derive(Copy, Clone, Debug)]
pub struct Form {
    pub(crate) row: &'static Row,
    width: Option<Width>,
    pub(crate) rex_w: bool,
    compiler_only: bool,
}

impl Form {
    pub fn mnemonic(&self) -> Mnemonic {
        self.row.mnemonic
    }

    /// The operand kinds, where `None` stands for [`Form::width`].
    pub fn kinds(&self) -> &'static [Kind] {
        self.row.ops
    }

    /// The operand width, if the form has one.
    pub fn width(&self) -> Option<Width> {
        self.width
    }

    /// Whether `mode` has it. Only 64-bit code has 64-bit forms, whatever the row says.
    pub fn valid_in(&self, mode: Mode) -> bool {
        self.row.modes & 1 << mode as u8 != 0 && (self.width != Some(Width::Q) || mode == Mode::M64)
    }

    /// What the form needs, whatever its operands. An operand can need more, as `fs`
    /// does; `Record::features` has both.
    pub fn features(&self) -> FeatureSet {
        self.row.needs.union(match self.width {
            Some(Width::D) => columns::I386,
            Some(Width::Q) => columns::LM,
            Some(Width::B | Width::W) | None => FeatureSet::EMPTY,
        })
    }

    /// Whether only the compiler's own code may use it: x87 arithmetic, which inline
    /// assembly does not reach (ARCHITECTURE 7.10).
    pub fn compiler_only(&self) -> bool {
        self.compiler_only
    }

    /// The last byte of the opcode, before a register is added to it.
    pub(crate) fn last_opcode_byte(&self) -> u8 {
        let byte = self.row.opcode[self.row.opcode.len() - 1];
        match self.width {
            Some(Width::B) => byte & !1,
            _ => byte,
        }
    }
}

/// `add r/m32, r32`.
impl fmt::Display for Form {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let bits = |w: &Option<Width>| w.or(self.width).map_or(0, Width::bits);
        let memory = |size: &MemSize| match size {
            MemSize::Byte => "m8",
            MemSize::Word => "m16",
            MemSize::Dword => "m32",
            MemSize::Fword => "m48",
            MemSize::Qword => "m64",
            MemSize::Tbyte => "m80",
            MemSize::Oword => "m128",
        };
        f.write_str(self.mnemonic().name())?;
        for (i, kind) in self.kinds().iter().enumerate() {
            f.write_str(if i == 0 { " " } else { ", " })?;
            match kind {
                Kind::Reg(w) | Kind::RmReg(w) | Kind::Low(w) => write!(f, "r{}", bits(w)),
                Kind::Both | Kind::LowNotAcc => write!(f, "r{}", bits(&None)),
                Kind::Rm(w) => write!(f, "r/m{}", bits(w)),
                Kind::Acc => f.write_str(match self.width {
                    Some(Width::B) => "al",
                    Some(Width::D) => "eax",
                    Some(Width::Q) => "rax",
                    Some(Width::W) | None => "ax",
                }),
                Kind::Ax => f.write_str("ax"),
                Kind::Cl => f.write_str("cl"),
                Kind::Dx => f.write_str("dx"),
                Kind::Mem(size) => f.write_str(memory(size)),
                Kind::MemWide => write!(f, "m{}", bits(&None)),
                Kind::MemAny | Kind::MemBare => f.write_str("m"),
                Kind::Moffs => write!(f, "moffs{}", bits(&None)),
                Kind::Imm(w) => write!(f, "imm{}", bits(w).min(32)),
                Kind::ImmU(w) => write!(f, "imm{}", w.bits()),
                Kind::ImmS8 => f.write_str("imm8s"),
                Kind::Imm64 => f.write_str("imm64"),
                Kind::Const(n) => write!(f, "{n}"),
                Kind::Seg | Kind::SegLoad => f.write_str("sreg"),
                Kind::SegIs(seg) => f.write_str(seg.name()),
                Kind::Cr => f.write_str("cr"),
                Kind::Cr4 => f.write_str("cr4"),
                Kind::Cr8 => f.write_str("cr8"),
                Kind::Dr => f.write_str("dr"),
                Kind::Xmm => f.write_str("xmm"),
                Kind::XmmRm(size) => write!(f, "xmm/{}", memory(size)),
                Kind::St0 => f.write_str("st"),
                Kind::St => f.write_str("st(i)"),
                Kind::Rel8 => f.write_str("rel8"),
                Kind::Rel => f.write_str("rel"),
                Kind::Far => write!(f, "ptr16:{}", bits(&None)),
            }?;
        }
        Ok(())
    }
}

struct Table {
    /// By mnemonic, and within one in the order of the rows, which decides a tie.
    forms: Vec<Form>,
    places: BTreeMap<Mnemonic, Range<usize>>,
}

static TABLE: LazyLock<Table> = LazyLock::new(|| {
    let mut forms = Vec::new();
    for (rows, compiler_only) in FAMILIES {
        for row in rows.iter() {
            for (bit, width, rex_w) in [
                (columns::N, None, false),
                (columns::B, Some(Width::B), false),
                (columns::W, Some(Width::W), false),
                (columns::D, Some(Width::D), false),
                (columns::Z, Some(Width::Q), false),
                (columns::Q, Some(Width::Q), true),
            ] {
                if row.widths & bit != 0 {
                    forms.push(Form {
                        row,
                        width,
                        rex_w,
                        compiler_only: *compiler_only,
                    });
                }
            }
        }
    }
    forms.sort_by_key(Form::mnemonic);
    let mut places: BTreeMap<Mnemonic, Range<usize>> = BTreeMap::new();
    for (i, form) in forms.iter().enumerate() {
        places.entry(form.mnemonic()).or_insert(i..i).end = i + 1;
    }
    Table { forms, places }
});

/// Every form of the table.
pub fn forms() -> &'static [Form] {
    &TABLE.forms
}

pub(crate) fn forms_of(m: Mnemonic) -> &'static [Form] {
    TABLE
        .places
        .get(&m)
        .map_or(&[], |place| &TABLE.forms[place.clone()])
}
