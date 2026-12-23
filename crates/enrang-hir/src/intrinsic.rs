//! The intrinsic table (ARCHITECTURE 2.5, A:527-534). It lives here because HIR
//! names it; `enrang-mir` re-exports it.
//!
//! `define_intrinsics!` generates [`IntrinsicKind`], whose kinds carry what a call
//! decides (a type, an operation), and [`IntrinsicName`], the payload-free name that
//! `@intrinsic("Kind")` binds, with `ALL`, the name table and the safety bit: set for
//! a kind a safe declaration names, as `SizeOf` is, or that mirbuild emits in safe
//! code, as `AllocArray` is; clear for the two `FromRaw`s, the memory, volatile and
//! unaligned kinds and `DivWideU32`, which only an `unsafe` declaration names. The
//! MIR verifier reads the bit, and a meta-test compares it with every `@intrinsic`
//! declaration of the library.
//!
//! `AtomicAlu(AluOp)` and `AtomicBitTest(bool)` carry a parameter that an
//! `@intrinsic("...")` string cannot name (plan doc gap G13): the string binds the
//! kind, and the name of the member that uses it decides the payload.

use std::fmt;

use enrang_base::Symbol;
use enrang_target::Feature;

use crate::ids::FieldIdx;
use crate::ty::Ty;

/// The read-modify-write operation of `AtomicAlu` (SPEC 10.5: `add`, `sub`, `and`,
/// `or`, `xor`, with no result).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Ord, PartialOrd, Hash)]
pub enum AluOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

macro_rules! define_intrinsics {
    ($($variant:ident $(($($payload:ty),*))? = $safe:literal,)*) => {
        /// A compiler intrinsic with what one call decides.
        #[derive(Copy, Clone, Debug, PartialEq, Eq, Ord, PartialOrd, Hash)]
        pub enum IntrinsicKind {
            $($variant $(($($payload),*))?,)*
        }

        /// The name of an intrinsic kind: what `@intrinsic("Kind")` binds.
        #[derive(Copy, Clone, Debug, PartialEq, Eq, Ord, PartialOrd, Hash)]
        pub enum IntrinsicName {
            $($variant,)*
        }

        impl IntrinsicName {
            /// Every kind, in A:527-534's order.
            pub const ALL: &'static [IntrinsicName] = &[$(IntrinsicName::$variant,)*];

            /// The `@intrinsic("...")` argument: the kind's name.
            pub fn name(self) -> &'static str {
                match self {
                    $(IntrinsicName::$variant => stringify!($variant),)*
                }
            }

            /// Whether a safe declaration may name it, or mirbuild emit it in safe
            /// code.
            pub fn is_safe(self) -> bool {
                match self {
                    $(IntrinsicName::$variant => $safe,)*
                }
            }
        }

        impl IntrinsicKind {
            /// The kind's name.
            pub fn name(&self) -> IntrinsicName {
                match self {
                    $(IntrinsicKind::$variant { .. } => IntrinsicName::$variant,)*
                }
            }
        }
    };
}

define_intrinsics! {
    // The value at a pointer, whose place is left as it is, and one stored with no
    // drop of the old: `read` and `write`.
    MemRead = false,
    MemWrite = false,
    // (p: *T, n: isize) -> *T: `n` elements on, which stays in its allocation.
    PtrAdd = true,
    VolatileRead = false,
    VolatileWrite = false,
    ReadUnaligned = false,
    WriteUnaligned = false,
    MemCopy = false,
    MemCopyOverlap = false,
    MemSet = false,
    AtomicLoad = true,
    AtomicStore = true,
    AtomicExchange = true,
    AtomicAlu(AluOp) = true,
    AtomicIncDecTest(bool) = true,
    AtomicBitTest(bool) = true,
    AtomicFence = true,
    AtomicCompareExchange = true,
    AtomicFetchAdd = true,
    MulWideU32 = true,
    DivWideU32 = false,
    CpuHas(Feature) = true,
    SizeOf(Ty) = true,
    AlignOf(Ty) = true,
    OffsetOf(Ty, FieldIdx) = true,
    AllocArray(Ty) = true,
    ToBitsCanon = true,
    FromBits = true,
    SliceFromRaw(Ty) = false,
    // (p: *u8, n: usize) -> &string: a part of a string, which is only read.
    StrFromRaw = false,
    // The low bits of an integer at another integer type's width ([K15]).
    IntWrap = true,
    // Two integers of one type, with no overflow check: what a library body generic
    // in the integer type cannot write.
    IntAdd = true,
    IntSub = true,
    IntMul = true,
    IntShl = true,
    IntShr = true,
    IntLess = true,
    // A float at another float type, rounded when that is narrower.
    FloatCast = true,
}

impl IntrinsicName {
    /// The kind `@intrinsic(name)` names; an unknown name is EN0806 in sema.
    pub fn from_name(name: &str) -> Option<IntrinsicName> {
        IntrinsicName::ALL
            .iter()
            .copied()
            .find(|k| k.name() == name)
    }

    /// The kind this name makes at a call whose first type argument is `first`: the
    /// payload-free kinds, the kinds whose payload is that type, and the atomic ones,
    /// where the member's own name, `member`, says which operation it is. `cpu.has`
    /// and `offsetOf` are compiler forms, so no declaration names their kinds.
    pub fn kind(self, member: Option<Symbol>, first: Option<Ty>) -> Option<IntrinsicKind> {
        use IntrinsicName as N;
        let member = member.map_or("", Symbol::as_str);
        Some(match self {
            N::MemRead => IntrinsicKind::MemRead,
            N::MemWrite => IntrinsicKind::MemWrite,
            N::PtrAdd => IntrinsicKind::PtrAdd,
            N::VolatileRead => IntrinsicKind::VolatileRead,
            N::VolatileWrite => IntrinsicKind::VolatileWrite,
            N::ReadUnaligned => IntrinsicKind::ReadUnaligned,
            N::WriteUnaligned => IntrinsicKind::WriteUnaligned,
            N::MemCopy => IntrinsicKind::MemCopy,
            N::MemCopyOverlap => IntrinsicKind::MemCopyOverlap,
            N::MemSet => IntrinsicKind::MemSet,
            N::AtomicLoad => IntrinsicKind::AtomicLoad,
            N::AtomicStore => IntrinsicKind::AtomicStore,
            N::AtomicExchange => IntrinsicKind::AtomicExchange,
            N::AtomicFence => IntrinsicKind::AtomicFence,
            N::AtomicCompareExchange => IntrinsicKind::AtomicCompareExchange,
            N::AtomicFetchAdd => IntrinsicKind::AtomicFetchAdd,
            N::MulWideU32 => IntrinsicKind::MulWideU32,
            N::DivWideU32 => IntrinsicKind::DivWideU32,
            N::ToBitsCanon => IntrinsicKind::ToBitsCanon,
            N::FromBits => IntrinsicKind::FromBits,
            N::StrFromRaw => IntrinsicKind::StrFromRaw,
            N::IntWrap => IntrinsicKind::IntWrap,
            N::IntAdd => IntrinsicKind::IntAdd,
            N::IntSub => IntrinsicKind::IntSub,
            N::IntMul => IntrinsicKind::IntMul,
            N::IntShl => IntrinsicKind::IntShl,
            N::IntShr => IntrinsicKind::IntShr,
            N::IntLess => IntrinsicKind::IntLess,
            N::FloatCast => IntrinsicKind::FloatCast,
            N::SizeOf => IntrinsicKind::SizeOf(first?),
            N::AlignOf => IntrinsicKind::AlignOf(first?),
            N::AllocArray => IntrinsicKind::AllocArray(first?),
            N::SliceFromRaw => IntrinsicKind::SliceFromRaw(first?),
            N::AtomicAlu => IntrinsicKind::AtomicAlu(match member {
                "add" => AluOp::Add,
                "sub" => AluOp::Sub,
                "and" => AluOp::And,
                "or" => AluOp::Or,
                "xor" => AluOp::Xor,
                _ => return None,
            }),
            N::AtomicIncDecTest => IntrinsicKind::AtomicIncDecTest(member == "incAndTestZero"),
            N::AtomicBitTest => IntrinsicKind::AtomicBitTest(member == "testAndSet"),
            N::CpuHas | N::OffsetOf => return None,
        })
    }
}

impl IntrinsicKind {
    /// Whether the kind's safety bit is set.
    pub fn is_safe(&self) -> bool {
        self.name().is_safe()
    }

    /// The type the kind is of.
    pub fn ty_mut(&mut self) -> Option<&mut Ty> {
        match self {
            IntrinsicKind::SizeOf(t)
            | IntrinsicKind::AlignOf(t)
            | IntrinsicKind::OffsetOf(t, _)
            | IntrinsicKind::AllocArray(t)
            | IntrinsicKind::SliceFromRaw(t) => Some(t),
            _ => None,
        }
    }

    /// `CpuHas` of the feature spelled `feature` (`sse2`), for a reader that cannot
    /// name `enrang-target`'s `Feature`, as the MIR text parser.
    pub fn cpu_has_named(feature: &str) -> Option<IntrinsicKind> {
        Feature::from_name(feature).map(IntrinsicKind::CpuHas)
    }
}

impl fmt::Display for IntrinsicName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}
