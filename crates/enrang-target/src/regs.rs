//! Physical registers, as later crates name them.

use crate::spec::CodeMode;

/// Declares a register enum in hardware-number order, with `ALL` and `number`.
macro_rules! registers {
    ($(#[$doc:meta])* $name:ident: $($reg:ident)*) => {
        $(#[$doc])*
        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
        pub enum $name { $($reg,)* }

        impl $name {
            /// Every register, by hardware number.
            pub const ALL: [$name; 16] = [$($name::$reg,)*];

            /// The hardware number, as encoded in ModRM with REX.
            pub const fn number(self) -> u8 {
                self as u8
            }

            /// The registers `mode` can name.
            pub fn for_mode(mode: CodeMode) -> &'static [$name] {
                match mode {
                    CodeMode::M32 => &$name::ALL[..8],
                    CodeMode::M64 => &$name::ALL,
                }
            }
        }
    };
}

registers! {
    /// A general register. The width comes from the instruction: `Reg::Ax` is `eax`
    /// in 32-bit code and `rax` in 64-bit code.
    Reg: Ax Cx Dx Bx Sp Bp Si Di R8 R9 R10 R11 R12 R13 R14 R15
}

registers! {
    /// An SSE register.
    Xmm: Xmm0 Xmm1 Xmm2 Xmm3 Xmm4 Xmm5 Xmm6 Xmm7 Xmm8 Xmm9 Xmm10 Xmm11 Xmm12 Xmm13 Xmm14 Xmm15
}

const NAMES_32: [&str; 8] = ["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"];
const NAMES_64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
const XMM_NAMES: [&str; 16] = [
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
    "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];

impl Reg {
    /// The full-width name in `mode`, or `None` if `mode` cannot name this register.
    pub fn name(self, mode: CodeMode) -> Option<&'static str> {
        let names: &[&'static str] = match mode {
            CodeMode::M32 => &NAMES_32,
            CodeMode::M64 => &NAMES_64,
        };
        names.get(usize::from(self.number())).copied()
    }
}

impl Xmm {
    pub fn name(self) -> &'static str {
        XMM_NAMES[usize::from(self.number())]
    }
}

/// The width of a general register, or of an address.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Width {
    B,
    W,
    D,
    Q,
}

impl Width {
    pub const fn bytes(self) -> u32 {
        1 << self as u32
    }

    pub const fn bits(self) -> u32 {
        8 * self.bytes()
    }

    /// The width of so many bytes.
    pub fn of(bytes: u32) -> Option<Width> {
        [Width::B, Width::W, Width::D, Width::Q]
            .into_iter()
            .find(|w| w.bytes() == bytes)
    }
}

/// A register an `asm` names, with the width it names it at.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Phys {
    G(Reg, Width),
    /// `ah` to `bh`, by the register they are the second byte of.
    High(Reg),
    X(Xmm),
}

impl Phys {
    /// The general register it lies in.
    pub fn reg(self) -> Option<Reg> {
        match self {
            Phys::G(r, _) | Phys::High(r) => Some(r),
            Phys::X(_) => None,
        }
    }

    pub fn name(self) -> String {
        const LOW: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
        match self {
            Phys::X(x) => x.name().to_string(),
            Phys::High(r) => format!("{}h", &LOW[usize::from(r.number())][..1]),
            Phys::G(r, w) => match (LOW.get(usize::from(r.number())), w) {
                (Some(low), Width::W) => low.to_string(),
                (Some(low), Width::D) => format!("e{low}"),
                (Some(low), Width::Q) => format!("r{low}"),
                (Some(low), Width::B) => match low.strip_suffix('x') {
                    Some(letter) => format!("{letter}l"),
                    None => format!("{low}l"),
                },
                (None, w) => {
                    let suffix = ["b", "w", "d", ""][w as usize];
                    format!("r{}{suffix}", r.number())
                }
            },
        }
    }

    pub fn all() -> impl Iterator<Item = Phys> {
        let widths = [Width::Q, Width::D, Width::W, Width::B];
        let general = (Reg::ALL.iter()).flat_map(move |&r| widths.map(|w| Phys::G(r, w)));
        let high = Reg::ALL[..4].iter().map(|&r| Phys::High(r));
        let sse = Xmm::ALL.iter().map(|&x| Phys::X(x));
        general.chain(high).chain(sse)
    }

    /// The register that assembly calls `name`.
    pub fn parse(name: &str) -> Option<Phys> {
        Phys::all().find(|p| p.name() == name)
    }

    /// Whether code of `mode` can name it.
    pub fn valid_in(self, mode: CodeMode) -> bool {
        mode == CodeMode::M64
            || match self {
                Phys::G(r, w) => r.number() < if w == Width::B { 4 } else { 8 } && w != Width::Q,
                Phys::High(_) => true,
                Phys::X(x) => x.number() < 8,
            }
    }

    /// The width of a general register, and of the part of one.
    pub fn width(self) -> Option<Width> {
        match self {
            Phys::G(_, w) => Some(w),
            Phys::High(_) => Some(Width::B),
            Phys::X(_) => None,
        }
    }

    /// Whether the two share bits.
    pub fn meets(self, other: Phys) -> bool {
        match (self, other) {
            (Phys::High(_), Phys::G(_, Width::B)) | (Phys::G(_, Width::B), Phys::High(_)) => false,
            (Phys::X(a), Phys::X(b)) => a == b,
            _ => self.reg().is_some() && self.reg() == other.reg(),
        }
    }
}

/// A condition, by its number in `jcc`, `setcc` and `cmovcc`.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Cond {
    O,
    No,
    B,
    Ae,
    E,
    Ne,
    Be,
    A,
    S,
    Ns,
    P,
    Np,
    L,
    Ge,
    Le,
    G,
}

impl Cond {
    pub const ALL: [Cond; 16] = [
        Cond::O,
        Cond::No,
        Cond::B,
        Cond::Ae,
        Cond::E,
        Cond::Ne,
        Cond::Be,
        Cond::A,
        Cond::S,
        Cond::Ns,
        Cond::P,
        Cond::Np,
        Cond::L,
        Cond::Ge,
        Cond::Le,
        Cond::G,
    ];

    pub const fn number(self) -> u8 {
        self as u8
    }

    /// The condition that holds exactly when this one does not.
    pub fn negated(self) -> Cond {
        Cond::ALL[usize::from(self.number() ^ 1)]
    }
}
