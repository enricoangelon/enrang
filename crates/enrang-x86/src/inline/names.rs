//! The names a template can hold besides mnemonics: registers, and instructions that are
//! refused by name.

use enrang_target::{Reg, Xmm};

use crate::operand::{HighReg, MemSize, Mode, SegReg, Width};

/// What the name of a register stands for.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(super) enum Named {
    General(Reg, Width),
    High(HighReg),
    Seg(SegReg),
    Cr(u8),
    Dr(u8),
    Xmm(Xmm),
    /// `st`, which a number in parentheses may follow.
    St,
    Mmx,
    /// `eip` or `rip`.
    Ip,
}

const GENERAL: [(Width, [&str; 16]); 4] = [
    (
        Width::B,
        [
            "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b",
            "r12b", "r13b", "r14b", "r15b",
        ],
    ),
    (
        Width::W,
        [
            "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w",
            "r13w", "r14w", "r15w",
        ],
    ),
    (
        Width::D,
        [
            "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d",
            "r12d", "r13d", "r14d", "r15d",
        ],
    ),
    (
        Width::Q,
        [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15",
        ],
    ),
];

const HIGH: [(&str, HighReg); 4] = [
    ("ah", HighReg::Ah),
    ("ch", HighReg::Ch),
    ("dh", HighReg::Dh),
    ("bh", HighReg::Bh),
];

const CONTROL: [(&str, u8); 5] = [("cr0", 0), ("cr2", 2), ("cr3", 3), ("cr4", 4), ("cr8", 8)];

const DEBUG: [&str; 8] = ["dr0", "dr1", "dr2", "dr3", "dr4", "dr5", "dr6", "dr7"];

const MMX: [&str; 8] = ["mm0", "mm1", "mm2", "mm3", "mm4", "mm5", "mm6", "mm7"];

/// Every register, by name.
fn all() -> impl Iterator<Item = (&'static str, Named)> {
    let general = GENERAL.iter().flat_map(|(width, names)| {
        (names.iter().zip(Reg::ALL)).map(|(name, reg)| (*name, Named::General(reg, *width)))
    });
    general
        .chain(HIGH.map(|(name, reg)| (name, Named::High(reg))))
        .chain(SegReg::ALL.map(|seg| (seg.name(), Named::Seg(seg))))
        .chain(CONTROL.map(|(name, n)| (name, Named::Cr(n))))
        .chain((DEBUG.iter().zip(0..)).map(|(name, n)| (*name, Named::Dr(n))))
        .chain(Xmm::ALL.map(|x| (x.name(), Named::Xmm(x))))
        .chain([("st", Named::St), ("eip", Named::Ip), ("rip", Named::Ip)])
        .chain(MMX.map(|name| (name, Named::Mmx)))
}

impl Named {
    /// Whether `mode` has the register.
    pub(super) fn exists_in(self, mode: Mode) -> bool {
        mode == Mode::M64
            || match self {
                Named::General(reg, width) => {
                    reg.number() < if width == Width::B { 4 } else { 8 } && width != Width::Q
                }
                Named::Xmm(x) => x.number() < 8,
                Named::Cr(n) => n < 8,
                Named::Ip => false,
                Named::High(_) | Named::Seg(_) | Named::Dr(_) | Named::St | Named::Mmx => true,
            }
    }
}

/// The register `name`, in lower case.
pub(super) fn register(name: &str) -> Option<Named> {
    all()
        .find(|&(spelling, _)| spelling == name)
        .map(|(_, named)| named)
}

/// The registers an operand can name in `mode`.
pub(super) fn registers(mode: Mode) -> Vec<&'static str> {
    all()
        .filter(|(_, named)| !matches!(named, Named::Mmx | Named::Ip) && named.exists_in(mode))
        .map(|(name, _)| name)
        .collect()
}

/// Whether `name` is one slip away from a register: one character changed, added, left out,
/// or swapped with the next. One letter is no slip but a name.
pub(super) fn looks_like_register(name: &str) -> bool {
    name.len() > 1 && all().any(|(register, _)| one_slip(name.as_bytes(), register.as_bytes()))
}

fn one_slip(a: &[u8], b: &[u8]) -> bool {
    let same = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let (a, b) = (&a[same..], &b[same..]);
    match (a, b) {
        ([], [_]) | ([_], []) => true,
        ([_, a @ ..], [_, b @ ..]) if a == b => true,
        ([_, rest @ ..], b) | (b, [_, rest @ ..]) if rest == b => true,
        ([a1, a2, a @ ..], [b1, b2, b @ ..]) => a1 == b2 && a2 == b1 && a == b,
        _ => false,
    }
}

pub(super) fn memory_size(name: &str) -> Option<MemSize> {
    Some(match name {
        "byte" => MemSize::Byte,
        "word" => MemSize::Word,
        "dword" => MemSize::Dword,
        "fword" => MemSize::Fword,
        "qword" => MemSize::Qword,
        "tbyte" => MemSize::Tbyte,
        "oword" | "xmmword" => MemSize::Oword,
        _ => return None,
    })
}

/// Whether `name` is an MMX, 3DNow! or packed SSE instruction, up to SSE4.2.
pub(super) fn is_vector(name: &str) -> bool {
    VECTOR.contains(&name)
}

#[rustfmt::skip]
const VECTOR: &[&str] = &[
    // MMX.
    "emms", "packssdw", "packsswb", "packuswb", "paddb", "paddd", "paddsb", "paddsw", "paddusb",
    "paddusw", "paddw", "pand", "pandn", "pcmpeqb", "pcmpeqd", "pcmpeqw", "pcmpgtb", "pcmpgtd",
    "pcmpgtw", "pmaddwd", "pmulhw", "pmullw", "por", "pslld", "psllq", "psllw", "psrad", "psraw",
    "psrld", "psrlq", "psrlw", "psubb", "psubd", "psubsb", "psubsw", "psubusb", "psubusw", "psubw",
    "punpckhbw", "punpckhdq", "punpckhwd", "punpcklbw", "punpckldq", "punpcklwd", "pxor",
    // 3DNow! and what K7 added to it.
    "femms", "pavgusb", "pf2id", "pf2iw", "pfacc", "pfadd", "pfcmpeq", "pfcmpge", "pfcmpgt", "pfmax",
    "pfmin", "pfmul", "pfnacc", "pfpnacc", "pfrcp", "pfrcpit1", "pfrcpit2", "pfrsqit1", "pfrsqrt",
    "pfsub", "pfsubr", "pi2fd", "pi2fw", "pmulhrw", "pswapd",
    // SSE.
    "addps", "andnps", "andps", "cmpps", "cvtpi2ps", "cvtps2pi", "cvttps2pi", "divps", "maskmovq",
    "maxps", "minps", "movaps", "movhlps", "movhps", "movlhps", "movlps", "movmskps", "movntps",
    "movntq", "movups", "mulps", "orps", "pavgb", "pavgw", "pextrw", "pinsrw", "pmaxsw", "pmaxub",
    "pminsw", "pminub", "pmovmskb", "pmulhuw", "psadbw", "pshufw", "rcpps", "rsqrtps", "shufps",
    "sqrtps", "subps", "unpckhps", "unpcklps", "xorps",
    // SSE2.
    "addpd", "andnpd", "andpd", "cmppd", "cvtdq2pd", "cvtdq2ps", "cvtpd2dq", "cvtpd2pi", "cvtpd2ps",
    "cvtpi2pd", "cvtps2dq", "cvtps2pd", "cvttpd2dq", "cvttpd2pi", "cvttps2dq", "divpd", "maskmovdqu",
    "maxpd", "minpd", "movapd", "movdq2q", "movdqa", "movdqu", "movhpd", "movlpd", "movmskpd",
    "movntdq", "movntpd", "movq2dq", "movupd", "mulpd", "orpd", "paddq", "pmuludq", "pshufd",
    "pshufhw", "pshuflw", "pslldq", "psrldq", "psubq", "punpckhqdq", "punpcklqdq", "shufpd", "sqrtpd",
    "subpd", "unpckhpd", "unpcklpd", "xorpd",
    // SSE3 and SSSE3.
    "addsubpd", "addsubps", "haddpd", "haddps", "hsubpd", "hsubps", "lddqu", "movddup", "movshdup",
    "movsldup", "pabsb", "pabsd", "pabsw", "palignr", "phaddd", "phaddsw", "phaddw", "phsubd",
    "phsubsw", "phsubw", "pmaddubsw", "pmulhrsw", "pshufb", "psignb", "psignd", "psignw",
    // SSE4.
    "blendpd", "blendps", "blendvpd", "blendvps", "dppd", "dpps", "extractps", "insertps",
    "movntdqa", "mpsadbw", "packusdw", "pblendvb", "pblendw", "pcmpeqq", "pcmpestri", "pcmpestrm",
    "pcmpgtq", "pcmpistri", "pcmpistrm", "pextrb", "pextrd", "pextrq", "phminposuw", "pinsrb",
    "pinsrd", "pinsrq", "pmaxsb", "pmaxsd", "pmaxud", "pmaxuw", "pminsb", "pminsd", "pminud",
    "pminuw", "pmovsxbd", "pmovsxbq", "pmovsxbw", "pmovsxdq", "pmovsxwd", "pmovsxwq", "pmovzxbd",
    "pmovzxbq", "pmovzxbw", "pmovzxdq", "pmovzxwd", "pmovzxwq", "pmuldq", "pmulld", "ptest",
    "roundpd", "roundps",
];
