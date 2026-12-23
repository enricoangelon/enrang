//! Moves between registers and memory.

use super::per_condition;
use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;
use crate::operand::Cond;

pub(super) const MOVES: &[Row] = rows! {
    Mov    [RM R]    [0x89]      r BWDQ ANY    I86;
    Mov    [R RM]    [0x8B]      r BWDQ ANY    I86;
    // The 64-bit form takes an 8-byte address, so it is never the shorter one.
    Mov    [A MO]    [0xA1]      - BWD  NO64   I86;
    Mov    [MO A]    [0xA3]      - BWD  NO64   I86;
    Mov    [O8 I8]   [0xB0]      - N    ANY    I86;
    Mov    [O I]     [0xB8]      - WD   ANY    I86;
    Mov    [RM I]    [0xC7]      0 BWDQ ANY    I86;
    Mov    [O I64]   [0xB8]      - Q    ONLY64 I86;
    Movabs [O I64]   [0xB8]      - Q    ONLY64 I86;
    Mov    [RR SEG]  [0x8C]      r WDZ  ANY    I86;
    Mov    [M16 SEG] [0x8C]      r N    ANY    I86;
    Mov    [SEGL RM16] [0x8E]    r N    ANY    I86;
    Mov    [SEGL RR32] [0x8E]    r N    ANY    I386;
    Mov    [SEGL RR64] [0x8E]    r N    ONLY64 LM;
    Mov    [RR32 CR] [0x0F 0x20] r N    NO64   I386;
    Mov    [RR64 CR] [0x0F 0x20] r N    ONLY64 I386;
    Mov    [CR RR32] [0x0F 0x22] r N    NO64   I386;
    Mov    [CR RR64] [0x0F 0x22] r N    ONLY64 I386;
    Mov    [RR32 CR4] [0x0F 0x20] r N   NO64   HAS_CR4;
    Mov    [RR64 CR4] [0x0F 0x20] r N   ONLY64 HAS_CR4;
    Mov    [CR4 RR32] [0x0F 0x22] r N   NO64   HAS_CR4;
    Mov    [CR4 RR64] [0x0F 0x22] r N   ONLY64 HAS_CR4;
    Mov    [RR64 CR8] [0x0F 0x20] r N   ONLY64 LM;
    Mov    [CR8 RR64] [0x0F 0x22] r N   ONLY64 LM;
    Mov    [RR32 DR] [0x0F 0x21] r N    NO64   I386;
    Mov    [RR64 DR] [0x0F 0x21] r N    ONLY64 I386;
    Mov    [DR RR32] [0x0F 0x23] r N    NO64   I386;
    Mov    [DR RR64] [0x0F 0x23] r N    ONLY64 I386;
    Movzx  [R RM8]   [0x0F 0xB6] r WDQ  ANY    I386;
    Movzx  [R RM16]  [0x0F 0xB7] r DQ   ANY    I386;
    Movsx  [R RM8]   [0x0F 0xBE] r WDQ  ANY    I386;
    Movsx  [R RM16]  [0x0F 0xBF] r DQ   ANY    I386;
    Movsxd [R RM32]  [0x63]      r Q    ONLY64 I386;
    // `xchg eax, eax` is no `nop` in 64-bit code: it clears the upper half of `rax`.
    Xchg   [A A]     [0x90]      - W    ANY    I86;
    Xchg   [A A]     [0x90]      - D    NO64   I86;
    Xchg   [A A]     [0x90]      - Z    ONLY64 I86;
    Xchg   [A OX]    [0x90]      - WDQ  ANY    I86;
    Xchg   [OX A]    [0x90]      - WDQ  ANY    I86;
    Xchg   [RM R]    [0x87]      r BWDQ ANY    I86;
    Xchg   [R RM]    [0x87]      r BWDQ ANY    I86;
    Lds    [R M32]   [0xC5]      r W    NO64   I86;
    Lds    [R M48]   [0xC5]      r D    NO64   I86;
    Les    [R M32]   [0xC4]      r W    NO64   I86;
    Les    [R M48]   [0xC4]      r D    NO64   I86;
    Lss    [R M32]   [0x0F 0xB2] r W    ANY    I386;
    Lss    [R M48]   [0x0F 0xB2] r D    ANY    I386;
    Lfs    [R M32]   [0x0F 0xB4] r W    ANY    I386;
    Lfs    [R M48]   [0x0F 0xB4] r D    ANY    I386;
    Lgs    [R M32]   [0x0F 0xB5] r W    ANY    I386;
    Lgs    [R M48]   [0x0F 0xB5] r D    ANY    I386;
    Xlat   []        [0xD7]      - N    ANY    I86;
    Lahf   []        [0x9F]      - N    NO64   I86;
    Sahf   []        [0x9E]      - N    NO64   I86;
    // Early 64-bit chips lack these two in 64-bit code. CPUID has a bit of its own for
    // them, and every chip with SSSE3 has that bit too.
    Lahf   []        [0x9F]      - N    ONLY64 SSSE3;
    Sahf   []        [0x9E]      - N    ONLY64 SSSE3;
};

macro_rules! cmov {
    ($($cc:ident $n:tt,)*) => {
        rows! {$((Cmov(Cond::$cc)) [R RM] [0x0F (0x40 + $n)] r WDQ ANY CMOV;)*}
    };
}

pub(super) const CMOVCC: &[Row] = per_condition!(cmov);
