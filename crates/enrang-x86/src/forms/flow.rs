//! Jumps, calls, returns, interrupts and system calls.

use super::per_condition;
use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;
use crate::operand::Cond;

pub(super) const ROWS: &[Row] = rows! {
    Jmp      [REL8] [0xEB]      - N    ANY    I86;
    Jmp      [REL]  [0xE9]      - N    ANY    I86;
    Call     [REL]  [0xE8]      - N    ANY    I86;
    Jmp      [MB]   [0xFF]      4 N    ANY    I86;
    Jmp      [RM]   [0xFF]      4 W    NO64   I86;
    Jmp      [RR]   [0xFF]      4 D    ONLY16 I86;
    Jmp      [RM]   [0xFF]      4 D    ONLY32 I86;
    Jmp      [RM]   [0xFF]      4 Z    ONLY64 I86;
    Call     [MB]   [0xFF]      2 N    ANY    I86;
    Call     [RM]   [0xFF]      2 W    NO64   I86;
    Call     [RR]   [0xFF]      2 D    ONLY16 I86;
    Call     [RM]   [0xFF]      2 D    ONLY32 I86;
    Call     [RM]   [0xFF]      2 Z    ONLY64 I86;
    // Far, the offset as wide as the mode's operands, or 32 bits by name. A far pointer
    // in memory has its width: `dword ptr` is 16:16 and `fword ptr` is 16:32.
    Jmp      [FAR]  [0xEA]      - W    ONLY16 I86;
    Jmp      [FAR]  [0xEA]      - D    ONLY32 I86;
    Jmpd     [FAR]  [0xEA]      - D    NO64   I86;
    Jmp      [M32]  [0xFF]      5 W    ONLY16 I86;
    Jmp      [M48]  [0xFF]      5 D    ANY    I86;
    Call     [FAR]  [0x9A]      - W    ONLY16 I86;
    Call     [FAR]  [0x9A]      - D    ONLY32 I86;
    Calld    [FAR]  [0x9A]      - D    NO64   I86;
    Call     [M32]  [0xFF]      3 W    ONLY16 I86;
    Call     [M48]  [0xFF]      3 D    ANY    I86;
    Ret      []     [0xC3]      - N    ANY    I86;
    Ret      [U16]  [0xC2]      - N    ANY    I86;
    Retf     []     [0xCB]      - N    ANY    I86;
    Retf     [U16]  [0xCA]      - N    ANY    I86;
    Retfd    []     [0xCB]      - D    ANY    I86;
    Retfd    [U16]  [0xCA]      - D    ANY    I86;
    Retfq    []     [0xCB]      - Q    ONLY64 I86;
    Retfq    [U16]  [0xCA]      - Q    ONLY64 I86;
    Loop     [REL8] [0xE2]      - N    ANY    I86;
    Loope    [REL8] [0xE1]      - N    ANY    I86;
    Loopne   [REL8] [0xE0]      - N    ANY    I86;
    // The counter is as wide as an address, so an address-size prefix picks the other.
    Jcxz     [REL8] [0xE3]      - N    ONLY16 I86;
    Jcxz     [REL8] [0x67 0xE3] - N    ONLY32 I86;
    Jecxz    [REL8] [0x67 0xE3] - N    NO32   I386;
    Jecxz    [REL8] [0xE3]      - N    ONLY32 I386;
    Jrcxz    [REL8] [0xE3]      - N    ONLY64 LM;
    Int      [THREE] [0xCC]     - N    ANY    I86;
    Int      [U8]   [0xCD]      - N    ANY    I86;
    Int3     []     [0xCC]      - N    ANY    I86;
    Into     []     [0xCE]      - N    NO64   I86;
    Iret     []     [0xCF]      - N    ANY    I86;
    Iretw    []     [0xCF]      - W    ANY    I86;
    Iretd    []     [0xCF]      - D    ANY    I86;
    Iretq    []     [0xCF]      - Q    ONLY64 I86;
    Bound    [R M32] [0x62]     r W    NO64   I386;
    Bound    [R M64] [0x62]     r D    NO64   I386;
    Ud2      []     [0x0F 0x0B] - N    ANY    UD2;
    // `sysret` alone would leave 64-bit code for 32-bit code, so it has to be spelled out.
    Syscall  []     [0x0F 0x05] - N    ONLY64 LM;
    Sysretd  []     [0x0F 0x07] - D    ONLY64 LM;
    Sysretq  []     [0x0F 0x07] - Q    ONLY64 LM;
    // The Pentium Pro lacks these two, and AMD chips have them in 32-bit code only. Every
    // chip with FXSAVE has them there.
    Sysenter []     [0x0F 0x34] - N    ONLY32 FXSAVE;
    Sysexit  []     [0x0F 0x35] - N    ONLY32 FXSAVE;
};

macro_rules! jumps {
    ($($cc:ident $n:tt,)*) => {
        rows! {$(
            (J(Cond::$cc)) [REL8] [(0x70 + $n)]      - N ANY I86;
            (J(Cond::$cc)) [REL]  [0x0F (0x80 + $n)] - N ANY I386;
        )*}
    };
}

pub(super) const JUMPS: &[Row] = per_condition!(jumps);
