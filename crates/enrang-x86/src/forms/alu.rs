//! Integer arithmetic and logic.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

macro_rules! binary {
    ($($name:ident $n:tt)*) => {
        rows! {$(
            $name [RM R] [(8 * $n + 1)] r  BWDQ ANY I86;
            $name [R RM] [(8 * $n + 3)] r  BWDQ ANY I86;
            $name [RM S8] [0x83]        $n WDQ  ANY I86;
            $name [A I]  [(8 * $n + 5)] -  BWDQ ANY I86;
            $name [RM I] [0x81]         $n BWDQ ANY I86;
        )*}
    };
}

pub(super) const BINARY: &[Row] = binary!(Add 0 Or 1 Adc 2 Sbb 3 And 4 Sub 5 Xor 6 Cmp 7);

pub(super) const OTHER: &[Row] = rows! {
    Test       [RM R]     [0x85]      r BWDQ ANY    I86;
    Test       [R RM]     [0x85]      r BWDQ ANY    I86;
    Test       [A I]      [0xA9]      - BWDQ ANY    I86;
    Test       [RM I]     [0xF7]      0 BWDQ ANY    I86;
    Inc        [O]        [0x40]      - WD   NO64   I86;
    Inc        [RM]       [0xFF]      0 BWDQ ANY    I86;
    Dec        [O]        [0x48]      - WD   NO64   I86;
    Dec        [RM]       [0xFF]      1 BWDQ ANY    I86;
    Not        [RM]       [0xF7]      2 BWDQ ANY    I86;
    Neg        [RM]       [0xF7]      3 BWDQ ANY    I86;
    Mul        [RM]       [0xF7]      4 BWDQ ANY    I86;
    Imul       [RM]       [0xF7]      5 BWDQ ANY    I86;
    Div        [RM]       [0xF7]      6 BWDQ ANY    I86;
    Idiv       [RM]       [0xF7]      7 BWDQ ANY    I86;
    Imul       [R RM]     [0x0F 0xAF] r WDQ  ANY    I386;
    Imul       [R RM S8]  [0x6B]      r WDQ  ANY    I386;
    Imul       [R RM I]   [0x69]      r WDQ  ANY    I386;
    Imul       [R2 S8]    [0x6B]      r WDQ  ANY    I386;
    Imul       [R2 I]     [0x69]      r WDQ  ANY    I386;
    Lea        [R M]      [0x8D]      r WDQ  ANY    I86;
    Cbw        []         [0x98]      - W    ANY    I86;
    Cwde       []         [0x98]      - D    ANY    I86;
    Cdqe       []         [0x98]      - Q    ONLY64 I86;
    Cwd        []         [0x99]      - W    ANY    I86;
    Cdq        []         [0x99]      - D    ANY    I86;
    Cqo        []         [0x99]      - Q    ONLY64 I86;
    Daa        []         [0x27]      - N    NO64   I86;
    Das        []         [0x2F]      - N    NO64   I86;
    Aaa        []         [0x37]      - N    NO64   I86;
    Aas        []         [0x3F]      - N    NO64   I86;
    Aam        []         [0xD4 0x0A] - N    NO64   I86;
    Aam        [U8]       [0xD4]      - N    NO64   I86;
    Aad        []         [0xD5 0x0A] - N    NO64   I86;
    Aad        [U8]       [0xD5]      - N    NO64   I86;
    Xadd       [RM R]     [0x0F 0xC1] r BWDQ ANY    XADD;
    Cmpxchg    [RM R]     [0x0F 0xB1] r BWDQ ANY    CMPXCHG;
    // No register form: with `lock` it hangs a Pentium (ARCHITECTURE 8.5).
    Cmpxchg8b  [M64]      [0x0F 0xC7] 1 N    ANY    CMPXCHG8B;
    // CPUID has a bit of its own for it, and every chip with SSSE3 has that bit too.
    Cmpxchg16b [M128]     [0x0F 0xC7] 1 Q    ONLY64 SSSE3;
    Bswap      [O]        [0x0F 0xC8] - DQ   ANY    BSWAP;
};
