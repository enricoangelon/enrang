//! Scalar SSE and SSE2, and the instructions that came with them for control and for
//! memory. There is no packed form, so no operand has to be aligned.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

macro_rules! arithmetic {
    ($($single:ident $double:ident $opcode:tt)*) => {
        rows! {$(
            $single [X XM32] [0xF3 0x0F $opcode] r N NO16 SSE;
            $double [X XM64] [0xF2 0x0F $opcode] r N NO16 SSE2;
        )*}
    };
}

pub(super) const ARITHMETIC: &[Row] = arithmetic! {
    Sqrtss Sqrtsd 0x51
    Addss  Addsd  0x58
    Mulss  Mulsd  0x59
    Subss  Subsd  0x5C
    Minss  Minsd  0x5D
    Divss  Divsd  0x5E
    Maxss  Maxsd  0x5F
};

pub(super) const OTHER: &[Row] = rows! {
    Movss     [X XM32]    [0xF3 0x0F 0x10] r N  NO16   SSE;
    Movss     [XM32 X]    [0xF3 0x0F 0x11] r N  NO16   SSE;
    MovsdX    [X XM64]    [0xF2 0x0F 0x10] r N  NO16   SSE2;
    MovsdX    [XM64 X]    [0xF2 0x0F 0x11] r N  NO16   SSE2;
    Movd      [X RM32]    [0x66 0x0F 0x6E] r N  NO16   SSE2;
    Movd      [RM32 X]    [0x66 0x0F 0x7E] r N  NO16   SSE2;
    Movq      [X XM64]    [0xF3 0x0F 0x7E] r N  NO16   SSE2;
    Movq      [XM64 X]    [0x66 0x0F 0xD6] r N  NO16   SSE2;
    Movq      [X RM]      [0x66 0x0F 0x6E] r Q  ONLY64 SSE2;
    Movq      [RM X]      [0x66 0x0F 0x7E] r Q  ONLY64 SSE2;
    Rcpss     [X XM32]    [0xF3 0x0F 0x53] r N  NO16   SSE;
    Rsqrtss   [X XM32]    [0xF3 0x0F 0x52] r N  NO16   SSE;
    Cmpss     [X XM32 U8] [0xF3 0x0F 0xC2] r N  NO16   SSE;
    CmpsdX    [X XM64 U8] [0xF2 0x0F 0xC2] r N  NO16   SSE2;
    Ucomiss   [X XM32]    [0x0F 0x2E]      r N  NO16   SSE;
    Comiss    [X XM32]    [0x0F 0x2F]      r N  NO16   SSE;
    Ucomisd   [X XM64]    [0x66 0x0F 0x2E] r N  NO16   SSE2;
    Comisd    [X XM64]    [0x66 0x0F 0x2F] r N  NO16   SSE2;
    Cvtss2sd  [X XM32]    [0xF3 0x0F 0x5A] r N  NO16   SSE2;
    Cvtsd2ss  [X XM64]    [0xF2 0x0F 0x5A] r N  NO16   SSE2;
    Cvtsi2ss  [X RM]      [0xF3 0x0F 0x2A] r DQ NO16   SSE;
    Cvtsi2sd  [X RM]      [0xF2 0x0F 0x2A] r DQ NO16   SSE2;
    Cvttss2si [R XM32]    [0xF3 0x0F 0x2C] r DQ NO16   SSE;
    Cvttsd2si [R XM64]    [0xF2 0x0F 0x2C] r DQ NO16   SSE2;
    Cvtss2si  [R XM32]    [0xF3 0x0F 0x2D] r DQ NO16   SSE;
    Cvtsd2si  [R XM64]    [0xF2 0x0F 0x2D] r DQ NO16   SSE2;
    Movnti    [MW R]      [0x0F 0xC3]      r DQ NO16   SSE2;
    Fxsave    [MB]        [0x0F 0xAE]      0 N  NO16   FXSAVE;
    Fxrstor   [MB]        [0x0F 0xAE]      1 N  NO16   FXSAVE;
    Fxsave64  [MB]        [0x0F 0xAE]      0 Q  ONLY64 FXSAVE;
    Fxrstor64 [MB]        [0x0F 0xAE]      1 Q  ONLY64 FXSAVE;
    Ldmxcsr   [M32]       [0x0F 0xAE]      2 N  NO16   SSE;
    Stmxcsr   [M32]       [0x0F 0xAE]      3 N  NO16   SSE;
    // CPUID has a bit of its own for it, and every chip with SSE2 has that bit too.
    Clflush   [M]         [0x0F 0xAE]      7 N  NO16   SSE2;
    Lfence    []          [0x0F 0xAE 0xE8] - N  NO16   SSE2;
    Mfence    []          [0x0F 0xAE 0xF0] - N  NO16   SSE2;
    Sfence    []          [0x0F 0xAE 0xF8] - N  NO16   SSE;
    Prefetchnta [M]       [0x0F 0x18]      0 N  NO16   SSE;
    Prefetcht0  [M]       [0x0F 0x18]      1 N  NO16   SSE;
    Prefetcht1  [M]       [0x0F 0x18]      2 N  NO16   SSE;
    Prefetcht2  [M]       [0x0F 0x18]      3 N  NO16   SSE;
};
