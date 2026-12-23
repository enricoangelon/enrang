//! x87: what probes the unit and saves its state, and the arithmetic that only the
//! compiler's own code uses.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

pub(super) const PROBES: &[Row] = rows! {
    Fninit []    [0xDB 0xE3] - N ANY FPU;
    Fnstsw [AX]  [0xDF 0xE0] - N ANY FPU;
    Fnstsw [M16] [0xDD]      7 N ANY FPU;
    Fnstcw [M16] [0xD9]      7 N ANY FPU;
    Fnsave [MB]  [0xDD]      6 N ANY FPU;
    Frstor [MB]  [0xDD]      4 N ANY FPU;
    Fwait  []    [0x9B]      - N ANY FPU;
};

/// `/n` of `D8`, `DC`, `DA` and `DE`: the operation, its popping twin and the one that
/// takes an integer. `$to` is where `st(i)` as destination starts. Subtraction and
/// division swap there with their reversed twins.
macro_rules! stack_arithmetic {
    ($($name:ident $pop:ident $int:ident $n:tt $to:tt)*) => {
        rows! {$(
            $name [M32]    [0xD8]                  $n N ANY FPU;
            $name [M64]    [0xDC]                  $n N ANY FPU;
            $name [ST0 ST] [0xD8 (0xC0 + 8 * $n)]  -  N ANY FPU;
            $name [ST ST0] [0xDC $to]              -  N ANY FPU;
            $pop  [ST ST0] [0xDE $to]              -  N ANY FPU;
            $int  [M32]    [0xDA]                  $n N ANY FPU;
            $int  [M16]    [0xDE]                  $n N ANY FPU;
        )*}
    };
}

pub(super) const STACK_ARITHMETIC: &[Row] = stack_arithmetic! {
    Fadd  Faddp  Fiadd  0 0xC0
    Fmul  Fmulp  Fimul  1 0xC8
    Fsub  Fsubp  Fisub  4 0xE8
    Fsubr Fsubrp Fisubr 5 0xE0
    Fdiv  Fdivp  Fidiv  6 0xF8
    Fdivr Fdivrp Fidivr 7 0xF0
};

pub(super) const ARITHMETIC: &[Row] = rows! {
    Fld      [M32]    [0xD9]      0 N ANY FPU;
    Fld      [M64]    [0xDD]      0 N ANY FPU;
    Fld      [M80]    [0xDB]      5 N ANY FPU;
    Fld      [ST]     [0xD9 0xC0] - N ANY FPU;
    Fst      [M32]    [0xD9]      2 N ANY FPU;
    Fst      [M64]    [0xDD]      2 N ANY FPU;
    Fst      [ST]     [0xDD 0xD0] - N ANY FPU;
    Fstp     [M32]    [0xD9]      3 N ANY FPU;
    Fstp     [M64]    [0xDD]      3 N ANY FPU;
    Fstp     [M80]    [0xDB]      7 N ANY FPU;
    Fstp     [ST]     [0xDD 0xD8] - N ANY FPU;
    Fild     [M16]    [0xDF]      0 N ANY FPU;
    Fild     [M32]    [0xDB]      0 N ANY FPU;
    Fild     [M64]    [0xDF]      5 N ANY FPU;
    Fist     [M16]    [0xDF]      2 N ANY FPU;
    Fist     [M32]    [0xDB]      2 N ANY FPU;
    Fistp    [M16]    [0xDF]      3 N ANY FPU;
    Fistp    [M32]    [0xDB]      3 N ANY FPU;
    Fistp    [M64]    [0xDF]      7 N ANY FPU;
    Fbld     [M80]    [0xDF]      4 N ANY FPU;
    Fbstp    [M80]    [0xDF]      6 N ANY FPU;
    Fcom     [M32]    [0xD8]      2 N ANY FPU;
    Fcom     [M64]    [0xDC]      2 N ANY FPU;
    Fcom     [ST]     [0xD8 0xD0] - N ANY FPU;
    Fcomp    [M32]    [0xD8]      3 N ANY FPU;
    Fcomp    [M64]    [0xDC]      3 N ANY FPU;
    Fcomp    [ST]     [0xD8 0xD8] - N ANY FPU;
    Fcompp   []       [0xDE 0xD9] - N ANY FPU;
    Ficom    [M16]    [0xDE]      2 N ANY FPU;
    Ficom    [M32]    [0xDA]      2 N ANY FPU;
    Ficomp   [M16]    [0xDE]      3 N ANY FPU;
    Ficomp   [M32]    [0xDA]      3 N ANY FPU;
    Fucom    [ST]     [0xDD 0xE0] - N ANY FPU;
    Fucomp   [ST]     [0xDD 0xE8] - N ANY FPU;
    Fucompp  []       [0xDA 0xE9] - N ANY FPU;
    Fcomi    [ST0 ST] [0xDB 0xF0] - N ANY FCOMI;
    Fcomip   [ST0 ST] [0xDF 0xF0] - N ANY FCOMI;
    Fucomi   [ST0 ST] [0xDB 0xE8] - N ANY FCOMI;
    Fucomip  [ST0 ST] [0xDF 0xE8] - N ANY FCOMI;
    Fcmovb   [ST0 ST] [0xDA 0xC0] - N ANY FCMOV;
    Fcmove   [ST0 ST] [0xDA 0xC8] - N ANY FCMOV;
    Fcmovbe  [ST0 ST] [0xDA 0xD0] - N ANY FCMOV;
    Fcmovu   [ST0 ST] [0xDA 0xD8] - N ANY FCMOV;
    Fcmovnb  [ST0 ST] [0xDB 0xC0] - N ANY FCMOV;
    Fcmovne  [ST0 ST] [0xDB 0xC8] - N ANY FCMOV;
    Fcmovnbe [ST0 ST] [0xDB 0xD0] - N ANY FCMOV;
    Fcmovnu  [ST0 ST] [0xDB 0xD8] - N ANY FCMOV;
    Fxch     []       [0xD9 0xC9] - N ANY FPU;
    Fxch     [ST]     [0xD9 0xC8] - N ANY FPU;
    Ffree    [ST]     [0xDD 0xC0] - N ANY FPU;
    Fnop     []       [0xD9 0xD0] - N ANY FPU;
    Fchs     []       [0xD9 0xE0] - N ANY FPU;
    Fabs     []       [0xD9 0xE1] - N ANY FPU;
    Ftst     []       [0xD9 0xE4] - N ANY FPU;
    Fxam     []       [0xD9 0xE5] - N ANY FPU;
    Fld1     []       [0xD9 0xE8] - N ANY FPU;
    Fldl2t   []       [0xD9 0xE9] - N ANY FPU;
    Fldl2e   []       [0xD9 0xEA] - N ANY FPU;
    Fldpi    []       [0xD9 0xEB] - N ANY FPU;
    Fldlg2   []       [0xD9 0xEC] - N ANY FPU;
    Fldln2   []       [0xD9 0xED] - N ANY FPU;
    Fldz     []       [0xD9 0xEE] - N ANY FPU;
    F2xm1    []       [0xD9 0xF0] - N ANY FPU;
    Fyl2x    []       [0xD9 0xF1] - N ANY FPU;
    Fptan    []       [0xD9 0xF2] - N ANY FPU;
    Fpatan   []       [0xD9 0xF3] - N ANY FPU;
    Fxtract  []       [0xD9 0xF4] - N ANY FPU;
    Fprem1   []       [0xD9 0xF5] - N ANY FPU;
    Fdecstp  []       [0xD9 0xF6] - N ANY FPU;
    Fincstp  []       [0xD9 0xF7] - N ANY FPU;
    Fprem    []       [0xD9 0xF8] - N ANY FPU;
    Fyl2xp1  []       [0xD9 0xF9] - N ANY FPU;
    Fsqrt    []       [0xD9 0xFA] - N ANY FPU;
    Fsincos  []       [0xD9 0xFB] - N ANY FPU;
    Frndint  []       [0xD9 0xFC] - N ANY FPU;
    Fscale   []       [0xD9 0xFD] - N ANY FPU;
    Fsin     []       [0xD9 0xFE] - N ANY FPU;
    Fcos     []       [0xD9 0xFF] - N ANY FPU;
    Fldcw    [M16]    [0xD9]      5 N ANY FPU;
    Fnclex   []       [0xDB 0xE2] - N ANY FPU;
    Fldenv   [MB]     [0xD9]      4 N ANY FPU;
    Fnstenv  [MB]     [0xD9]      6 N ANY FPU;
};
