//! Shifts, rotates, bit tests and `setcc`.

use super::per_condition;
use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;
use crate::operand::Cond;

macro_rules! shifts {
    ($($name:ident $n:tt)*) => {
        rows! {$(
            $name [RM ONE] [0xD1] $n BWDQ ANY I86;
            $name [RM CL]  [0xD3] $n BWDQ ANY I86;
            $name [RM U8]  [0xC1] $n BWDQ ANY I386;
        )*}
    };
}

pub(super) const SHIFTS: &[Row] = shifts!(Rol 0 Ror 1 Rcl 2 Rcr 3 Shl 4 Shr 5 Sar 7);

macro_rules! tests {
    ($($name:ident $opcode:tt $n:tt)*) => {
        rows! {$(
            $name [RM R]  [0x0F $opcode] r  WDQ ANY I386;
            $name [RM U8] [0x0F 0xBA]    $n WDQ ANY I386;
        )*}
    };
}

pub(super) const TESTS: &[Row] = tests!(Bt 0xA3 4 Bts 0xAB 5 Btr 0xB3 6 Btc 0xBB 7);

pub(super) const OTHER: &[Row] = rows! {
    Shld   [RM R U8] [0x0F 0xA4]      r WDQ ANY I386;
    Shld   [RM R CL] [0x0F 0xA5]      r WDQ ANY I386;
    Shrd   [RM R U8] [0x0F 0xAC]      r WDQ ANY I386;
    Shrd   [RM R CL] [0x0F 0xAD]      r WDQ ANY I386;
    Bsf    [R RM]    [0x0F 0xBC]      r WDQ ANY I386;
    Bsr    [R RM]    [0x0F 0xBD]      r WDQ ANY I386;
    Popcnt [R RM]    [0xF3 0x0F 0xB8] r WDQ ANY POPCNT;
};

macro_rules! set {
    ($($cc:ident $n:tt,)*) => {
        rows! {$((Set(Cond::$cc)) [RM8] [0x0F (0x90 + $n)] 0 N ANY I386;)*}
    };
}

pub(super) const SET: &[Row] = per_condition!(set);
