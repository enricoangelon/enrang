//! Flags, ports, descriptor tables and the processor's own state.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

pub(super) const ROWS: &[Row] = rows! {
    Cmc    []       [0xF5]           - N   ANY    I86;
    Clc    []       [0xF8]           - N   ANY    I86;
    Stc    []       [0xF9]           - N   ANY    I86;
    Cli    []       [0xFA]           - N   ANY    I86;
    Sti    []       [0xFB]           - N   ANY    I86;
    Cld    []       [0xFC]           - N   ANY    I86;
    Std    []       [0xFD]           - N   ANY    I86;
    In     [A U8]   [0xE5]           - BWD ANY    I86;
    In     [A DX]   [0xED]           - BWD ANY    I86;
    Out    [U8 A]   [0xE7]           - BWD ANY    I86;
    Out    [DX A]   [0xEF]           - BWD ANY    I86;
    Hlt    []       [0xF4]           - N   ANY    I86;
    Nop    []       [0x90]           - N   ANY    I86;
    Nop    [RM]     [0x0F 0x1F]      0 WDQ ANY    NOPL;
    // A chip that does not know it runs `rep nop`, which is `nop`.
    Pause  []       [0xF3 0x90]      - N   ANY    I386;
    // In 16-bit code these four move 24 bits of the base, and 32 as `fword ptr` or with a
    // `d`.
    Sgdt   [MB]     [0x0F 0x01]      0 N   ANY    I386;
    Sgdt   [M48]    [0x0F 0x01]      0 D   NO64   I386;
    Sgdtd  [MB]     [0x0F 0x01]      0 D   NO64   I386;
    Sidt   [MB]     [0x0F 0x01]      1 N   ANY    I386;
    Sidt   [M48]    [0x0F 0x01]      1 D   NO64   I386;
    Sidtd  [MB]     [0x0F 0x01]      1 D   NO64   I386;
    Lgdt   [MB]     [0x0F 0x01]      2 N   ANY    I386;
    Lgdt   [M48]    [0x0F 0x01]      2 D   NO64   I386;
    Lgdtd  [MB]     [0x0F 0x01]      2 D   NO64   I386;
    Lidt   [MB]     [0x0F 0x01]      3 N   ANY    I386;
    Lidt   [M48]    [0x0F 0x01]      3 D   NO64   I386;
    Lidtd  [MB]     [0x0F 0x01]      3 D   NO64   I386;
    Sldt   [RR]     [0x0F 0x00]      0 WDZ ANY    I386;
    Sldt   [M16]    [0x0F 0x00]      0 N   ANY    I386;
    Str    [RR]     [0x0F 0x00]      1 WDZ ANY    I386;
    Str    [M16]    [0x0F 0x00]      1 N   ANY    I386;
    Lldt   [RM16]   [0x0F 0x00]      2 N   ANY    I386;
    Ltr    [RM16]   [0x0F 0x00]      3 N   ANY    I386;
    Verr   [RM16]   [0x0F 0x00]      4 N   ANY    I386;
    Verw   [RM16]   [0x0F 0x00]      5 N   ANY    I386;
    Smsw   [RR]     [0x0F 0x01]      4 WDQ ANY    I386;
    Smsw   [M16]    [0x0F 0x01]      4 N   ANY    I386;
    Lmsw   [RM16]   [0x0F 0x01]      6 N   ANY    I386;
    Lar    [R RM16] [0x0F 0x02]      r WDZ ANY    I386;
    Lsl    [R RM16] [0x0F 0x03]      r WDZ ANY    I386;
    // The manuals give the selector the size of the result.
    Lar    [R RR]   [0x0F 0x02]      r DZ  ANY    I386;
    Lsl    [R RR]   [0x0F 0x03]      r DZ  ANY    I386;
    Arpl   [RM16 R16] [0x63]         r N   NO64   I386;
    Clts   []       [0x0F 0x06]      - N   ANY    I386;
    // The 486 brought these three together, and only `invlpg` names a feature.
    Invd   []       [0x0F 0x08]      - N   ANY    INVLPG;
    Wbinvd []       [0x0F 0x09]      - N   ANY    INVLPG;
    Invlpg [M]      [0x0F 0x01]      7 N   ANY    INVLPG;
    Cpuid  []       [0x0F 0xA2]      - N   ANY    CPUID;
    Rdtsc  []       [0x0F 0x31]      - N   ANY    RDTSC;
    Wrmsr  []       [0x0F 0x30]      - N   ANY    MSR;
    Rdmsr  []       [0x0F 0x32]      - N   ANY    MSR;
    Swapgs []       [0x0F 0x01 0xF8] - N   ONLY64 LM;
};
