//! `push`, `pop` and stack frames. 64-bit code pushes and pops 64 or 16 bits, never 32.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

pub(super) const ROWS: &[Row] = rows! {
    Push   [O]       [0x50]      - WD NO64   I86;
    Push   [O]       [0x50]      - WZ ONLY64 I86;
    Push   [MB]      [0xFF]      6 N  ANY    I86;
    Push   [RM]      [0xFF]      6 WD NO64   I86;
    Push   [RM]      [0xFF]      6 WZ ONLY64 I86;
    // An immediate says nothing of its width, so `push` takes the mode's own.
    Push   [S8]      [0x6A]      - W  ONLY16 I386;
    Push   [S8]      [0x6A]      - D  ONLY32 I386;
    Push   [S8]      [0x6A]      - Z  ONLY64 I386;
    Push   [I]       [0x68]      - W  ONLY16 I386;
    Push   [I]       [0x68]      - D  ONLY32 I386;
    Push   [I]       [0x68]      - Z  ONLY64 I386;
    Pushw  [S8]      [0x6A]      - W  ANY    I386;
    Pushw  [I]       [0x68]      - W  ANY    I386;
    Pushd  [S8]      [0x6A]      - D  NO64   I386;
    Pushd  [I]       [0x68]      - D  NO64   I386;
    Push   [ES]      [0x06]      - N  NO64   I86;
    Push   [CS]      [0x0E]      - N  NO64   I86;
    Push   [SS]      [0x16]      - N  NO64   I86;
    Push   [DS]      [0x1E]      - N  NO64   I86;
    Push   [FS]      [0x0F 0xA0] - N  ANY    I386;
    Push   [GS]      [0x0F 0xA8] - N  ANY    I386;
    Pop    [O]       [0x58]      - WD NO64   I86;
    Pop    [O]       [0x58]      - WZ ONLY64 I86;
    Pop    [MB]      [0x8F]      0 N  ANY    I86;
    Pop    [RM]      [0x8F]      0 WD NO64   I86;
    Pop    [RM]      [0x8F]      0 WZ ONLY64 I86;
    Pop    [ES]      [0x07]      - N  NO64   I86;
    Pop    [SS]      [0x17]      - N  NO64   I86;
    Pop    [DS]      [0x1F]      - N  NO64   I86;
    Pop    [FS]      [0x0F 0xA1] - N  ANY    I386;
    Pop    [GS]      [0x0F 0xA9] - N  ANY    I386;
    Pusha  []        [0x60]      - N  NO64   I386;
    Pushaw []        [0x60]      - W  NO64   I386;
    Pushad []        [0x60]      - D  NO64   I386;
    Popa   []        [0x61]      - N  NO64   I386;
    Popaw  []        [0x61]      - W  NO64   I386;
    Popad  []        [0x61]      - D  NO64   I386;
    Pushf  []        [0x9C]      - N  ANY    I86;
    Pushfw []        [0x9C]      - W  ANY    I86;
    Pushfd []        [0x9C]      - D  NO64   I86;
    Pushfq []        [0x9C]      - Z  ONLY64 I86;
    Popf   []        [0x9D]      - N  ANY    I86;
    Popfw  []        [0x9D]      - W  ANY    I86;
    Popfd  []        [0x9D]      - D  NO64   I86;
    Popfq  []        [0x9D]      - Z  ONLY64 I86;
    Enter  [U16 U8]  [0xC8]      - N  ANY    I386;
    Leave  []        [0xC9]      - N  ANY    I386;
};
