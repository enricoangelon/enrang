//! String instructions, whose operands are all implied.

use crate::form::columns::*;
use crate::form::{Row, rows};
use crate::mnemonic::Mnemonic::*;

pub(super) const ROWS: &[Row] = rows! {
    Movsb [] [0xA5] - B ANY I86;
    Movsw [] [0xA5] - W ANY I86;
    Movsd [] [0xA5] - D ANY I86;
    Movsq [] [0xA5] - Q ANY I86;
    Cmpsb [] [0xA7] - B ANY I86;
    Cmpsw [] [0xA7] - W ANY I86;
    Cmpsd [] [0xA7] - D ANY I86;
    Cmpsq [] [0xA7] - Q ANY I86;
    Stosb [] [0xAB] - B ANY I86;
    Stosw [] [0xAB] - W ANY I86;
    Stosd [] [0xAB] - D ANY I86;
    Stosq [] [0xAB] - Q ANY I86;
    Lodsb [] [0xAD] - B ANY I86;
    Lodsw [] [0xAD] - W ANY I86;
    Lodsd [] [0xAD] - D ANY I86;
    Lodsq [] [0xAD] - Q ANY I86;
    Scasb [] [0xAF] - B ANY I86;
    Scasw [] [0xAF] - W ANY I86;
    Scasd [] [0xAF] - D ANY I86;
    Scasq [] [0xAF] - Q ANY I86;
    Insb  [] [0x6D] - B ANY I386;
    Insw  [] [0x6D] - W ANY I386;
    Insd  [] [0x6D] - D ANY I386;
    Outsb [] [0x6F] - B ANY I386;
    Outsw [] [0x6F] - W ANY I386;
    Outsd [] [0x6F] - D ANY I386;
};
