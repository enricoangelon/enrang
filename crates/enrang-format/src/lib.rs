//! Writes linked images as files (ARCHITECTURE 9.2 and after).
#![forbid(unsafe_code)]

mod elf64;

pub use elf64::write_elf64;
