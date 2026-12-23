//! Checks of emitted machine code (TESTING 15.4 items 3, 4 and 9).
//!
//! [`audit_text`] reads a section with the test-only decoder and judges it by the
//! decoder's own feature table. [`round_trip`] asks `objdump` and `as` instead, so
//! that a mistake of the decoder does not hide one of the compiler.

use std::collections::BTreeSet;
use std::fmt::{self, Write};
use std::path::Path;
use std::process::Output;
use std::{fs, io};

use crate::decode::{Fault, Features, Mode, decode_all};
use crate::elf::Elf;
use crate::skip::{ToolPath, skip_oracle, tool};
use crate::temp::TempDir;

/// Instructions that compiled code never contains (ARCHITECTURE 8.5).
pub const ERRATA: [&str; 5] = ["popa", "popad", "enter", "ud2", "loop"];

/// A section of code and what it may use.
#[derive(Copy, Clone, Debug)]
pub struct Text<'a> {
    pub bytes: &'a [u8],
    pub address: u64,
    pub mode: Mode,
    pub allowed: Features,
}

/// What is wrong with an instruction.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Problem {
    /// The section has no instruction, so nothing was checked.
    Empty,
    /// The bytes are no instruction. Nothing after them was read, and branches to
    /// what follows are not judged.
    Undecodable(Fault),
    /// A relative branch to an address where no instruction of the section starts.
    Branch(u64),
    /// The instruction needs these features, which are not allowed.
    Features(Features),
    /// The instruction is one of [`ERRATA`].
    Errata,
}

/// One problem, and where it is.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Finding {
    /// From the start of the section.
    pub offset: usize,
    pub address: u64,
    /// The instruction, or the first of the bytes that are none.
    pub text: String,
    pub problem: Problem,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Finding {
            offset,
            address,
            text,
            problem,
        } = self;
        write!(f, "offset {offset:#x}, address {address:#x}: `{text}` ")?;
        match problem {
            Problem::Empty => f.write_str("has no instruction"),
            Problem::Undecodable(fault) => write!(f, "does not decode: {fault:?}"),
            Problem::Branch(to) => {
                write!(
                    f,
                    "goes to {to:#x}, where no instruction of the section starts"
                )
            }
            Problem::Features(missing) => write!(f, "needs {missing}"),
            Problem::Errata => f.write_str("is never emitted, because of processor errata"),
        }
    }
}

/// Checks that every byte of a section belongs to an instruction, that every
/// relative branch goes to the start of one, and that none needs a feature outside
/// the allowed set or is one of [`ERRATA`]. Returns how many instructions there are,
/// or every problem in the order of the bytes.
pub fn audit_text(text: &Text) -> Result<usize, Vec<Finding>> {
    let (insts, error) = decode_all(text.bytes, text.address, text.mode);
    let starts: BTreeSet<u64> = insts.iter().map(|inst| inst.address).collect();
    let mut findings = Vec::new();
    let mut find = |address: u64, text_of: String, problem| {
        findings.push(Finding {
            offset: address.wrapping_sub(text.address) as usize,
            address,
            text: text_of,
            problem,
        });
    };
    let unread = error.map(|error| {
        let start = text.address.wrapping_add(error.offset as u64);
        start..text.address.wrapping_add(text.bytes.len() as u64)
    });
    for inst in &insts {
        if let Some(to) = inst.target()
            && !starts.contains(&to)
            && !unread.as_ref().is_some_and(|unread| unread.contains(&to))
        {
            find(inst.address, inst.text(), Problem::Branch(to));
        }
        let missing = text.allowed.missing(inst.needs);
        if !missing.is_empty() {
            find(inst.address, inst.text(), Problem::Features(missing));
        }
        if ERRATA.contains(&inst.mnemonic) {
            find(inst.address, inst.text(), Problem::Errata);
        }
    }
    if let Some(error) = error {
        let bytes = &text.bytes[error.offset..];
        let shown: Vec<_> = bytes.iter().take(15).map(|b| format!("{b:02x}")).collect();
        let address = text.address.wrapping_add(error.offset as u64);
        find(address, shown.join(" "), Problem::Undecodable(error.fault));
    } else if insts.is_empty() {
        find(text.address, String::new(), Problem::Empty);
    }
    if findings.is_empty() {
        Ok(insts.len())
    } else {
        Err(findings)
    }
}

/// One line of `objdump -d -w` or `-D -w`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct DisasmLine<'a> {
    pub address: u64,
    /// How many bytes the line shows.
    pub len: usize,
    /// The instruction as printed, with its padding and its notes.
    pub text: &'a str,
}

/// The instruction lines of an `objdump` listing: an address, the bytes and the
/// text, separated by tabs.
pub fn disassembly(listing: &str) -> impl Iterator<Item = DisasmLine<'_>> {
    listing.lines().filter_map(|line| {
        let mut fields = line.splitn(3, '\t');
        let address = fields.next()?.trim_start().strip_suffix(':')?;
        let address = u64::from_str_radix(address, 16).ok()?;
        let len = fields.next()?.split_ascii_whitespace().count();
        let text = fields.next().unwrap_or("").trim_end();
        Some(DisasmLine { address, len, text })
    })
}

/// An instruction that `as` does not accept at a level.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Rejection {
    pub address: u64,
    /// The line given to `as`, in AT&T syntax.
    pub line: String,
    pub message: String,
}

impl fmt::Display for Rejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#x}: `{}`: {}", self.address, self.line, self.message)
    }
}

/// What `as` said of a disassembled file.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct RoundTrip {
    /// How many instructions it was asked about.
    pub instructions: usize,
    pub rejected: Vec<Rejection>,
}

/// Disassembles the code sections of an ELF file with `objdump` and assembles every
/// line again with `as -march=<march>` (TESTING 15.4 item 3).
///
/// `None` means that a tool is missing, which is noted as one skipped oracle test.
/// An error is a check that did not take place: a file with no code sections, bytes
/// that `objdump` left out, a `march` that `as` does not know, or a message that is
/// not about the level.
pub fn round_trip(path: &Path, march: &str) -> Result<Option<RoundTrip>, String> {
    let (Some(objdump), Some(assembler)) = (tool("objdump"), tool("as")) else {
        let missing = if tool("as").is_none() {
            "as"
        } else {
            "objdump"
        };
        skip_oracle(missing, 1, "not found");
        return Ok(None);
    };
    let at = |error: String| format!("{}: {error}", path.display());
    let elf = fs::read(path)
        .map_err(|error| at(error.to_string()))
        .and_then(|bytes| Elf::parse(&bytes).map_err(at))?;
    let size: u64 = elf.code().map(|section| section.size).sum();
    if size == 0 {
        return Err(at(
            "no section of code, so objdump would show nothing".to_owned()
        ));
    }

    let mut command = objdump.command();
    command
        .args(["-d", "-z", "-w"])
        .arg(path)
        .env("LC_ALL", "C");
    let output = command.output().map_err(|error| at(error.to_string()))?;
    if !output.status.success() {
        return Err(at(format!(
            "objdump: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let listing = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<DisasmLine> = disassembly(&listing).collect();
    let shown: usize = lines.iter().map(|line| line.len).sum();
    if shown as u64 != size {
        return Err(at(format!("objdump shows {shown} of {size} bytes of code")));
    }

    let sources: Vec<String> = lines.iter().map(assembler_line).collect();
    let is_64 = elf.is_64;
    let canary = assemble(&assembler, is_64, march, "nop\n").map_err(|e| at(e.to_string()))?;
    if !canary.status.success() {
        let message = String::from_utf8_lossy(&canary.stderr).trim().to_owned();
        return Err(format!("as does not take -march={march}: {message}"));
    }
    let output = assemble(&assembler, is_64, march, &(sources.join("\n") + "\n"))
        .map_err(|error| at(error.to_string()))?;
    let mut rejected = Vec::new();
    for (line, message) in assembler_errors(&String::from_utf8_lossy(&output.stderr)) {
        let index = line.checked_sub(1).filter(|&index| index < lines.len());
        let Some(index) = index.filter(|_| is_level_rejection(&message)) else {
            let source = index.map_or("", |index| sources[index].as_str());
            return Err(at(format!(
                "as did not judge line {line}, `{source}`: {message}"
            )));
        };
        rejected.push(Rejection {
            address: lines[index].address,
            line: sources[index].clone(),
            message,
        });
    }
    if output.status.success() != rejected.is_empty() {
        return Err(at(format!(
            "as: {}",
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(Some(RoundTrip {
        instructions: lines.len(),
        rejected,
    }))
}

/// Runs `as` over a source file.
fn assemble(assembler: &ToolPath, is_64: bool, march: &str, source: &str) -> io::Result<Output> {
    let dir = TempDir::new("round-trip");
    assembler
        .command()
        .arg(if is_64 { "--64" } else { "--32" })
        .arg(format!("-march={march}"))
        .arg("-o")
        .arg(dir.join("out.o"))
        .arg(dir.write("in.s", source))
        .env("LC_ALL", "C")
        .output()
}

/// The errors in what `as` prints, as line number and message.
pub fn assembler_errors(stderr: &str) -> impl Iterator<Item = (usize, String)> {
    stderr.lines().filter_map(|line| {
        let (place, message) = line.split_once(": Error: ")?;
        let number = place.rsplit(':').next()?.parse().ok()?;
        Some((number, message.to_owned()))
    })
}

/// Whether an error of `as` says that the instruction exists and the processor of
/// `-march` lacks it. These are the only two messages that do (TESTING 15.2).
pub fn is_level_rejection(message: &str) -> bool {
    message.contains("' is not supported on `") || message.starts_with("unsupported instruction `")
}

/// A line of `objdump` as a line for `as`: without notes, and with the target of a
/// branch as a number, since dropping it would leave a line that never assembles.
fn assembler_line(line: &DisasmLine) -> String {
    let text = line.text.split(['#', '<']).next().unwrap_or("").trim();
    let Some((before, target)) = text.rsplit_once(char::is_whitespace) else {
        return text.to_owned();
    };
    let name = before.split_whitespace().next_back().unwrap_or("");
    let branches = name.starts_with('j') || name.starts_with("call") || name.starts_with("loop");
    let Some(address) = u64::from_str_radix(target, 16).ok().filter(|_| branches) else {
        return text.to_owned();
    };
    let mut source = format!("{} ", before.trim_end());
    let _ = if name.starts_with("loop") || name.contains("cxz") {
        // `as` takes no number here, only a distance from where it is.
        write!(source, ".{:+}", address.wrapping_sub(line.address) as i64)
    } else {
        write!(source, "{address:#x}")
    };
    source
}
