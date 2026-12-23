//! Mnemonics with operands of every kind, most of which make no instruction: whatever our
//! inline assembler takes, `as` has to take too, and give it the same bytes.
//!
//! The reverse does not hold. `as` cuts an immediate that does not fit, lets some operands
//! be left out, and knows AT&T names and later forms.

use std::collections::BTreeSet;

use enrang_testkit::{Harness, Rng, rng_for, scaled, skip_oracle, tool};
use enrang_x86::{Assembler, Cond, InlineOptions, Mnemonic, Mode, forms, parse_inline};

use crate::bytes::EVERYTHING;
use crate::gas;
use crate::instances::{MODES, mode_name};
use crate::text::with_percent;

fn operands(mode: Mode) -> Vec<String> {
    let mut all: Vec<String> = [
        "bl", "ch", "bx", "ebx", "al", "ax", "eax", "cl", "dx", "5", "0x1234", "-1", "fs", "es",
        "cr0", "cr4", "dr0", "xmm1", "st", "st(1)",
    ]
    .map(str::to_owned)
    .to_vec();
    if mode == Mode::M64 {
        all.extend(["rbx", "rax", "r9", "r9d", "sil", "xmm9"].map(str::to_owned));
    }
    let address = match mode {
        Mode::M16 => "[bx+4]",
        Mode::M32 => "[ebx+4]",
        Mode::M64 => "[rbx+4]",
    };
    all.push(address.to_owned());
    for size in [
        "byte", "word", "dword", "fword", "qword", "tbyte", "xmmword",
    ] {
        all.push(format!("{size} ptr {address}"));
    }
    all
}

/// Each mnemonic alone and with each operand, and random ones with as many operands as one
/// of their forms has. One condition stands for them all.
fn lines(mode: Mode) -> Vec<String> {
    let mut rng = rng_for(&format!("shapes in {}-bit code", mode_name(mode)));
    let operands = operands(mode);
    let forms: Vec<(&str, usize)> = (forms().iter())
        .filter(|form| !form.compiler_only())
        .filter(|form| match form.mnemonic() {
            Mnemonic::J(cc) | Mnemonic::Set(cc) | Mnemonic::Cmov(cc) => cc == Cond::E,
            _ => true,
        })
        .map(|form| (form.mnemonic().name(), form.kinds().len()))
        .collect();
    let mut all = Vec::new();
    for name in forms.iter().map(|form| form.0).collect::<BTreeSet<_>>() {
        all.push(name.to_owned());
        all.extend(operands.iter().map(|op| format!("{name} {op}")));
    }
    let longer: Vec<_> = forms.iter().filter(|form| form.1 > 1).collect();
    for _ in 0..scaled(8_000) {
        let mut pick = |from: usize| rng.below(from as u64) as usize;
        let (name, count) = longer[pick(longer.len())];
        let ops: Vec<&str> = (0..*count)
            .map(|_| &*operands[pick(operands.len())])
            .collect();
        all.push(format!("{name} {}", ops.join(", ")));
    }
    all
}

/// What `as` sees differently, to no effect.
fn is_known(line: &str) -> bool {
    // It does not see that a 16-bit `movzx` can only read a byte.
    let from_bare_memory = line.contains(", [");
    (line.starts_with("movzx") || line.starts_with("movsx")) && from_bare_memory
        // It writes a `66` for the size of an address that is not read.
        || line.starts_with("invlpg fword")
}

fn check(mode: Mode) -> Result<(), String> {
    let mut wrong = BTreeSet::new();
    let mut taken = 0;
    let lines = lines(mode);
    let texts: Vec<String> = lines.iter().map(|line| with_percent(line)).collect();
    let wide = mode == Mode::M64;
    let run = gas::assemble(wide, None, &gas::strict_directives(mode), &texts, None);
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
    for (line, theirs) in lines.iter().zip(&run.outcomes) {
        let Ok(read) = parse_inline(line, &InlineOptions::new(mode, EVERYTHING)) else {
            continue;
        };
        taken += 1;
        let mut code = Assembler::new(mode, EVERYTHING);
        code.inline(&read);
        let ours = code.finish().bytes;
        if theirs.as_ref() != Ok(&ours) && !is_known(line) {
            wrong.insert(format!("{line}: {ours:02X?}, and `as` has {theirs:02X?}"));
        }
    }
    assert!(taken > 500, "only {taken} lines were instructions");
    let count = wrong.len();
    let wrong: Vec<String> = wrong.into_iter().take(12).collect();
    if count == 0 {
        Ok(())
    } else {
        Err(format!("{count} differ:\n{}", wrong.join("\n")))
    }
}

pub fn register(h: &mut Harness) {
    if tool("as").is_none() {
        skip_oracle("as", MODES.len(), "not found");
        return;
    }
    for mode in MODES {
        h.case(format!("shapes/{}", mode_name(mode)), move || check(mode));
    }
}
