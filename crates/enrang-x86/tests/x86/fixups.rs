//! What is left to the linker, against the relocations `as` writes for the same lines, as
//! `objdump -r` reads them.

use std::collections::BTreeMap;

use enrang_testkit::{Harness, TempDir, skip_oracle, tool};
use enrang_x86::{
    Assembler, CodeBlob, EmitError, Fixup, FixupKind, InlineOptions, Mem, Mode, Operand, SymbolRef,
    Width, forms, parse_inline,
};

use crate::bytes::EVERYTHING;
use crate::gas;
use crate::instances::{MODES, mode_name, of_form};
use crate::refuse::typical;
use crate::text::{Instance, symbol};

/// Every form with a symbol in each place that can have one, and one with a symbol in two.
fn instances(mode: Mode) -> Vec<Instance> {
    let mut all = Vec::new();
    for form in forms().iter().filter(|form| form.valid_in(mode)) {
        let tried = of_form(form, mode);
        if tried.is_empty() {
            all.extend(typical_branch(form, mode));
            continue;
        }
        let with = |i: usize, op: Operand, from: &Instance| {
            let mut instance = from.clone();
            instance.ops[i] = op;
            instance
        };
        for i in 0..form.kinds().len() {
            let memory = tried.iter().find(|t| matches!(t.ops[i], Operand::Mem(_)));
            if let Some(instance) = memory {
                let Operand::Mem(Mem { size, .. }) = instance.ops[i] else {
                    unreachable!("it was found as one");
                };
                for disp in [0, 4, -0x1234] {
                    let mem = Mem {
                        size,
                        ..Mem::sym(mode, SymbolRef(1), disp)
                    };
                    let instance = with(i, Operand::Mem(mem), instance);
                    // An immediate after the field moves the end of the instruction.
                    let last = instance.ops.len() - 1;
                    if last != i && matches!(instance.ops[last], Operand::Imm(_)) {
                        all.push(with(last, Operand::SymImm(SymbolRef(2), 8), &instance));
                        all.push(with(last, Operand::Imm(0x1234_5678), &instance));
                        all.push(with(last, Operand::Imm(0x1234), &instance));
                        all.push(with(last, Operand::Imm(1), &instance));
                    }
                    all.push(instance);
                    if mode != Mode::M64 {
                        let (base, index) = match mode {
                            Mode::M16 => (enrang_target::Reg::Bx, enrang_target::Reg::Si),
                            _ => (enrang_target::Reg::Bp, enrang_target::Reg::Cx),
                        };
                        let mem = Mem {
                            base: Some(base),
                            index: Some((index, 1)),
                            ..mem
                        };
                        all.push(with(i, Operand::Mem(mem), all.last().expect("just pushed")));
                    }
                }
            }
            let immediate = tried.iter().find(|t| matches!(t.ops[i], Operand::Imm(_)));
            if let Some(instance) = immediate {
                for addend in [0, 4, -1] {
                    all.push(with(i, Operand::SymImm(SymbolRef(0), addend), instance));
                }
            }
            if matches!(tried[0].ops[i], Operand::Far(..)) {
                all.push(with(i, Operand::FarSym(0x18, SymbolRef(3), 2), &tried[0]));
            }
        }
    }
    all
}

/// A branch to a symbol, if the form has a field for one.
fn typical_branch(form: &enrang_x86::Form, mode: Mode) -> Option<Instance> {
    typical(form, mode).filter(|instance| matches!(instance.ops[..], [Operand::Sym(_)]))
}

fn emit(instance: &Instance, mode: Mode) -> Result<CodeBlob, EmitError> {
    let mut code = Assembler::new(mode, EVERYTHING);
    code.emit(instance.m, &instance.ops)?;
    Ok(code.finish())
}

/// A relocation: its type, its symbol, and what is added to the symbol.
type Relocation = (String, String, i64);

/// The relocations of `.text` by offset, as `objdump -r` prints them.
fn relocations(object: &std::path::Path) -> BTreeMap<u32, Relocation> {
    let ran = (tool("objdump").expect("`objdump` was there").command())
        .args(["-r", "-j", ".text"])
        .arg(object)
        .output()
        .expect("cannot run `objdump`");
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    let mut all = BTreeMap::new();
    for line in String::from_utf8_lossy(&ran.stdout).lines() {
        let words: Vec<&str> = line.split_whitespace().collect();
        let [offset, kind, value] = words[..] else {
            continue;
        };
        if !kind.starts_with("R_") {
            continue;
        }
        let offset = u32::from_str_radix(offset, 16).expect("an offset");
        // `sym1`, `sym1+0x4` or `sym1-0x4`.
        let (name, addend) = match value.find(['+', '-']) {
            Some(at) => {
                let digits = value[at + 1..].trim_start_matches("0x");
                let addend = u64::from_str_radix(digits, 16).expect("an addend") as i64;
                (
                    &value[..at],
                    if value[at..].starts_with('-') {
                        -addend
                    } else {
                        addend
                    },
                )
            }
            None => (value, 0),
        };
        all.insert(offset, (kind.to_owned(), name.to_owned(), addend));
    }
    all
}

/// The relocation types a fixup can stand for, how wide its field is, and what the addend of
/// ELF, which counts from the start of the field, has besides ours.
fn as_elf(kind: FixupKind, mode: Mode) -> (&'static [&'static str], usize, i64) {
    match (kind, mode) {
        (FixupKind::Abs16, Mode::M64) => (&["R_X86_64_16"], 2, 0),
        (FixupKind::Abs32, Mode::M64) => (&["R_X86_64_32", "R_X86_64_32S"], 4, 0),
        (FixupKind::Abs64, Mode::M64) => (&["R_X86_64_64"], 8, 0),
        (FixupKind::Rel32, Mode::M64) => (&["R_X86_64_PLT32", "R_X86_64_PC32"], 4, -4),
        (FixupKind::RipRel32 { trailing }, Mode::M64) => {
            (&["R_X86_64_PC32"], 4, -4 - i64::from(trailing))
        }
        (FixupKind::Abs16, _) => (&["R_386_16"], 2, 0),
        (FixupKind::Rel16, _) => (&["R_386_PC16"], 2, -2),
        (FixupKind::Abs32, _) => (&["R_386_32"], 4, 0),
        (FixupKind::Rel32, _) => (&["R_386_PC32"], 4, -4),
        (FixupKind::Abs64 | FixupKind::RipRel32 { .. }, _) => (&[], 0, 0),
    }
}

/// Compares one instruction with the bytes of `as`, and with its relocations by their offset
/// in the instruction.
fn compare(
    blob: &CodeBlob,
    theirs: &[u8],
    mut relocations: BTreeMap<u32, Relocation>,
    mode: Mode,
) -> Result<(), String> {
    let mut theirs = theirs.to_vec();
    for &Fixup {
        offset,
        kind,
        sym,
        addend,
    } in &blob.fixups
    {
        let (types, size, from_start) = as_elf(kind, mode);
        let Some((theirs_type, name, mut theirs_addend)) = relocations.remove(&offset) else {
            return Err(format!("`as` has no relocation at {offset}"));
        };
        let field = offset as usize..offset as usize + size;
        if mode != Mode::M64 {
            // These relocations have the addend in the field.
            let mut bytes = [0; 8];
            bytes[..size].copy_from_slice(&theirs[field.clone()]);
            let shift = 64 - 8 * size;
            theirs_addend += (i64::from_le_bytes(bytes) << shift) >> shift;
            theirs[field.clone()].fill(0);
        }
        if !types.contains(&&*theirs_type)
            || name != symbol(sym)
            || theirs_addend != addend + from_start
        {
            return Err(format!(
                "`as` has {theirs_type} {name} {theirs_addend:+} at {offset}"
            ));
        }
    }
    if !relocations.is_empty() {
        return Err(format!("`as` also has {relocations:?}"));
    }
    if blob.bytes != theirs {
        return Err(format!("`as` has {theirs:02X?}"));
    }
    Ok(())
}

fn check(mode: Mode) -> Result<(), String> {
    let all: Vec<(Instance, CodeBlob)> = (instances(mode).into_iter())
        .filter_map(|instance| {
            let blob = emit(&instance, mode).ok()?;
            Some((instance, blob))
        })
        .collect();
    let lines: Vec<String> = all
        .iter()
        .map(|(instance, _)| instance.text(mode))
        .collect();
    let dir = TempDir::new("fixups");
    let object = dir.join("out.o");
    let wide = mode == Mode::M64;
    let run = gas::assemble(wide, None, &gas::directives(mode), &lines, Some(&object));
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));

    let mut wrong = Vec::new();
    let refused = run
        .outcomes
        .iter()
        .zip(&lines)
        .filter_map(|(outcome, line)| {
            Some(format!("{line}: {}", outcome.as_ref().err()?.join("; ")))
        });
    wrong.extend(refused);
    if wrong.is_empty() {
        let relocations = relocations(&object);
        let mut start = 0;
        for (((_, blob), line), outcome) in all.iter().zip(&lines).zip(&run.outcomes) {
            let theirs = outcome.as_ref().expect("none was refused");
            let end = start + theirs.len() as u32;
            let within = (relocations.range(start..end))
                .map(|(offset, relocation)| (offset - start, relocation.clone()))
                .collect();
            if let Err(error) = compare(blob, theirs, within, mode) {
                wrong.push(format!(
                    "{line}: {:02X?} {:?}\n    {error}",
                    blob.bytes, blob.fixups
                ));
            }
            start = end;
        }
    }
    let count = wrong.len();
    wrong.truncate(12);
    if count == 0 {
        Ok(())
    } else {
        Err(format!("{count} differ:\n{}", wrong.join("\n")))
    }
}

/// The same text, read as inline assembly, leaves the same to the linker.
fn check_inline(mode: Mode) {
    let symbols = |name: &str| (0..4).map(SymbolRef).find(|&sym| symbol(sym) == name);
    let options = InlineOptions {
        symbols: Some(&symbols),
        ..InlineOptions::new(mode, EVERYTHING)
    };
    let mut instances = instances(mode);
    instances.retain(|instance| !instance.address_size_is_unwritten(mode));
    for instance in instances {
        let form = enrang_x86::select(instance.m, &instance.ops, mode);
        if form.is_none_or(|form| form.compiler_only()) {
            continue;
        }
        let text = instance.text(mode);
        let read = parse_inline(&text, &options).unwrap_or_else(|e| panic!("{text}: {e:?}"));
        let mut code = Assembler::new(mode, EVERYTHING);
        code.inline(&read);
        let (inline, direct) = (code.finish(), emit(&instance, mode).unwrap());
        assert_eq!(inline.bytes, direct.bytes, "{text}");
        assert_eq!(inline.fixups, direct.fixups, "{text}");
        assert_eq!(inline.records, direct.records, "{text}");
    }
}

/// Which kind an address gets as an immediate of each width.
fn widths() {
    use enrang_target::Reg;
    use enrang_x86::Mnemonic::Mov;
    let kind = |mode, width| {
        let ops = [
            Operand::Reg(Reg::Cx, width),
            Operand::SymImm(SymbolRef(0), 0),
        ];
        emit(&Instance::new(Mov, &ops), mode).map(|blob| blob.fixups[0].kind)
    };
    let table = [
        (Mode::M16, Width::W, Ok(FixupKind::Abs16)),
        (Mode::M16, Width::D, Ok(FixupKind::Abs32)),
        (Mode::M32, Width::D, Ok(FixupKind::Abs32)),
        (Mode::M64, Width::D, Ok(FixupKind::Abs32)),
        (Mode::M64, Width::Q, Ok(FixupKind::Abs32)),
        (Mode::M32, Width::B, Err(EmitError::NoForm)),
        (Mode::M32, Width::W, Ok(FixupKind::Abs16)),
    ];
    for (mode, width, expected) in table {
        assert_eq!(kind(mode, width), expected, "{mode:?} {width:?}");
    }
}

pub fn register(h: &mut Harness) {
    h.case("fixups/widths", widths);
    for mode in MODES {
        h.case(format!("fixups/{}/inline", mode_name(mode)), move || {
            check_inline(mode)
        });
    }
    for name in ["as", "objdump"] {
        if tool(name).is_none() {
            skip_oracle(name, MODES.len(), "not found");
            return;
        }
    }
    for mode in MODES {
        h.case(format!("fixups/{}", mode_name(mode)), move || check(mode));
    }
}
