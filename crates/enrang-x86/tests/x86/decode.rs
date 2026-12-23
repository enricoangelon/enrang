//! A second reading of our bytes (TESTING 15.1). The decoder of `enrang-testkit`, which has
//! tables of its own, says which instruction they are and which features it needs, and
//! `objdump` says the first for 16-bit code.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;

use enrang_target::Feature;

use enrang_testkit::audit::disassembly;
use enrang_testkit::decode::{Inst, Mem as TheirMem, Operand as Theirs, decode};
use enrang_testkit::{Harness, TempDir, skip_oracle, tool};
use enrang_x86::{
    Assembler, Form, InlineOptions, Mem, MemSize, Mnemonic, Mode, Operand, forms, parse_inline,
    select,
};

use crate::bytes::{EVERYTHING, ours};
use crate::instances::{MODES, mode_name, of_form};
use crate::refuse::needs;
use crate::relax::their_mode;
use crate::text::{self, Instance};

/// Every instruction that has bytes in `mode`, and those.
fn written(mode: Mode) -> Vec<(Instance, Vec<u8>)> {
    (forms().iter().filter(|form| form.valid_in(mode)))
        .flat_map(|form| of_form(form, mode))
        .filter_map(|instance| {
            let bytes = ours(&instance, mode, EVERYTHING).ok()?;
            Some((instance, bytes))
        })
        .collect()
}

fn size_bits(size: MemSize) -> u16 {
    match size {
        MemSize::Byte => 8,
        MemSize::Word => 16,
        MemSize::Dword => 32,
        MemSize::Fword => 48,
        MemSize::Qword => 64,
        MemSize::Tbyte => 80,
        MemSize::Oword => 128,
    }
}

fn same_memory(ours: &Mem, theirs: &TheirMem, inst: &Inst, mode: Mode) -> bool {
    // How many times each register is in the address, since a base and an index that is not
    // scaled can trade places.
    let mut registers: BTreeMap<String, i32> = BTreeMap::new();
    let mut count = |name: String, times: i32| *registers.entry(name).or_default() += times;
    for (reg, scale) in ours.base.map(|reg| (reg, 1)).into_iter().chain(ours.index) {
        count(text::register(reg.number(), ours.addr), scale.into());
    }
    for (reg, scale) in theirs
        .base
        .map(|reg| (reg, 1))
        .into_iter()
        .chain(theirs.index)
    {
        count(reg.to_string(), -i32::from(scale));
    }
    let address_bits = ours.addr.bits();
    let unused = 64 - address_bits;
    // A segment that the address has anyway is not written. 64-bit code has no use for any
    // but `fs` and `gs`, and the decoder leaves the others out.
    let on_the_stack = theirs
        .base
        .is_some_and(|reg| reg.to_string().ends_with('p'));
    let default = if on_the_stack { "ss" } else { "ds" };
    let segment = (ours.seg.map(|seg| seg.name())).filter(|&seg| {
        if mode == Mode::M64 {
            seg > "es" && seg != "ss"
        } else {
            seg != default
        }
    });
    registers.values().all(|&times| times == 0)
        && (i64::from(ours.disp) ^ theirs.disp) << unused == 0
        && segment.map(str::to_owned) == theirs.segment.map(|seg| seg.to_string())
        && u32::from(inst.address_bits) == address_bits
        && ours
            .size
            .is_none_or(|size| theirs.bits == 0 || theirs.bits == size_bits(size))
}

fn same_operand(ours: &Operand, theirs: &Theirs, inst: &Inst, mode: Mode) -> bool {
    match (ours, theirs) {
        (Operand::Mem(ours), Theirs::Mem(theirs)) => same_memory(ours, theirs, inst, mode),
        (Operand::Imm(ours), Theirs::Imm { value, bits }) => (ours ^ value) << (64 - bits) == 0,
        (
            Operand::Far(selector, offset),
            Theirs::Far {
                selector: s,
                offset: o,
            },
        ) => (selector, offset) == (s, o),
        (ours, Theirs::Reg(reg)) => text::operand(ours, mode) == reg.to_string(),
        _ => false,
    }
}

/// Whether `long` is `short` with a letter for `bits` at its end.
fn is_sized(long: &str, short: &str, bits: u16) -> bool {
    let letter = match bits {
        8 => "b",
        16 => "w",
        32 => "d",
        _ => "q",
    };
    long.strip_suffix(letter) == Some(short) || bits == 64 && long.strip_suffix("64") == Some(short)
}

/// Instructions that have two names, ours first. A bare `iret` is the 32-bit one even in
/// 64-bit code, to `as` too.
const TWO_NAMES: [(&str, &str); 7] = [
    ("iret", "iretd"),
    ("xchg ax, ax", "nop"),
    ("xchg eax, eax", "nop"),
    ("xchg rax, rax", "nop"),
    ("int 0x3", "int3"),
    ("aam", "aam 0xa"),
    ("aad", "aad 0xa"),
];

/// Whether what the decoder reads is what we meant to write.
fn same(instance: &Instance, inst: &Inst, mode: Mode) -> bool {
    let (name, theirs) = (instance.m.name(), &inst.operands);
    if TWO_NAMES.contains(&(&instance.text(mode), &inst.text())) {
        return true;
    }
    // The decoder has the size of `movsb` and `lgdtd` apart from the name, and gives
    // `pushf` the name with its size. The size is that of the memory or of the operation.
    let memory = theirs.iter().find_map(|op| match op {
        Theirs::Mem(mem) if !matches!(mem.bits, 0 | 48 | 80..) => Some(mem.bits),
        _ => None,
    });
    let bits = memory.unwrap_or(inst.operand_bits.into());
    let ours_is_longer = is_sized(name, inst.mnemonic, bits);
    let named = name == inst.mnemonic
        || ours_is_longer
        || is_sized(inst.mnemonic, name, their_mode(mode).bits().into())
        || (name, inst.mnemonic) == ("movabs", "mov");
    if !named {
        return false;
    }
    let mut ours = instance.ops.clone();
    match instance.m {
        // The registers that string instructions use.
        _ if ours.is_empty() && (ours_is_longer || instance.m == Mnemonic::Xlat) => return true,
        Mnemonic::Imul if ours.len() == 2 && theirs.len() == 3 => ours.insert(0, ours[0]),
        // Without operands these work on `st(1)`, and some on `st` too.
        _ if instance.m.name().starts_with('f') && ours.is_empty() => {
            let implied = [Operand::St(1), Operand::St(0)];
            ours.extend(&implied[..theirs.len()]);
        }
        _ => {}
    }
    // The other half of a register is cleared, whether or not that is asked for.
    let cleared = matches!(
        instance.m,
        Mnemonic::Sldt | Mnemonic::Str | Mnemonic::Lar | Mnemonic::Lsl
    ) || ours.iter().any(|op| matches!(op, Operand::Seg(_)));
    let agree = |(ours, theirs): (&Operand, &Theirs)| {
        same_operand(ours, theirs, inst, mode)
            || match (ours, theirs) {
                (Operand::Reg(reg, _), Theirs::Reg(narrow)) => {
                    cleared && reg.number() == narrow.index
                }
                _ => false,
            }
    };
    ours.len() == theirs.len()
        && (ours.iter().zip(theirs).all(agree)
            || matches!(instance.m, Mnemonic::Xchg | Mnemonic::Test)
                && ours.iter().zip(theirs.iter().rev()).all(agree))
}

fn check(mode: Mode) -> Result<(), String> {
    let mut wrong = Vec::new();
    for (instance, bytes) in written(mode) {
        let read = decode(&bytes, 0, their_mode(mode));
        let good = read
            .as_ref()
            .is_ok_and(|inst| inst.len == bytes.len() && same(&instance, inst, mode));
        if !good {
            let theirs = read.map_or_else(|e| e.to_string(), |inst| inst.text());
            wrong.push(format!(
                "{}: {bytes:02X?} is `{theirs}`",
                instance.text(mode)
            ));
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

/// Tags that stand for something our features have no name for, with the decoder's name.
const STAND_INS: [(&str, &[&str], &[&str]); 6] = [
    ("clflush", &["sse2"], &["clflush"]),
    ("cmpxchg16b", &["ssse3"], &["cmpxchg8b", "cx16"]),
    ("lahf", &["ssse3"], &["lahf_lm"]),
    ("sahf", &["ssse3"], &["lahf_lm"]),
    ("sysenter", &["fxsave"], &["sep"]),
    ("sysexit", &["fxsave"], &["sep"]),
];

/// The features of each instruction, against the decoder's own table. What the mode and the
/// operands need, `ia32` and `lm`, it does not see in the same way.
fn check_features(mode: Mode) -> Result<(), String> {
    let apart = |set: &mut BTreeSet<&str>| set.retain(|name| !matches!(*name, "ia32" | "lm"));
    let mut wrong = BTreeSet::new();
    for (instance, bytes) in written(mode) {
        let inst = decode(&bytes, 0, their_mode(mode)).map_err(|e| e.to_string())?;
        let mut ours: BTreeSet<&str> = needs(&instance, mode).iter().map(Feature::name).collect();
        let mut theirs: BTreeSet<&str> = inst.needs.names().collect();
        apart(&mut ours);
        apart(&mut theirs);
        let name = instance.m.name();
        let same = match STAND_INS.iter().find(|(m, ..)| *m == name) {
            // They need nothing in the modes where every chip has them.
            Some((_, a, b)) if !ours.is_empty() || !theirs.is_empty() => {
                ours.iter().eq(*a) && theirs.iter().eq(*b)
            }
            _ => ours == theirs,
        };
        if !same {
            wrong.insert(format!(
                "{name}: we say {ours:?}, and the decoder {theirs:?}"
            ));
        }
    }
    let wrong: Vec<String> = wrong.into_iter().collect();
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("\n"))
    }
}

/// The text of `objdump` as our parser takes it.
fn from_objdump(text: &str, bytes: &[u8]) -> String {
    let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
    // Which is what `ds` means to newer chips.
    let text = match text.strip_prefix("notrack ") {
        Some(text) => text.replace('[', "ds:["),
        None => text,
    };
    let (name, operands) = text.split_once(' ').unwrap_or((&text, ""));
    match name {
        // It shows the operands these have by nature, and we the size of them.
        "movs" | "cmps" | "scas" | "lods" | "stos" | "ins" | "outs" => {
            let size = operands.find(" PTR").map_or("", |end| &operands[..end]);
            let size = size.rsplit([' ', ',']).next().unwrap_or(size);
            format!("{name}{}", size[..1].to_ascii_lowercase())
        }
        "xlat" => name.to_owned(),
        "lgdtw" | "lidtw" | "sgdtw" | "sidtw" => format!("{} {operands}", &name[..4]),
        // It leaves out that the offset has 32 bits.
        "jmp" | "call" if operands.starts_with("0x") && bytes[0] == 0x66 => {
            format!("{name}d {operands}")
        }
        _ => text,
    }
}

fn check_objdump() -> Result<(), String> {
    let mode = Mode::M16;
    let mut all = written(mode);
    // `objdump` has a prefix for the first that inline assembly does not read, as it does
    // not read x87 arithmetic. And it makes one instruction of `fwait` and what comes next.
    all.retain(|(instance, _)| {
        !instance.address_size_is_unwritten(mode)
            && !select(instance.m, &instance.ops, mode).is_some_and(Form::compiler_only)
            && instance.m != Mnemonic::Fwait
    });
    let dir = TempDir::new("decode");
    let file = dir.join("code");
    let code: Vec<u8> = all.iter().flat_map(|(_, bytes)| bytes).copied().collect();
    fs::write(&file, code).expect("cannot write the code");
    let ran = (tool("objdump").expect("`objdump` was there").command())
        .args([
            "-D", "-w", "-z", "-b", "binary", "-m", "i8086", "-M", "intel",
        ])
        .arg(&file)
        .output()
        .expect("cannot run `objdump`");
    let listing = String::from_utf8_lossy(&ran.stdout).into_owned();
    let mut lines = disassembly(&listing);
    let mut at = 0;
    let mut wrong = Vec::new();
    for (instance, bytes) in &all {
        let line = lines.next().ok_or("`objdump` stopped early")?;
        let ours = instance.text(mode);
        if (line.address, line.len) != (at, bytes.len()) {
            return Err(format!("{ours}: {bytes:02X?} is `{}`", line.text));
        }
        at += bytes.len() as u64;
        let theirs = from_objdump(line.text, bytes);
        let plain = |text: &str| text.to_ascii_lowercase().replace(", ", ",");
        let read = parse_inline(&theirs, &InlineOptions::new(mode, EVERYTHING)).map(|read| {
            let mut code = Assembler::new(mode, EVERYTHING);
            code.inline(&read);
            code.finish().bytes
        });
        if plain(&ours) != plain(&theirs) && read.as_ref() != Ok(bytes) {
            wrong.push(format!("{ours}: {bytes:02X?} is `{theirs}`"));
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

pub fn register(h: &mut Harness) {
    for mode in MODES {
        h.case(
            format!("decode/{}/instructions", mode_name(mode)),
            move || check(mode),
        );
        h.case(format!("decode/{}/features", mode_name(mode)), move || {
            check_features(mode)
        });
    }
    match tool("objdump") {
        Some(_) => h.case("decode/16/objdump", check_objdump),
        None => skip_oracle("objdump", 1, "not found"),
    }
}
