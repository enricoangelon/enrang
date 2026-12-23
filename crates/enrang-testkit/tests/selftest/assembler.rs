//! The decoder's text and feature table against `as`: what the decoder prints must
//! assemble to the same instruction, and `-march` must refuse what the table says a
//! processor lacks.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs;
use std::sync::OnceLock;

use enrang_testkit::audit::assembler_errors;
use enrang_testkit::decode::{
    Features, Inst, Mem, Mode, Operand, Reg, RegClass, decode, decode_all, mnemonics,
};
use enrang_testkit::elf::Elf;
use enrang_testkit::{Harness, TempDir, scaled, skip_oracle, tool};

use crate::decoder::{Corpus, MAPS};

/// What `as` made of some lines: the code, or the errors by line number from 0.
struct Assembled {
    code: Vec<u8>,
    errors: BTreeMap<usize, String>,
}

/// Where `ld` puts the code, far enough from 0 for branches to go backwards.
const LINKED_AT: u64 = 0x400;

/// Assembles one instruction per line, for a processor if one is named. `link` puts
/// the code at [`LINKED_AT`], which gives the branches their targets.
fn assemble(mode: Mode, march: Option<&str>, lines: &[String], link: bool) -> Assembled {
    let bits = mode.bits();
    let mut source = format!(".intel_syntax noprefix\n.code{bits}\n");
    // Without `.code16` first, `as` refuses this one: it starts in 32-bit code.
    let arch = march.map_or(String::new(), |march| {
        let (name, more) = march.split_once('+').unwrap_or((march, ""));
        let more = more.split('+').filter(|name| !name.is_empty());
        let more: String = more.map(|name| format!(".arch .{name}\n")).collect();
        format!(".arch {name}\n{more}")
    });
    source += &arch;
    let before = source.lines().count();
    for line in lines {
        source += line;
        source.push('\n');
    }
    let dir = TempDir::new("assembler");
    let (object, linked) = (dir.join("out.o"), dir.join("out.bin"));
    let (size, emulation) = match mode {
        Mode::Bits64 => ("--64", "elf_x86_64"),
        _ => ("--32", "elf_i386"),
    };
    let output = tool("as")
        .expect("registered only with as")
        .command()
        .arg(size)
        .arg("-o")
        .arg(&object)
        .arg(dir.write("in.s", &source))
        .env("LC_ALL", "C")
        .output()
        .unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    let errors: BTreeMap<usize, String> = assembler_errors(&stderr)
        .map(|(line, message)| {
            assert!(line > before, "as does not know {march:?}: {message}");
            (line - before - 1, message)
        })
        .collect();
    assert_eq!(output.status.success(), errors.is_empty(), "{stderr}");
    let mut code = Vec::new();
    if errors.is_empty() && link {
        let output = tool("ld")
            .expect("registered only with ld")
            .command()
            .args(["-m", emulation, "--oformat", "binary", "-e", "0"])
            .arg(format!("-Ttext={LINKED_AT:#x}"))
            .arg("-o")
            .arg(&linked)
            .arg(&object)
            .output()
            .unwrap();
        assert!(output.status.success(), "ld: {output:?}");
        code = fs::read(&linked).unwrap();
    } else if errors.is_empty() {
        let file = fs::read(&object).unwrap();
        let elf = Elf::parse(&file).unwrap();
        let range = elf.section(".text").unwrap().file();
        code = file[range.start as usize..range.end as usize].to_vec();
    }
    Assembled { code, errors }
}

/// The instructions of code that has one per line.
fn read_back(code: &[u8], mode: Mode, lines: &[String]) -> Vec<Inst> {
    let (insts, error) = decode_all(code, LINKED_AT, mode);
    assert_eq!(error, None);
    assert_eq!(insts.len(), lines.len(), "one instruction per line");
    insts
}

/// An instruction with the choices taken out that `as` makes in its own way, all of
/// them between encodings that do the same:
///
/// - a segment override that names the default segment is dropped;
/// - `int 0x3` has the encoding of its own that `int3` is;
/// - the operands of XCHG may be in either order, and of the accumulator with itself,
///   at the size of the mode, it is `nop`;
/// - a selector or a mask of signs goes to a 32-bit register instead of a 64-bit one,
///   because writing the lower half clears the upper.
///
/// The target of a branch is left out, because it depends on where the branch is.
fn canonical(inst: &Inst) -> (&'static str, Option<&'static str>, Vec<String>) {
    let mut name = inst.mnemonic;
    let mut operands = inst.operands.clone();
    let narrowed = matches!(
        name,
        "lar" | "lsl" | "mov" | "movmskps" | "movmskpd" | "pmovmskb" | "sldt" | "str"
    );
    let from_segment = |operand: Option<&Operand>| match operand {
        Some(Operand::Reg(reg)) => reg.class == RegClass::Seg,
        _ => false,
    };
    if narrowed && (name != "mov" || from_segment(operands.get(1))) {
        for operand in &mut operands {
            if let Operand::Reg(reg) = operand
                && reg.class == RegClass::Gpr64
            {
                reg.class = RegClass::Gpr32;
            }
        }
    }
    for operand in &mut operands {
        if let Operand::Mem(mem) = operand {
            mem.segment = mem
                .segment
                .filter(|&segment| segment != default_segment(mem));
        }
    }
    let mut operands: Vec<String> = operands
        .iter()
        .map(|operand| match operand {
            Operand::Target(_) => "target".to_owned(),
            other => other.to_string(),
        })
        .collect();
    let accumulator = match inst.mode {
        Mode::Bits16 => "ax",
        Mode::Bits32 => "eax",
        Mode::Bits64 => "rax",
    };
    match name {
        "xchg" if operands == [accumulator; 2] => (name, operands) = ("nop", Vec::new()),
        "xchg" => operands.sort(),
        "int" if operands == ["0x3"] => (name, operands) = ("int3", Vec::new()),
        _ => {}
    }
    (name, inst.prefix, operands)
}

fn default_segment(mem: &Mem) -> Reg {
    let stack = mem
        .base
        .is_some_and(|base| base.class != RegClass::Ip && (base.index == 4 || base.index == 5));
    Reg {
        class: RegClass::Seg,
        index: if stack { 2 } else { 3 },
    }
}

/// What makes two instructions worth assembling both: another name, other sizes,
/// other features, or other kinds of operands.
fn shape(inst: &Inst) -> String {
    let mut shape = format!("{:?} {}", inst.prefix, inst.mnemonic);
    let _ = write!(
        shape,
        " {} {} {}",
        inst.operand_bits, inst.address_bits, inst.needs
    );
    for operand in &inst.operands {
        let _ = match operand {
            Operand::Reg(reg) => write!(shape, " {:?}", reg.class),
            Operand::Mem(mem) => write!(shape, " mem{}", mem.bits),
            Operand::Imm { bits, .. } => write!(shape, " imm{bits}"),
            Operand::Target(_) => write!(shape, " target"),
            Operand::Far { .. } => write!(shape, " far"),
        };
    }
    shape
}

/// Ten instructions of each shape from the structured corpora of a mode, all with
/// different texts, made once for the cases that need them.
fn instances(mode: Mode) -> &'static [Inst] {
    static MADE: [OnceLock<Vec<Inst>>; 3] = [const { OnceLock::new() }; 3];
    MADE[mode as usize].get_or_init(|| {
        let mut texts = BTreeSet::new();
        let mut shapes: BTreeMap<String, usize> = BTreeMap::new();
        let mut insts = Vec::new();
        for map in 0..MAPS.len() {
            for inst in Corpus::structured(mode, map).insts {
                let seen = shapes.entry(shape(&inst)).or_default();
                if *seen < scaled(10) && texts.insert(inst.text()) {
                    *seen += 1;
                    insts.push(inst);
                }
            }
        }
        insts
    })
}

/// The corpora have every instruction of the table, or a comparison says nothing
/// about those they lack.
fn corpus_is_complete() {
    let insts = instances(Mode::Bits32)
        .iter()
        .chain(instances(Mode::Bits64));
    let seen: BTreeSet<&str> = insts.map(|inst| inst.mnemonic).collect();
    let missing: Vec<_> = mnemonics().difference(&seen).copied().collect();
    assert_eq!(missing, Vec::<&str>::new());
}

fn lines_of(insts: &[Inst]) -> Vec<String> {
    insts.iter().map(Inst::text).collect()
}

/// The text of every instruction assembles to the same instruction.
fn text_assembles(mode: Mode) -> Result<(), String> {
    let mut insts = instances(mode).to_vec();
    insts.retain(|inst| inst.target().is_none());
    assert!(insts.len() > 10_000, "only {}", insts.len());
    same_again(mode, &insts, false)
}

/// The same for relative branches, whose bytes depend on where they are.
fn branches_assemble(mode: Mode) -> Result<(), String> {
    let mut insts = Vec::new();
    let near = (0x80..=0x8F).map(|opcode| vec![0x0F, opcode]);
    let short = (0x70..=0x7F).chain(0xE0..=0xE3).chain([0xE8, 0xE9, 0xEB]);
    for opcode in short.map(|opcode| vec![opcode]).chain(near) {
        for prefix in [None, Some(0x66), Some(0x67)] {
            // `as` drops an operand size that LOOP and JCXZ do not show.
            if prefix == Some(0x66) && matches!(opcode[0], 0xE0..=0xE3) {
                continue;
            }
            for distance in [-0x40i8, -2, 0, 1, 0x7F] {
                let sign = if distance < 0 { 0xFF } else { 0 };
                let distance = [distance as u8, sign, sign, sign];
                let bytes = [prefix.as_slice(), &opcode, &distance].concat();
                // `66` is refused in 64-bit mode, where Intel and AMD read it apart.
                insts.extend(decode(&bytes, LINKED_AT, mode));
            }
        }
    }
    assert!(insts.len() >= 39 * 2 * 5, "only {}", insts.len());
    same_again(mode, &insts, true)
}

fn same_again(mode: Mode, insts: &[Inst], link: bool) -> Result<(), String> {
    let lines = lines_of(insts);
    let Assembled { code, errors } = assemble(mode, None, &lines, link);
    let mut wrong = String::new();
    for (line, message) in &errors {
        let _ = writeln!(wrong, "`{}`: {message}", lines[*line]);
    }
    if errors.is_empty() {
        for (inst, back) in insts.iter().zip(read_back(&code, mode, &lines)) {
            let same = match inst.target() {
                Some(_) => inst.text() == back.text(),
                None => canonical(inst) == canonical(&back),
            };
            if !same {
                let _ = writeln!(wrong, "`{inst}` assembles to `{back}`");
            }
        }
    }
    if wrong.is_empty() { Ok(()) } else { Err(wrong) }
}

const P5: &str = "ia32 fpu bswap cmpxchg xadd invlpg cpuid cmpxchg8b rdtsc msr cr4";
const P6: &str = "cmov fcomi ud2 rdpmc smm";
const X64: &str = "lm nopl clflush syscall mmx fxsave sse sse2";

/// Processors by their name in `as`, with the mode to try them in and the features
/// they have, as the manuals give them.
const LEVELS: [(&str, Mode, &[&str]); 12] = [
    ("i8086", Mode::Bits16, &[]),
    ("i386", Mode::Bits32, &["ia32 testregs"]),
    ("i386+387", Mode::Bits32, &["ia32 testregs fpu"]),
    // An i486SX, which has no x87.
    (
        "i486",
        Mode::Bits32,
        &["ia32 testregs bswap cmpxchg xadd invlpg"],
    ),
    ("i586", Mode::Bits32, &[P5, "smm"]),
    ("i686", Mode::Bits32, &[P5, P6]),
    (
        "pentiumiii",
        Mode::Bits32,
        &[P5, P6, "nopl sep mmx fxsave sse"],
    ),
    (
        "pentium4",
        Mode::Bits32,
        &[P5, P6, "nopl sep mmx fxsave sse sse2 clflush"],
    ),
    ("k6_2", Mode::Bits32, &[P5, "smm mmx 3dnow syscall"]),
    ("generic64", Mode::Bits64, &[P5, P6, X64]),
    (
        "core2",
        Mode::Bits64,
        &[P5, P6, X64, "sep sse3 ssse3 cx16 lahf_lm monitor"],
    ),
    (
        "corei7",
        Mode::Bits64,
        &[
            P5,
            P6,
            X64,
            "sep sse3 ssse3 cx16 lahf_lm monitor sse4.1 sse4.2 popcnt rdtscp",
        ],
    ),
];

/// Where `as` and the decoder's table disagree: the levels, the instructions, the
/// feature that they lack and `as` does not ask for, and why. With no feature it is
/// `as` that refuses them.
const DISAGREEMENTS: [(&str, &str, &str, &str); 11] = [
    (
        "i8086",
        "int1",
        "ia32",
        "F1 came with the 80386, and `as` files it with INT3",
    ),
    (
        "i8086",
        "pause",
        "",
        "F3 90 is a NOP before the Pentium 4, and `as` files it with the 80186",
    ),
    (
        "i8086",
        "call jmp",
        "ia32",
        "`as` does not check the size of a far pointer in memory, here 16:32",
    ),
    (
        "i386 i386+387 i486",
        "rsm",
        "smm",
        "`as` files it with the 80386, of which only the SL had it",
    ),
    (
        "i386 i386+387 i486",
        "mov",
        "cr4",
        "CR4 came with the Pentium, and `as` does not tell control registers apart",
    ),
    (
        "i386 i386+387 i486 i586 k6_2",
        "ud0 ud1 ud2",
        "ud2",
        "`as` files the undefined instructions with the first processor that faults on them",
    ),
    (
        "i486",
        "cpuid",
        "cpuid",
        "the last 80486 had it, so a program has to ask first",
    ),
    (
        "core2",
        "lahf sahf",
        "",
        "the first 64-bit processors lacked them there, and `as` gives them from the Core i7 on",
    ),
    (
        "i686",
        "fxsave fxrstor",
        "fxsave",
        "`as` gives all of the P6 what came with the Pentium II",
    ),
    (
        "i686 generic64",
        "sysenter sysexit",
        "sep",
        "the same, and AMD has neither in 64-bit mode",
    ),
    (
        "pentiumiii pentium4 generic64 core2 corei7",
        "endbr32 endbr64",
        "",
        "`as` asks for CET, and without it they are hint NOPs",
    ),
];

/// One instruction of every shape.
fn one_of_each(mode: Mode) -> impl Iterator<Item = &'static Inst> {
    let mut shapes = BTreeSet::new();
    instances(mode).iter().filter(move |inst| {
        // FS and GS came with the 80386, and would hide what the instruction needs.
        let text = inst.text();
        !text.contains("fs:") && !text.contains("gs:") && shapes.insert(shape(inst))
    })
}

/// A line for `as`. Branches go two bytes on, wherever they are.
fn free_line(inst: &Inst) -> String {
    match inst.target() {
        Some(_) => format!("{} .+2", inst.mnemonic),
        None => inst.text(),
    }
}

/// Code with one instruction of every shape, and how many there are. Those whose
/// AT&T form `as` does not take from `objdump` are left out: the test registers, which
/// no processor with MMX has, and MOVZX and MOVSX from 16 bits to 16, which do nothing
/// that MOV does not.
pub fn every_shape(mode: Mode) -> (Vec<u8>, usize) {
    let taken = one_of_each(mode).filter(|inst| {
        let from_word = match inst.operands.get(1) {
            Some(Operand::Reg(reg)) => reg.class == RegClass::Gpr16,
            Some(Operand::Mem(mem)) => mem.bits == 16,
            _ => false,
        };
        let idle = matches!(inst.mnemonic, "movzx" | "movsx") && inst.operand_bits == 16;
        !(idle && from_word) && !inst.needs.names().any(|name| name == "testregs")
    });
    let lines: Vec<String> = taken.map(free_line).collect();
    (assemble(mode, None, &lines, false).code, lines.len())
}

/// Every shape of instruction at one level: `as` takes it exactly when the level has
/// the features the decoder says it needs.
fn features_agree(march: &str, mode: Mode, provides: &[&str]) -> Result<(), String> {
    let mut lines: Vec<String> = one_of_each(mode).map(free_line).collect();
    // `as` may choose another encoding than the one a line was printed from, so what
    // is judged is what it makes of the line when it may use everything.
    let whole = assemble(mode, None, &lines, false);
    assert_eq!(whole.errors, BTreeMap::new());
    let insts = read_back(&whole.code, mode, &lines);
    let refused = assemble(mode, Some(march), &lines, false).errors;
    // A register that a level lacks is a symbol to `as`, so `movd ecx,mm0` is still a
    // line it takes, as another instruction.
    let mut index = 0..;
    lines.retain(|_| !refused.contains_key(&index.next().unwrap()));
    let taken = assemble(mode, Some(march), &lines, false);
    assert_eq!(taken.errors, BTreeMap::new());
    let mut taken = read_back(&taken.code, mode, &lines).into_iter();

    let provides = Features::of(&provides.join(" "));
    let mut found = BTreeSet::new();
    let mut lacking = 0;
    for (index, inst) in insts.iter().enumerate() {
        let taken = !refused.contains_key(&index)
            && taken
                .next()
                .is_some_and(|taken| canonical(&taken) == canonical(inst));
        let missing = provides.missing(inst.needs);
        lacking += usize::from(!missing.is_empty());
        if taken != missing.is_empty() {
            found.insert((inst.mnemonic, missing.to_string()));
        }
    }
    assert!(lacking > 20, "nearly every instruction is allowed");
    let known: BTreeSet<_> = DISAGREEMENTS
        .iter()
        .filter(|(levels, ..)| levels.split(' ').any(|level| level == march))
        .flat_map(|(_, names, missing, _)| names.split(' ').map(|name| (name, missing.to_string())))
        .collect();
    if found == known {
        return Ok(());
    }
    let new: Vec<_> = found.difference(&known).collect();
    let stale: Vec<_> = known.difference(&found).collect();
    Err(format!(
        "unknown disagreements: {new:?}\nknown ones that are gone: {stale:?}"
    ))
}

pub fn register(h: &mut Harness) {
    h.case("decoder/corpus_is_complete", corpus_is_complete);
    if tool("as").is_none() {
        skip_oracle("as", 6 + LEVELS.len(), "not found");
        return;
    }
    for mode in Mode::ALL {
        h.case(format!("decoder/as/{mode:?}/text"), move || {
            text_assembles(mode)
        });
        if tool("ld").is_none() {
            skip_oracle("ld", 1, "not found");
            continue;
        }
        h.case(format!("decoder/as/{mode:?}/branches"), move || {
            branches_assemble(mode)
        });
    }
    for (march, mode, provides) in LEVELS {
        h.case(format!("decoder/as/features/{march}"), move || {
            features_agree(march, mode, provides)
        });
    }
}
