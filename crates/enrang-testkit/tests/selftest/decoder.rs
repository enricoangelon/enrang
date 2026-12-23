//! The decoder against `objdump`, which shares no code with it: on instructions
//! generated from every opcode, on random bytes, on bytes the decoder refuses, and on
//! real programs. `assembler.rs` has the other direction, with `as`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs;
use std::path::Path;

use enrang_testkit::audit::{DisasmLine, disassembly};
use enrang_testkit::decode::{
    DecodeError, Fault, Inst, Mem, Mode, Operand, Reg, RegClass, decode, decode_all, mnemonics,
    table_conflicts,
};
use enrang_testkit::elf::Elf;
use enrang_testkit::{Harness, Rng, TempDir, Xoshiro256, rng_for, scaled, skip_oracle, tool};

/// The bytes that select each opcode map.
pub const MAPS: [&[u8]; 5] = [&[], &[0x0F], &[0x0F, 0x38], &[0x0F, 0x3A], &[0x0F, 0x0F]];
const MAP_3DNOW: usize = 4;

/// The fewest instructions each map gives, so that a corpus cannot shrink unseen.
/// Together they are over 250,000 per mode.
const MAP_FLOORS: [usize; 5] = [100_000, 100_000, 14_000, 5_000, 2_300];
const RANDOM_COUNT: usize = 30_000;

/// The prefixes that take part in the opcode, and those that do not.
const MANDATORY: [&[u8]; 4] = [&[], &[0x66], &[0xF3], &[0xF2]];
const OTHER_PREFIXES: [&[u8]; 10] = [
    &[],
    &[],
    &[],
    &[],
    &[],
    &[0x67],
    &[0x67],
    &[0xF0],
    &[0x64],
    &[0x2E],
];
const REX: [u8; 8] = [0x40, 0x41, 0x42, 0x44, 0x48, 0x48, 0x4C, 0x4F];

/// At least 16 bytes that start with this opcode, whether or not it is assigned,
/// with random other prefixes and edge values for all that follows.
fn candidate(
    rng: &mut Xoshiro256,
    mode: Mode,
    map: usize,
    mandatory: &[u8],
    opcode: u8,
    modrm: u8,
) -> Vec<u8> {
    let other = OTHER_PREFIXES[rng.below(OTHER_PREFIXES.len() as u64) as usize];
    let mut bytes = [other, mandatory].concat();
    if mode == Mode::Bits64 && rng.below(2) == 0 {
        bytes.push(REX[rng.below(REX.len() as u64) as usize]);
    }
    bytes.extend(MAPS[map]);
    if map != MAP_3DNOW {
        bytes.push(opcode);
    }
    bytes.push(modrm);
    let after = bytes.len();
    for _ in 0..2 {
        bytes.extend(rng.edge_u64().to_le_bytes());
    }
    if map == MAP_3DNOW {
        // The opcode follows the operands, so it goes where they may end.
        let displacement = [0, 1, 4][rng.below(3) as usize];
        bytes[after + displacement] = opcode;
    }
    bytes
}

/// Instructions laid end to end, so that `objdump` has one line for each.
pub struct Corpus {
    mode: Mode,
    code: Vec<u8>,
    pub insts: Vec<Inst>,
}

impl Corpus {
    fn new(mode: Mode) -> Corpus {
        Corpus {
            mode,
            code: Vec::new(),
            insts: Vec::new(),
        }
    }

    /// Adds the instruction at the start of `bytes`, if there is one.
    fn push(&mut self, bytes: &[u8]) {
        let address = self.code.len() as u64;
        let Ok(inst) = decode(bytes, address, self.mode) else {
            return;
        };
        // `objdump` takes 9B for a prefix: it prints the prefixes before it on a line
        // of their own, and joins it to an x87 instruction after it.
        let wait = inst.mnemonic == "fwait";
        if wait && inst.len > 1 {
            return;
        }
        self.code.extend(&bytes[..inst.len]);
        self.insts.push(inst);
        if wait {
            self.push(&[0x90]);
        }
    }

    /// Every opcode of a map, under each prefix that can select a form, with every
    /// ModRM byte.
    pub fn structured(mode: Mode, map: usize) -> Corpus {
        let mut rng = rng_for(&format!("decoder/structured/{mode:?}/{map}"));
        let mut corpus = Corpus::new(mode);
        for _ in 0..scaled(1) {
            for opcode in 0..=255 {
                for mandatory in MANDATORY {
                    for modrm in 0..=255 {
                        let bytes = candidate(&mut rng, mode, map, mandatory, opcode, modrm);
                        corpus.push(&bytes);
                        // Where ModRM is part of the opcode one try is all there is,
                        // and another prefix may have spoilt it.
                        let x87 = map == 0 && matches!(opcode, 0xD8..=0xDF);
                        if modrm >= 0xC0 && (map == 1 || x87) {
                            let after = [opcode, modrm, 0, 0, 0, 0, 0, 0];
                            corpus.push(&[mandatory, MAPS[map], &after].concat());
                        }
                    }
                }
            }
        }
        corpus
    }

    fn random(mode: Mode) -> Corpus {
        let mut rng = rng_for(&format!("decoder/random/{mode:?}"));
        let mut corpus = Corpus::new(mode);
        while corpus.insts.len() < scaled(RANDOM_COUNT) {
            let bytes = [rng.next_u64().to_le_bytes(), rng.next_u64().to_le_bytes()];
            corpus.push(&bytes.concat());
        }
        corpus
    }

    /// Fails with every instruction whose length or text `objdump` gives otherwise.
    fn compare(&self) -> Result<(), String> {
        let listing = objdump(&self.code, self.mode);
        let mut lines = disassembly(&listing).peekable();
        let mut report = Report::default();
        for inst in &self.insts {
            while lines.next_if(|line| line.address < inst.address).is_some() {}
            let theirs = lines.next_if(|line| line.address == inst.address);
            let bytes = &self.code[inst.address as usize..][..inst.len];
            report.compare(inst, bytes, theirs);
        }
        report.finish()
    }
}

/// Differences by mnemonic, so that one mistake reads as one.
#[derive(Default)]
struct Report {
    compared: usize,
    differences: BTreeMap<&'static str, Vec<String>>,
}

impl Report {
    fn compare(&mut self, inst: &Inst, bytes: &[u8], theirs: Option<DisasmLine>) {
        self.compared += 1;
        if theirs.is_some_and(|line| line.len == inst.len && same_text(inst, line.text)) {
            return;
        }
        let theirs = theirs.map_or("nothing there".to_owned(), |line| {
            format!("{} bytes, `{}`", line.len, line.text)
        });
        self.differences
            .entry(inst.mnemonic)
            .or_default()
            .push(format!(
                "{:#x}: {bytes:02x?}: decoder {} bytes, `{inst}`; objdump {theirs}",
                inst.address, inst.len
            ));
    }

    fn finish(self) -> Result<(), String> {
        if self.differences.is_empty() {
            return Ok(());
        }
        let total: usize = self.differences.values().map(Vec::len).sum();
        let mut text = format!("{total} of {} instructions differ\n", self.compared);
        for (name, examples) in &self.differences {
            let _ = writeln!(text, "{name}, {} times:", examples.len());
            for example in examples.iter().take(3) {
                let _ = writeln!(text, "    {example}");
            }
        }
        Err(text)
    }
}

/// The listing of raw code, whose first byte is at address 0.
fn objdump(code: &[u8], mode: Mode) -> String {
    let machine = match mode {
        Mode::Bits16 => "i8086",
        Mode::Bits32 => "i386",
        Mode::Bits64 => "i386:x86-64",
    };
    let dir = TempDir::new("decoder");
    let path = dir.join("code.bin");
    fs::write(&path, code).unwrap();
    let output = tool("objdump")
        .expect("registered only with objdump")
        .command()
        .args([
            "-D", "-z", "-w", "-b", "binary", "-M", "intel", "-m", machine,
        ])
        .arg(&path)
        .env("LC_ALL", "C")
        .output()
        .unwrap();
    assert!(output.status.success(), "objdump failed: {output:?}");
    String::from_utf8(output.stdout).unwrap()
}

/// Words `objdump` prints for a prefix that adds nothing to the text: a size prefix
/// whose effect is in the operands, a segment that is not used, a hint on a branch.
const IDLE_WORDS: [&str; 12] = [
    "data16", "data32", "addr16", "addr32", "cs", "ds", "es", "ss", "fs", "gs", "bnd", "notrack",
];

/// Comparison predicates 0 to 7, which `objdump` puts in the name: `cmpltps`.
const PREDICATES: [&str; 8] = ["eq", "lt", "le", "unord", "neq", "nlt", "nle", "ord"];

/// Whether `objdump`'s text is this instruction, after undoing where it spells the
/// same thing in another way:
///
/// | `objdump` | here | |
/// |---|---|---|
/// | `popa`, `iret`, `pushf` | `popad`, `iretd`, `pushfq` | Intel names the size |
/// | `callw 0x5` | `data16 call 0x5` | a prefix |
/// | `jne,pn` | `jne` | the hint has no effect |
/// | `repz ret` | `ret` | the prefix has no effect |
/// | `movabs` | `mov` | one Intel mnemonic |
/// | `rex.W fldenvw` | `fldenv` | REX.W wins over `66` |
/// | `cmpltps a,b` | `cmpps a,b,0x1` | the predicate as an operand |
/// | `lldt eax`, `mov ds,eax` | `lldt ax`, `mov ds,ax` | only 16 bits are read |
/// | `shl eax,1` | `shl eax,0x1` | |
/// | `st(0)` | `st` | |
/// | `OWORD PTR` | `XMMWORD PTR` | |
/// | `mov al,ds:0x5`, `lddqu xmm0,[eax]` | with the size | |
/// | `jmp DWORD PTR [eax]` | `ljmpw [eax]` | `as` would read a near jump |
/// | `notrack jmp [eax]` | `jmp ds:[eax]` | the same byte |
/// | `[rax+riz*2+0x0]` | `[rax]` | a SIB with no index, a zero displacement |
/// | `[eiz*1+0x10]` | `ds:0x10` | the same with no base |
/// | `[rip+0xfffffffffffffff0]` | `[rip-0x10]` | |
/// | `jecxz 0x12` | `jecxz .+2` | `as` takes only the second |
fn same_text(inst: &Inst, theirs: &str) -> bool {
    let theirs = theirs.split(" #").next().unwrap_or("");
    let (their_prefix, their_name, their_operands) = split_text(theirs);
    let mut ours = inst.text();
    if let (Some(Operand::Mem(target)), "call" | "jmp") = (inst.operands.first(), inst.mnemonic) {
        ours = format!("{} {target}", inst.mnemonic);
        if theirs.contains("notrack ") {
            ours = ours.replace("ds:", "");
        }
    }
    let (our_prefix, our_name, our_operands) = split_text(&ours);

    let ignored = inst.mnemonic == "ret" && their_prefix == Some("repz");
    if their_prefix != our_prefix && !ignored {
        return false;
    }
    let mut operands = canonical_operands(their_operands);
    let mut name = their_name.split(',').next().unwrap_or("").to_owned();
    match (name.as_str(), inst.mode) {
        ("movabs", _) => name = "mov".to_owned(),
        ("fldenvw" | "fnstenvw" | "frstorw" | "fnsavew", _) if inst.operand_bits == 64 => {
            name.pop();
        }
        ("pusha" | "popa" | "pushf" | "popf" | "iret", Mode::Bits32) | ("iret", Mode::Bits64) => {
            name.push('d');
        }
        ("pushf" | "popf", Mode::Bits64) => name.push('q'),
        ("callw" | "jmpw" | "calld" | "jmpd", _) if inst.target().is_some() => {
            name.pop();
        }
        _ => {}
    }
    if let ("cmpps" | "cmppd" | "cmpss" | "cmpsd", Some(Operand::Imm { value, .. })) =
        (inst.mnemonic, inst.operands.get(2))
        && let Some(predicate) = PREDICATES.get(*value as usize)
        && name == format!("cmp{predicate}{}", &inst.mnemonic[3..])
    {
        name = inst.mnemonic.to_owned();
        let _ = write!(operands, ",{value:#x}");
    }
    if name != our_name {
        return false;
    }
    if let Some(target) = inst.target() {
        // With a 16-bit operand size a branch keeps 16 bits of its target, which
        // `objdump` shows for some branches and not for others.
        let mask = if inst.operand_bits == 16 {
            0xFFFF
        } else {
            u64::MAX
        };
        let theirs = u64::from_str_radix(operands.trim_start_matches("0x"), 16);
        return theirs.is_ok_and(|to| to & mask == target & mask);
    }
    if canonical_operands(our_operands) == operands {
        return true;
    }
    match inst.mnemonic {
        "mov" | "lddqu" if !operands.contains(" PTR ") => {
            without_sizes(inst) == operands || with_wide_registers(inst) == operands
        }
        "mov" | "arpl" | "lar" | "lsl" | "lldt" | "ltr" | "verr" | "verw" => {
            with_wide_registers(inst) == operands
        }
        _ => false,
    }
}

/// The operands, each changed in some way.
fn respelled(inst: &Inst, change: impl Fn(Operand) -> Operand) -> String {
    let operands = inst
        .operands
        .iter()
        .map(|&operand| change(operand).to_string());
    canonical_operands(&operands.collect::<Vec<_>>().join(","))
}

fn without_sizes(inst: &Inst) -> String {
    respelled(inst, |operand| match operand {
        Operand::Mem(mem) => Operand::Mem(Mem { bits: 0, ..mem }),
        other => other,
    })
}

/// The operands with every 16-bit register at the operand size.
fn with_wide_registers(inst: &Inst) -> String {
    let class = match inst.operand_bits {
        16 => RegClass::Gpr16,
        32 => RegClass::Gpr32,
        _ => RegClass::Gpr64,
    };
    respelled(inst, |operand| match operand {
        Operand::Reg(reg) if reg.class == RegClass::Gpr16 => Operand::Reg(Reg { class, ..reg }),
        other => other,
    })
}

/// The prefix that has a meaning, the name and the operands of a printed instruction.
fn split_text(text: &str) -> (Option<&str>, &str, &str) {
    let mut prefix = None;
    let mut rest = text.trim();
    loop {
        let (word, after) = rest.split_once(' ').unwrap_or((rest, ""));
        if matches!(word, "lock" | "rep" | "repz" | "repnz") {
            prefix = Some(word);
        } else if !IDLE_WORDS.contains(&word) && !word.starts_with("rex") {
            return (prefix, word, after.trim());
        }
        rest = after.trim_start();
    }
}

/// Operands with the differences of [`same_text`] that show in them taken out.
fn canonical_operands(text: &str) -> String {
    let mut text = text
        .replace(" OWORD", " XMMWORD")
        .replace(",OWORD", ",XMMWORD")
        .replace("st(0)", "st");
    if text.starts_with("OWORD") {
        text.replace_range(..5, "XMMWORD");
    }
    if let Some(shifted) = text.strip_suffix(",1") {
        text = format!("{shifted},0x1");
    }
    let Some((before, rest)) = text.split_once('[') else {
        return text;
    };
    let (inside, after) = rest.split_once(']').unwrap_or((rest, ""));
    let (registers, displacement) = match inside.rfind(['+', '-']) {
        Some(at) if inside[at + 1..].starts_with("0x") => {
            let value = u64::from_str_radix(&inside[at + 3..], 16).unwrap_or(0) as i64;
            let sign = if inside.as_bytes()[at] == b'-' { -1 } else { 1 };
            (&inside[..at], value.wrapping_mul(sign))
        }
        _ => (inside, 0),
    };
    let real = |part: &&str| !part.starts_with("eiz") && !part.starts_with("riz");
    let address: Vec<&str> = registers.split('+').filter(real).collect();
    if address.is_empty() {
        let bits = if registers.contains("eiz") { 32 } else { 64 };
        let whole = displacement as u64 & (u64::MAX >> (64 - bits));
        let segment = if before.ends_with(':') { "" } else { "ds:" };
        return format!("{before}{segment}{whole:#x}{after}");
    }
    let address = address.join("+");
    let size = displacement.unsigned_abs();
    match displacement {
        0 => format!("{before}[{address}]{after}"),
        1.. => format!("{before}[{address}+{size:#x}]{after}"),
        _ => format!("{before}[{address}-{size:#x}]{after}"),
    }
}

/// Instructions `objdump` knows and the table leaves out, by name, or by the start and
/// the end of the name with `*` between.
const NOT_COVERED: [(&str, &str); 5] = [
    (
        "v* {evex} k* andn bextr bls* bzhi mulx pdep pext rorx sarx shlx shrx adcx adox tzcnt \
         lzcnt",
        "AVX, AVX-512 and the BMI, ADX and LZCNT groups came after SSE4.2",
    ),
    (
        "aes* pclmul* sha1* sha256* gf2p8* encodekey* loadiwkey movbe rdrand rdseed rdpid xsave* \
         xrstor* xgetbv xsetbv clflushopt clwb cldemote clac clui clzero stac stui testui \
         rd*sbase wr*sbase invpcid tpause umonitor umwait ptwrite movdir* enqcmd* serialize hreset \
         wbnoinvd prefetchwt1 prefetchi* prefetchrst2 uwrmsr urdmsr rdmsrlist wrmsrlist \
         wrmsrns rdpkru wrpkru tlbsync invlpgb tdcall xabort xbegin* xend xtest xsusldtrk \
         xresldtrk aadd aand aor axor cmp*xadd {rex2 jmpabs senduipi uiret pbndkb \
         pconfig monitorx mwaitx rdpru mcommit lkgs eretu erets tile* tdp* tcmm*",
        "other instructions that came after SSE4.2",
    ),
    (
        "bnd* incssp* rdssp* saveprevssp rstorssp setssbsy clrssbsy wrss* wruss*",
        "MPX and the shadow stack of CET",
    ),
    (
        "vm* inve* invvpid invlpga* getsec skinit stgi clgi enc* psmash pvalidate rmp* seam* smap*",
        "virtual machines and enclaves",
    ),
    (
        "extrq insertq movntsd movntss montmul xsha* xstore* xcrypt* ccs*",
        "SSE4a, which only AMD had, and the ones only VIA had",
    ),
];

/// Encodings the manuals reserve, or that did something only on an 8087, for which
/// `objdump` prints the name of the instruction beside them.
const RESERVED: &str = "nop prefetch bswap lfence ffreep fneni(8087 fndisi(8087 fnsetpm(287 \
                        frstpm(287";

fn is_left_out(name: &str) -> bool {
    RESERVED.split_whitespace().any(|known| name == known)
        || !mnemonics().contains(name)
            && NOT_COVERED.iter().any(|(names, _)| {
                names
                    .split_whitespace()
                    .any(|known| match known.split_once('*') {
                        Some((start, end)) => name.starts_with(start) && name.ends_with(end),
                        None => name == known,
                    })
            })
}

/// Whether the decoder is right to refuse `bytes`, which `objdump` prints as `text`.
fn rightly_refused(mode: Mode, fault: Fault, bytes: &[u8], text: &str) -> bool {
    let (_, name, operands) = split_text(text);
    // `(bad)` in place of an operand, `?` for a register that does not exist, `.byte`
    // at the end of the bytes, or prefixes alone.
    if text.contains("(bad)") || text.contains('?') || name.is_empty() || name == ".byte" {
        return true;
    }
    let words: BTreeSet<&str> = text.split_whitespace().collect();
    let has = |names: &str| names.split(' ').any(|name| words.contains(name));
    // REP is for the string instructions, the other two for those that compare, and no
    // two of them go together.
    let alone = has("rep") && ["movs", "stos", "lods", "ins", "outs"].contains(&name)
        || has("repz repnz") && ["cmps", "scas"].contains(&name);
    let is_repeat = |word: &&str| ["rep", "repz", "repnz", "xacquire", "xrelease"].contains(word);
    let repeats = text.split_whitespace().filter(is_repeat).count();
    let repeated = repeats > 1 || repeats == 1 && !alone;
    let mut registers = operands.split(',');
    match fault {
        Fault::Truncated | Fault::TooLong => false,
        _ if repeated || is_left_out(name) => true,
        Fault::Undefined => {
            let to_cs = operands.starts_with("cs,");
            // Control, debug and test registers no processor has.
            let system = registers.any(|name| match name.split_at_checked(2) {
                Some(("cr", number)) => !["0", "2", "3", "4", "8"].contains(&number),
                Some(("db" | "dr", number)) => number.len() > 1 || number == "8" || number == "9",
                Some(("tr", number)) => ["0", "1", "2"].contains(&number),
                _ => false,
            });
            // The manuals give 3DNow! and the 0F AE group without 66 only.
            let sized = [[0x0F, 0x0F], [0x0F, 0xAE]].iter().any(|opcode| {
                let at = bytes.windows(2).position(|pair| pair == opcode);
                at.is_some_and(|at| bytes[..at].contains(&0x66))
            });
            // The REX2 of APX, which gives old instructions the registers from 16 up.
            let rex2 = mode == Mode::Bits64 && bytes.contains(&0xD5);
            let wrong_mode = name == "swapgs" && mode != Mode::Bits64;
            name == "mov" && (to_cs || system) || sized || rex2 || wrong_mode
        }
        Fault::Prefix => {
            let lockable = "adc add and btc btr bts cmpxchg cmpxchg8b cmpxchg16b dec inc neg not \
                            or sbb sub xadd xchg xor";
            // AMD's way to CR8 outside 64-bit mode, where no other processor has one.
            let amd = mode != Mode::Bits64 && name == "mov" && operands.contains("cr");
            let changes_memory = registers.next().unwrap_or("").contains("PTR")
                && lockable.split_whitespace().any(|known| name == known);
            let segment = has("cs ds es ss fs gs");
            has("lock") && !changes_memory
                || bytes.contains(&0xF0) && amd
                // With REX.B this is XCHG with r8, or not, and REP is reserved there.
                || name == "pause"
                || segment && text.contains(':')
                || text.split_whitespace().filter(|word| SEGMENTS.contains(word)).count() > 1
        }
        Fault::VendorDependent => {
            let far = "lcall ljmp lss lfs lgs";
            let near = name.starts_with('j') || name.starts_with("loop");
            near || format!("call callw retw movsxd {far}")
                .split(' ')
                .any(|n| n == name)
        }
    }
}

const SEGMENTS: [&str; 6] = ["cs", "ds", "es", "ss", "fs", "gs"];

/// Bytes the decoder refuses, each in a place of its own: `objdump` must refuse them
/// too, or print something the decoder is right to leave out.
fn compare_refused(mode: Mode) -> Result<(), String> {
    let mut rng = rng_for(&format!("decoder/refused/{mode:?}"));
    let (mut code, mut refusals) = (Vec::new(), Vec::new());
    for map in 0..MAPS.len() {
        for opcode in 0..=255 {
            for mandatory in MANDATORY {
                for _ in 0..scaled(2) {
                    let modrm = rng.next_u64() as u8;
                    let bytes = candidate(&mut rng, mode, map, mandatory, opcode, modrm);
                    if let Err(error) = decode(&bytes, 0, mode) {
                        refusals.push((code.len() as u64, error.fault));
                        code.extend(&bytes[..16]);
                        // Enough to bring `objdump` back in step.
                        code.extend([0x90; 16]);
                    }
                }
            }
        }
    }
    assert!(refusals.len() > 4_000, "only {} refusals", refusals.len());
    let listing = objdump(&code, mode);
    let lines: BTreeMap<u64, DisasmLine> = disassembly(&listing)
        .map(|line| (line.address, line))
        .collect();
    let mut wrong = String::new();
    for (address, fault) in refusals {
        let line = lines[&address];
        let bytes = &code[address as usize..][..line.len];
        if !rightly_refused(mode, fault, bytes, line.text) {
            let _ = writeln!(wrong, "{bytes:02x?}: {fault:?}, but objdump: {}", line.text);
        }
    }
    if wrong.is_empty() { Ok(()) } else { Err(wrong) }
}

/// The start of every code section of a program that is on the machine.
fn compare_program(path: &str) -> Result<(), String> {
    let file = fs::read(path).map_err(|error| error.to_string())?;
    let elf = Elf::parse(&file)?;
    let mut report = Report::default();
    for section in elf.code() {
        let range = section.file();
        let code = &file[range.start as usize..range.end as usize];
        let code = &code[..code.len().min(scaled(150_000))];
        let listing = objdump(code, elf.mode());
        for line in disassembly(&listing) {
            let bytes = &code[line.address as usize..];
            let mut line = line;
            let mut text = line.text.to_owned();
            let mut bytes = bytes;
            // `objdump` joins FWAIT to the x87 instruction after it, and drops the N
            // of its name: 9B D9 /7 is `fstcw`.
            if bytes[0] == 0x9B && line.len > 1 {
                (line.address, line.len) = (line.address + 1, line.len - 1);
                bytes = &bytes[1..];
                text.insert(1, 'n');
            }
            match decode(bytes, line.address, elf.mode()) {
                Ok(inst) => {
                    let line = DisasmLine {
                        text: &text,
                        ..line
                    };
                    report.compare(&inst, &bytes[..inst.len], Some(line));
                }
                // The cut leaves half an instruction, which `objdump` makes the best of.
                Err(error) if error.fault == Fault::Truncated => {}
                Err(error) => {
                    if !rightly_refused(elf.mode(), error.fault, &bytes[..line.len], &text) {
                        return Err(format!("{:#x}: `{text}`: {error}", line.address));
                    }
                }
            }
        }
    }
    assert!(
        report.compared > 20_000,
        "only {} instructions",
        report.compared
    );
    report.finish()
}

/// Programs that are likely to be there, two of them 32-bit.
pub const PROGRAMS: [&str; 7] = [
    "/usr/bin/as",
    "/usr/bin/objdump",
    "/usr/bin/readelf",
    "/usr/bin/bash",
    "/usr/lib/x86_64-linux-gnu/libm.so.6",
    "/lib/ld-linux.so.2",
    "/lib/i386-linux-gnu/libc.so.6",
];

/// Bytes, a mode and the text, for what no comparison with a tool states: where the
/// decoder and `objdump` are spelled apart, and the features.
fn reads_known_instructions() {
    use Mode::{Bits16, Bits32, Bits64};
    let cases: [(Mode, &[u8], &str, &str); 30] = [
        (Bits16, &[0x89, 0xC3], "mov bx,ax", ""),
        (Bits16, &[0xC1, 0xE0, 4], "shl ax,0x4", "ia32"),
        (Bits16, &[0x66, 0x89, 0xC3], "mov ebx,eax", "ia32"),
        (Bits16, &[0x8E, 0xE0], "mov fs,ax", "ia32"),
        (Bits16, &[0x64, 0x8B, 7], "mov ax,WORD PTR fs:[bx]", "ia32"),
        (
            Bits16,
            &[0x66, 0xEA, 0, 0x10, 0, 0, 8, 0],
            "data32 jmp 0x8:0x1000",
            "ia32",
        ),
        (Bits16, &[0x66, 0x61], "popad", "ia32"),
        (
            Bits16,
            &[0x67, 0x66, 0xF3, 0xA5],
            "rep movs DWORD PTR es:[edi],DWORD PTR ds:[esi]",
            "ia32",
        ),
        (Bits32, &[0x61], "popad", "ia32"),
        (Bits32, &[0x66, 0x61], "popaw", "ia32"),
        (Bits32, &[0x0F, 0xC8], "bswap eax", "bswap ia32"),
        (Bits32, &[0xF3, 0x90], "pause", "ia32"),
        (Bits32, &[0x0F, 0x22, 0xE0], "mov cr4,eax", "cr4 ia32"),
        (Bits32, &[0xDB, 0xE3], "fninit", "fpu ia32"),
        (Bits32, &[0xDA, 0xC1], "fcmovb st,st(1)", "fpu cmov ia32"),
        (
            Bits32,
            &[0x64, 0xF0, 0x83, 0, 1],
            "lock add DWORD PTR fs:[eax],0x1",
            "ia32",
        ),
        (Bits32, &[0xE3, 0xFE], "jecxz .+0", "ia32"),
        (
            Bits32,
            &[0xF2, 0x0F, 0x58, 0xC1],
            "addsd xmm0,xmm1",
            "sse2 ia32",
        ),
        (Bits32, &[0x0F, 0xFC, 0xC1], "paddb mm0,mm1", "mmx ia32"),
        (Bits32, &[0x0F, 0xE0, 0xC1], "pavgb mm0,mm1", "mmx sse ia32"),
        (
            Bits64,
            &[0x83, 5, 0x20, 0, 0, 0, 5],
            "add DWORD PTR [rip+0x20],0x5",
            "lm ia32",
        ),
        (Bits64, &[0x40, 0x88, 0xF0], "mov al,sil", "lm ia32"),
        (Bits64, &[0x88, 0xF0], "mov al,dh", "lm ia32"),
        (Bits64, &[0x0F, 5], "syscall", "lm ia32"),
        (Bits64, &[0x44, 0x0F, 0x20, 0xC0], "mov rax,cr8", "lm ia32"),
        (Bits64, &[0x9F], "lahf", "lm ia32 lahf_lm"),
        (
            Bits64,
            &[0x48, 0x0F, 0xC7, 8],
            "cmpxchg16b XMMWORD PTR [rax]",
            "cmpxchg8b lm ia32 cx16",
        ),
        (
            Bits64,
            &[0x0F, 0x1F, 0x44, 0, 0],
            "nop DWORD PTR [rax+rax*1]",
            "nopl lm ia32",
        ),
        (
            Bits64,
            &[0x48, 0xB8, 1, 0, 0, 0, 0, 0, 0, 0x80],
            "mov rax,0x8000000000000001",
            "lm ia32",
        ),
        (Bits64, &[0x6A, 0xFF], "push 0xffffffffffffffff", "lm ia32"),
    ];
    for (mode, bytes, text, needs) in cases {
        let inst = decode(bytes, 0x40, mode).unwrap();
        assert_eq!(inst.len, bytes.len(), "{text}");
        assert_eq!(
            (inst.text().as_str(), inst.needs.to_string().as_str()),
            (text, needs)
        );
    }
    let jump = decode(&[0xEB, 0xFE], 0x40_1000, Bits64).unwrap();
    assert_eq!((jump.target(), jump.end()), (Some(0x40_1000), 0x40_1002));
    // A 16-bit IP wraps inside the segment that real-mode code is in, and elsewhere is
    // all that is left of the address.
    let wraps = |bytes: &[u8], address, mode| decode(bytes, address, mode).unwrap().target();
    assert_eq!(wraps(&[0xE9, 0xFD, 0xFF], 0x7C00, Bits16), Some(0x7C00));
    assert_eq!(wraps(&[0xEB, 0xEE], 0x1_0000, Bits16), Some(0x1_FFF0));
    assert_eq!(wraps(&[0x66, 0xEB, 0xFD], 0x40_1000, Bits32), Some(0x1000));
    assert_eq!(wraps(&[0xEB, 0xFE], 0xFFFF_FFFE, Bits32), Some(0xFFFF_FFFE));
}

/// Each way of not being an instruction.
fn refuses_what_is_none() {
    use Mode::{Bits32, Bits64};
    let cases: [(Mode, &[u8], Fault); 23] = [
        (Bits32, &[], Fault::Truncated),
        (Bits32, &[0x66], Fault::Truncated),
        (Bits32, &[0xB8, 1, 2, 3], Fault::Truncated),
        (Bits32, &[0x8B, 0x84, 0x24, 0], Fault::Truncated),
        (Bits32, &[0x66; 16], Fault::TooLong),
        (Bits32, &[0x0F, 0xA6, 0xC0], Fault::Undefined), // XBTS of the first 386s
        (Bits32, &[0xD6], Fault::Undefined),
        (Bits32, &[0x8E, 0xC8], Fault::Undefined), // to CS
        (Bits32, &[0x0F, 0x20, 0xC8], Fault::Undefined), // CR1
        (Bits32, &[0x66, 0x0F, 0xC8], Fault::Undefined),
        (Bits32, &[0xC5, 0xF8, 0x77], Fault::Undefined), // VZEROUPPER
        (Bits32, &[0xF0, 0x0F, 0xC7, 0xC8], Fault::Undefined), // F00F
        (Bits32, &[0xF0, 0x01, 0xC0], Fault::Prefix),
        (Bits32, &[0xF0, 0x8B, 0], Fault::Prefix),
        (Bits32, &[0xF3, 0x01, 0xC0], Fault::Prefix),
        (Bits32, &[0xF2, 0xF3, 0xA4], Fault::Prefix),
        (Bits64, &[0x64, 0x65, 0x8B, 0], Fault::Prefix),
        (Bits64, &[0x48, 0x66, 0x89, 0xC3], Fault::Prefix), // a voided REX
        (Bits64, &[0x60], Fault::Undefined),
        (Bits64, &[0x44, 0x0F, 0x21, 0xC0], Fault::Undefined), // DR8
        (Bits64, &[0x06], Fault::Undefined),
        (Bits64, &[0x66, 0xE8, 0, 0, 0, 0], Fault::VendorDependent),
        (Bits64, &[0x48, 0xFF, 0x28], Fault::VendorDependent),
    ];
    let long = [&[0x66; 14][..], &[0x40, 0x40]].concat();
    assert_eq!(decode(&long, 0, Bits32).unwrap().len, 15);
    let longer = [&[0x66][..], &long].concat();
    assert_eq!(
        decode(&longer, 0, Bits32).unwrap_err().fault,
        Fault::TooLong
    );

    for (mode, bytes, fault) in cases {
        let error = decode(bytes, 0, mode).unwrap_err();
        assert_eq!(error, DecodeError { offset: 0, fault }, "{bytes:02x?}");
    }
    let (insts, error) = decode_all(&[0x90, 0xC3, 0x0F, 0x04, 0x90], 0, Bits32);
    assert_eq!(insts.len(), 2);
    let error = error.unwrap();
    assert_eq!((error.offset, error.fault), (2, Fault::Undefined));
    assert_eq!(
        error.to_string(),
        "offset 0x2: no instruction of the 80386 through SSE4.2"
    );
}

/// LOCK goes with these on memory, and with nothing on registers.
fn locks_memory_only() {
    let opcodes: [(&str, &[u8], u8); 19] = [
        ("add", &[0x01], 0),
        ("or", &[0x09], 0),
        ("adc", &[0x11], 0),
        ("sbb", &[0x19], 0),
        ("and", &[0x21], 0),
        ("sub", &[0x29], 0),
        ("xor", &[0x31], 0),
        ("xchg", &[0x87], 0),
        ("not", &[0xF7], 2),
        ("neg", &[0xF7], 3),
        ("inc", &[0xFF], 0),
        ("dec", &[0xFF], 1),
        ("bts", &[0x0F, 0xAB], 0),
        ("btr", &[0x0F, 0xB3], 0),
        ("btc", &[0x0F, 0xBB], 0),
        ("cmpxchg", &[0x0F, 0xB1], 0),
        ("xadd", &[0x0F, 0xC1], 0),
        ("cmpxchg8b", &[0x0F, 0xC7], 1),
        ("cmpxchg16b", &[0x48, 0x0F, 0xC7], 1),
    ];
    for (name, opcode, extension) in opcodes {
        let on = |modrm: u8| {
            let bytes = [&[0xF0], opcode, &[modrm | extension << 3]].concat();
            decode(&bytes, 0, Mode::Bits64)
        };
        let inst = on(0).unwrap();
        assert_eq!((inst.prefix, inst.mnemonic), (Some("lock"), name));
        assert!(on(0xC0).is_err(), "{name}");
    }
    for other in [
        &[0x39, 0][..],
        &[0x03, 0],
        &[0x85, 0],
        &[0x0F, 0xA3, 0],
        &[0x90],
    ] {
        let bytes = [&[0xF0], other].concat();
        assert_eq!(
            decode(&bytes, 0, Mode::Bits32).unwrap_err().fault,
            Fault::Prefix
        );
    }
}

pub fn register(h: &mut Harness) {
    h.case("decoder/table_has_no_conflicts", || {
        assert_eq!(table_conflicts(), Vec::<String>::new());
    });
    h.case("decoder/known_instructions", reads_known_instructions);
    h.case("decoder/refusals", refuses_what_is_none);
    h.case("decoder/lock", locks_memory_only);
    if tool("objdump").is_none() {
        skip_oracle(
            "objdump",
            3 * (MAPS.len() + 2) + PROGRAMS.len(),
            "not found",
        );
        return;
    }
    for mode in Mode::ALL {
        for (map, floor) in MAP_FLOORS.into_iter().enumerate() {
            h.case(format!("decoder/objdump/{mode:?}/map_{map}"), move || {
                let corpus = Corpus::structured(mode, map);
                assert!(corpus.insts.len() >= floor, "only {}", corpus.insts.len());
                corpus.compare()
            });
        }
        h.case(format!("decoder/objdump/{mode:?}/random"), move || {
            Corpus::random(mode).compare()
        });
        h.case(format!("decoder/objdump/{mode:?}/refused"), move || {
            compare_refused(mode)
        });
    }
    for path in PROGRAMS {
        if Path::new(path).exists() {
            h.case(format!("decoder/objdump{path}"), move || {
                compare_program(path)
            });
        } else {
            skip_oracle(path, 1, "not found");
        }
    }
}
