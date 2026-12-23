//! Branches to labels: short where they reach and long where they do not, with everything
//! after them in the right place.

use std::fmt::Write;

use enrang_target::{Feature, FeatureSet};
use enrang_testkit::decode::{self, decode};
use enrang_testkit::{
    Harness, Rng, Xoshiro256, catch_panic, in_parallel, rng_for, scaled, skip_oracle, tool,
};
use enrang_x86::{
    Assembler, Cond, InlineOptions, Label, LayoutError, Mnemonic, Mode, Operand, parse_inline,
};

use crate::bytes::EVERYTHING;
use crate::gas;
use crate::instances::{MODES, mode_name};

#[derive(Copy, Clone, Debug)]
enum Step {
    Label(usize),
    Branch(Mnemonic, usize),
    /// So many `nop`s.
    Fill(usize),
    Align(u32),
}

type Program = Vec<Step>;

fn labels(program: &Program) -> usize {
    program
        .iter()
        .filter(|step| matches!(step, Step::Label(_)))
        .count()
}

/// The program as text, where the number `n` in each label tells programs apart.
fn text(program: &Program, n: usize, for_gas: bool) -> String {
    let mut out = String::new();
    for step in program {
        match step {
            Step::Label(l) => writeln!(out, "p{n}_{l}:"),
            Step::Branch(m, l) => writeln!(out, "{} p{n}_{l}", m.name()),
            Step::Fill(count) if for_gas => writeln!(out, ".skip {count}, 0x90"),
            Step::Fill(count) => writeln!(out, "times {count} db 0x90"),
            Step::Align(to) if for_gas => writeln!(out, ".balign {to}, 0x90"),
            Step::Align(to) => writeln!(out, "align {to}"),
        }
        .unwrap();
    }
    out
}

/// The bytes of a program without `align`, and the offset of each label.
fn direct(program: &Program, mode: Mode) -> (Vec<u8>, Vec<u32>) {
    let mut code = Assembler::new(mode, EVERYTHING);
    let labels: Vec<Label> = (0..labels(program)).map(|_| code.label()).collect();
    let mut branches = Vec::new();
    for step in program {
        match *step {
            Step::Label(l) => code.bind(labels[l]),
            Step::Branch(Mnemonic::Jmp, l) => code.jmp(labels[l]),
            Step::Branch(Mnemonic::J(cc), l) => code.jcc(cc, labels[l]),
            Step::Branch(m, l) => code.emit(m, &[Operand::Label(labels[l])]).unwrap(),
            Step::Fill(count) => code.bytes(&vec![0x90; count]),
            Step::Align(_) => unreachable!("only inline assembly aligns"),
        }
        if let Step::Branch(m, l) = *step {
            branches.push((m, l));
        }
    }
    let blob = code.finish();
    // Every record is at its branch, which goes to its label, says the other decoder.
    assert_eq!(blob.records.len(), branches.len());
    for (record, (m, l)) in blob.records.iter().zip(branches) {
        assert_eq!(record.mnemonic, m);
        let at = record.offset as usize;
        let inst = decode(&blob.bytes[at..], at as u64, their_mode(mode)).expect("a branch");
        assert_eq!(inst.target(), Some(blob.offset(labels[l]).into()), "{inst}");
        assert_eq!(
            record.features.contains(Feature::Ia32),
            matches!(m, Mnemonic::J(_)) && inst.len > 2,
            "{inst}"
        );
    }
    let offsets = labels.iter().map(|&l| blob.offset(l)).collect();
    (blob.bytes, offsets)
}

pub fn their_mode(mode: Mode) -> decode::Mode {
    match mode {
        Mode::M16 => decode::Mode::Bits16,
        Mode::M32 => decode::Mode::Bits32,
        Mode::M64 => decode::Mode::Bits64,
    }
}

fn inline(program: &Program, mode: Mode) -> Vec<u8> {
    let options = InlineOptions {
        naked: true,
        ..InlineOptions::new(mode, EVERYTHING)
    };
    let text = text(program, 0, false);
    let read = parse_inline(&text, &options).unwrap_or_else(|e| panic!("{text}\n{e:?}"));
    let mut code = Assembler::new(mode, EVERYTHING);
    code.inline(&read);
    code.finish().bytes
}

/// Every branch at each distance around the ends of its short form.
fn at_the_boundaries() -> Vec<Program> {
    let mut all = Vec::new();
    let branches = (Cond::ALL.into_iter().map(Mnemonic::J)).chain([Mnemonic::Jmp, Mnemonic::Call]);
    for m in branches {
        for fill in 125..=130 {
            all.push(vec![Step::Branch(m, 0), Step::Fill(fill), Step::Label(0)]);
            all.push(vec![Step::Label(0), Step::Fill(fill), Step::Branch(m, 0)]);
        }
    }
    // The last branch grows, and that makes the one before it grow, up to the first.
    let mut cascade = Vec::new();
    for l in 0..20 {
        cascade.extend([Step::Branch(Mnemonic::Jmp, l), Step::Fill(5)]);
    }
    for l in 0..20 {
        cascade.extend([Step::Label(l), Step::Fill(if l == 18 { 7 } else { 5 })]);
    }
    all.push(cascade);
    all
}

fn random(rng: &mut Xoshiro256, aligned: bool) -> Program {
    let labels = 1 + rng.below(6) as usize;
    let mut program = Vec::new();
    for _ in 0..5 + rng.below(40) {
        program.push(match rng.below(if aligned { 10 } else { 9 }) {
            0..5 => {
                let m = match rng.below(6) {
                    0 | 1 => Mnemonic::Jmp,
                    2 => Mnemonic::Call,
                    _ => Mnemonic::J(Cond::ALL[rng.below(16) as usize]),
                };
                Step::Branch(m, rng.below(labels as u64) as usize)
            }
            5 | 6 => Step::Fill(rng.below(12) as usize),
            7 => Step::Fill(20 + rng.below(40) as usize),
            8 => Step::Fill(118 + rng.below(12) as usize),
            _ => Step::Align(1 << rng.below(6)),
        });
    }
    for l in 0..labels {
        let at = rng.below(program.len() as u64 + 1) as usize;
        program.insert(at, Step::Label(l));
    }
    program
}

fn random_programs(mode: Mode, aligned: bool) -> Vec<Program> {
    let mut rng = rng_for(&format!(
        "branches in {}-bit code, {aligned}",
        mode_name(mode)
    ));
    (0..scaled(150))
        .map(|_| random(&mut rng, aligned))
        .collect()
}

/// Checks the layout of each program against `as`, which gets each in a section of its own.
fn compare(programs: &[Program], mode: Mode) -> Result<(), String> {
    let mut source = gas::directives(mode);
    for (n, program) in programs.iter().enumerate() {
        writeln!(source, ".section .p{n}, \"ax\"\n{}", text(program, n, true)).unwrap();
    }
    let (elf, object) = gas::object(mode == Mode::M64, &source);
    let numbered: Vec<(usize, &Program)> = programs.iter().enumerate().collect();
    let checked = in_parallel(&numbered, |&(n, program)| {
        let file = elf.section(&format!(".p{n}")).expect("a section").file();
        let theirs = &object[file.start as usize..file.end as usize];
        let what = |ours: &[u8]| {
            let text = text(program, n, true);
            format!("{text}{} bytes, and {} from `as`", ours.len(), theirs.len())
        };
        let inline = inline(program, mode);
        if inline != theirs {
            return Err(what(&inline));
        }
        if program.iter().any(|step| matches!(step, Step::Align(_))) {
            return Ok(());
        }
        let (ours, offsets) = direct(program, mode);
        if ours != theirs {
            return Err(what(&ours));
        }
        for (l, offset) in offsets.iter().enumerate() {
            let name = format!("p{n}_{l}");
            let symbol = elf
                .symbols
                .iter()
                .find(|s| s.name == name)
                .expect("a label");
            if symbol.value != u64::from(*offset) {
                return Err(format!("{}: {name} is at {offset}", what(&ours)));
            }
        }
        Ok(())
    });
    checked.into_iter().collect()
}

/// The lengths of a forward and of a backward branch over `fill` bytes.
fn lengths(m: Mnemonic, fill: usize, mode: Mode) -> [usize; 2] {
    let forward = vec![Step::Branch(m, 0), Step::Fill(fill), Step::Label(0)];
    let backward = vec![Step::Label(0), Step::Fill(fill), Step::Branch(m, 0)];
    [forward, backward].map(|program| direct(&program, mode).0.len() - fill)
}

fn reach(mode: Mode) {
    let long = if mode == Mode::M16 { 2 } else { 4 };
    for (m, opcode) in [(Mnemonic::Jmp, 1), (Mnemonic::J(Cond::E), 2)] {
        let long = opcode + long;
        // 126 bytes and the branch itself are the 128 that a short one goes back.
        assert_eq!(lengths(m, 126, mode), [2, 2]);
        assert_eq!(lengths(m, 127, mode), [2, long]);
        assert_eq!(lengths(m, 128, mode), [long, long]);
    }
}

/// An 8086 has no far `jcc`, and that is found out only when the code is laid out.
fn without_ia32() {
    let code = |fill: usize, jump: fn(&mut Assembler, Label)| {
        let mut code = Assembler::new(Mode::M16, FeatureSet::EMPTY);
        let far = code.label();
        jump(&mut code, far);
        code.bytes(&vec![0x90; fill]);
        code.bind(far);
        code
    };
    let jcc = |code: &mut Assembler, far| code.jcc(Cond::B, far);
    assert_eq!(code(127, jcc).finish().bytes[..2], [0x72, 0x7F]);
    let error = LayoutError::Level(FeatureSet::of(&[Feature::Ia32]));
    assert_eq!(code(128, jcc).try_finish(), Err(error));
    let panic = catch_panic(|| code(128, jcc).finish()).expect("a panic");
    assert!(panic.contains("Level"), "{panic}");
    assert_eq!(
        code(128, Assembler::jmp).finish().bytes[..3],
        [0xE9, 0x80, 0x00]
    );
}

/// The branches that have a short form only.
fn too_far(mode: Mode) {
    let counter = match mode {
        Mode::M16 => Mnemonic::Jcxz,
        Mode::M32 => Mnemonic::Jecxz,
        Mode::M64 => Mnemonic::Jrcxz,
    };
    for m in [Mnemonic::Loop, Mnemonic::Loope, Mnemonic::Loopne, counter] {
        let code = |fill: usize| {
            let mut code = Assembler::new(mode, EVERYTHING);
            let far = code.label();
            code.emit(m, &[Operand::Label(far)]).unwrap();
            code.bytes(&vec![0x90; fill]);
            code.bind(far);
            code.try_finish()
        };
        assert_eq!(code(127).expect("it reaches").bytes.len(), 129);
        assert_eq!(code(128), Err(LayoutError::TooFar), "{}", m.name());
    }
}

fn unbound() {
    let mut code = Assembler::new(Mode::M64, EVERYTHING);
    let label = code.label();
    // A label nothing goes to need not be bound.
    assert_eq!(code.finish().labels, [enrang_x86::UNBOUND]);

    let mut code = Assembler::new(Mode::M64, EVERYTHING);
    code.label();
    code.jmp(label);
    assert!(
        catch_panic(|| code.finish())
            .expect("a panic")
            .contains("never bound")
    );

    let mut code = Assembler::new(Mode::M64, EVERYTHING);
    code.label();
    code.bind(label);
    assert!(
        catch_panic(|| code.bind(label))
            .expect("a panic")
            .contains("bound twice")
    );
}

pub fn register(h: &mut Harness) {
    h.case("relax/16/a far jcc without ia32", without_ia32);
    h.case("relax/labels are bound once", unbound);
    for mode in MODES {
        let name = mode_name(mode);
        h.case(
            format!("relax/{name}/how far a short branch reaches"),
            move || reach(mode),
        );
        h.case(
            format!("relax/{name}/branches with no long form"),
            move || too_far(mode),
        );
    }
    if tool("as").is_none() {
        skip_oracle("as", 3 * MODES.len(), "not found");
        return;
    }
    for mode in MODES {
        let name = mode_name(mode);
        h.case(format!("relax/{name}/at the boundaries"), move || {
            compare(&at_the_boundaries(), mode)
        });
        h.case(format!("relax/{name}/random"), move || {
            compare(&random_programs(mode, false), mode)
        });
        h.case(format!("relax/{name}/random with align"), move || {
            compare(&random_programs(mode, true), mode)
        });
    }
}
