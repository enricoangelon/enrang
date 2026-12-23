//! The audits of emitted code: each kind of problem is found where it is, and the
//! round trip through `objdump` and `as` rejects what a level lacks and passes
//! nothing that it did not check.

use std::fs;

use enrang_testkit::audit::{
    DisasmLine, ERRATA, Finding, Problem, RoundTrip, Text, assembler_errors, audit_text,
    disassembly, is_level_rejection, round_trip,
};
use enrang_testkit::decode::{Fault, Features, Mode, mnemonics};
use enrang_testkit::elf::check_executable;
use enrang_testkit::{Harness, TempDir, skip_oracle, tool};

use crate::assembler::every_shape;
use crate::elf::Image;

fn audit(mode: Mode, allowed: &str, bytes: &[u8]) -> Result<usize, Vec<Finding>> {
    audit_text(&Text {
        bytes,
        address: 0x40_1000,
        mode,
        allowed: Features::of(allowed),
    })
}

/// The one problem of some code, as its offset, text and kind.
fn problem(mode: Mode, allowed: &str, bytes: &[u8]) -> (usize, String, Problem) {
    let mut findings = audit(mode, allowed, bytes).unwrap_err();
    assert_eq!(findings.len(), 1, "{findings:?}");
    let finding = findings.remove(0);
    assert_eq!(finding.address, 0x40_1000 + finding.offset as u64);
    (finding.offset, finding.text, finding.problem)
}

/// `xor eax,eax`, `inc eax`, `jne` to the first, `call` to the last, `ret`.
const GOOD: [u8; 11] = [0x31, 0xC0, 0x40, 0x75, 0xFB, 0xE8, 0, 0, 0, 0, 0xC3];

fn passes_good_code() {
    assert_eq!(audit(Mode::Bits32, "ia32", &GOOD), Ok(5));
    let long = [0x48, 0x31, 0xC0, 0x0F, 0x05, 0xC3];
    assert_eq!(audit(Mode::Bits64, "ia32 lm syscall", &long), Ok(3));
    let real = [0x31, 0xC0, 0xCD, 0x10, 0xEB, 0xFA];
    assert_eq!(audit(Mode::Bits16, "", &real), Ok(3));
}

fn finds_each_problem() {
    let ia32 = |bytes: &[u8]| problem(Mode::Bits32, "ia32", bytes);
    let none = (0, String::new(), Problem::Empty);
    assert_eq!(ia32(&[]), none);

    let undefined = Problem::Undecodable(Fault::Undefined);
    let first = ia32(&[0x90, 0x0F, 0x04, 0xC3]);
    assert_eq!(first, (1, "0f 04 c3".to_owned(), undefined));
    let cut = Problem::Undecodable(Fault::Truncated);
    assert_eq!(ia32(&[0x90, 0xB8, 1]), (1, "b8 01".to_owned(), cut));

    // Into the middle of an instruction, before the section, and just past its end.
    let into = ia32(&[0xEB, 1, 0xB0, 0x90]);
    assert_eq!(
        into,
        (0, "jmp 0x401003".to_owned(), Problem::Branch(0x40_1003))
    );
    let before = ia32(&[0x90, 0x74, 0xFC]);
    assert_eq!(
        before,
        (1, "je 0x400fff".to_owned(), Problem::Branch(0x40_0FFF))
    );
    let past = ia32(&[0x90, 0xE8, 0, 0, 0, 0]);
    assert_eq!(
        past,
        (1, "call 0x401006".to_owned(), Problem::Branch(0x40_1006))
    );

    let bswap = Problem::Features(Features::of("bswap"));
    assert_eq!(
        ia32(&[0x90, 0x0F, 0xC8]),
        (1, "bswap eax".to_owned(), bswap)
    );
    let both = Problem::Features(Features::of("fpu cmov"));
    assert_eq!(ia32(&[0xDA, 0xC1]), (0, "fcmovb st,st(1)".to_owned(), both));
    // TESTING 15.4 item 8: what the x86-64 baseline lacks.
    let baseline = "lm ia32 cmpxchg8b sse2";
    for (bytes, missing) in [
        (&[0x48, 0x0F, 0xC7, 0x0F][..], "cx16"),
        (&[0x9F], "lahf_lm"),
        (&[0x9E], "lahf_lm"),
        (&[0xF3, 0x0F, 0xB8, 0xC1], "popcnt"),
    ] {
        let (_, _, found) = problem(Mode::Bits64, baseline, bytes);
        assert_eq!(found, Problem::Features(Features::of(missing)));
    }

    for (bytes, name) in [
        (&[0x66, 0x61, 0x90][..], "popaw"),
        (&[0x61], "popad"),
        (&[0xC8, 8, 0, 0], "enter 0x8,0x0"),
        (&[0x0F, 0x0B], "ud2"),
        (&[0xE2, 0xFE], "loop .+0"),
    ] {
        let found = problem(Mode::Bits32, "ia32 ud2", bytes);
        assert_eq!(found, (0, name.to_owned(), Problem::Errata));
    }
    // A name the decoder never gives would make the rule pass without a check.
    for name in ERRATA {
        assert!(mnemonics().contains(name), "{name}");
    }
}

/// Every problem is reported, in the order of the bytes, and none is made up about
/// what follows bytes that do not decode.
fn finds_all_problems() {
    let code = [0x0F, 0xC8, 0xEB, 1, 0x61, 0x0F, 0x04, 0xEB, 0xF0];
    let findings = audit(Mode::Bits32, "ia32", &code).unwrap_err();
    let lines: Vec<String> = findings.iter().map(Finding::to_string).collect();
    assert_eq!(
        lines,
        [
            "offset 0x0, address 0x401000: `bswap eax` needs bswap",
            "offset 0x4, address 0x401004: `popad` is never emitted, because of processor errata",
            "offset 0x5, address 0x401005: `0f 04 eb f0` does not decode: Undefined",
        ]
    );
}

/// Every byte of good code changed in every way gives an answer, and a branch or an
/// opcode that breaks is seen.
fn survives_any_byte() {
    let mut refused = 0;
    for at in 0..GOOD.len() {
        for value in 0..=255 {
            let mut code = GOOD;
            code[at] = value;
            refused += usize::from(audit(Mode::Bits32, "ia32", &code).is_err());
        }
    }
    assert!(refused > 1_000, "only {refused}");
}

/// Builds an executable and sends it round. The answer is `None` with a tool missing.
fn send(is_64: bool, text: &[u8], march: &str) -> Result<Option<RoundTrip>, String> {
    let (has_data, symbols) = (true, true);
    let file = Image {
        is_64,
        text,
        has_data,
        symbols,
    };
    let bytes = file.build().bytes;
    check_executable(&bytes).map_err(|errors| errors.join("\n"))?;
    let dir = TempDir::new("audit");
    let path = dir.join("program");
    fs::write(&path, bytes).unwrap();
    round_trip(&path, march)
}

fn round_trip_accepts() -> Result<(), String> {
    let long: [u8; 24] = [
        0x48, 0x31, 0xC0, 0xFF, 0xC0, 0x75, 0xF9, 0xE8, 0, 0, 0, 0, 0xE3, 0xFE, 0x66, 0x0F, 0x58,
        0xC1, 0xFF, 0x25, 0, 0, 0, 0,
    ];
    // JECXZ and LOOP too, whose targets `as` takes in another form, and as far as they
    // reach, where one byte more is an error.
    let short = [&GOOD[..], &[0xE3, 0x7F, 0xE2, 0x80]].concat();
    for (is_64, text, march, count) in [
        (false, &GOOD[..], "i386", 5),
        (false, &short, "i386", 7),
        (false, &[0x0F, 0xC8, 0xC3], "i486", 2),
        (true, &long, "generic64", 7),
    ] {
        if let Some(trip) = send(is_64, text, march)? {
            assert_eq!(trip.instructions, count);
            assert_eq!(trip.rejected, [], "{march}");
        }
    }
    Ok(())
}

/// Every shape of instruction goes round, so that what `objdump` prints and `as` does
/// not take is known before a compiler emits it.
fn round_trip_takes_every_shape(is_64: bool) -> Result<(), String> {
    let mode = if is_64 { Mode::Bits64 } else { Mode::Bits32 };
    let (code, count) = every_shape(mode);
    let march = "corei7+3dnowa+sse4a+ibt";
    if let Some(trip) = send(is_64, &code, march)? {
        assert_eq!(trip.instructions, count);
        let rejected: Vec<String> = trip.rejected.iter().map(|r| r.to_string()).collect();
        assert_eq!(rejected, Vec::<String>::new());
    }
    Ok(())
}

/// The negative control of TESTING 15.4 item 3, and item 8.
fn round_trip_rejects() -> Result<(), String> {
    if let Some(trip) = send(false, &[0x90, 0x0F, 0xC8, 0xC3], "i386")? {
        assert_eq!(trip.instructions, 3);
        let rejected: Vec<String> = trip.rejected.iter().map(|r| r.to_string()).collect();
        assert_eq!(
            rejected,
            ["0x80480c1: `bswap  %eax`: `bswap' is not supported on `i386'"]
        );
    }
    let code = [
        0x48, 0x0F, 0xC7, 0x0F, 0x9F, 0x90, 0x9E, 0xF3, 0x0F, 0xB8, 0xC1,
    ];
    if let Some(trip) = send(true, &code, "generic64")? {
        assert_eq!(trip.instructions, 5);
        let names = trip
            .rejected
            .iter()
            .map(|r| r.line.split(' ').next().unwrap());
        let names: Vec<&str> = names.collect();
        assert_eq!(names, ["cmpxchg16b", "lahf", "sahf", "popcnt"]);
    }
    Ok(())
}

/// A round trip that checked nothing, or not all, is an error and never a pass.
fn round_trip_is_not_vacuous() {
    if tool("as").is_none() || tool("objdump").is_none() {
        let _ = send(false, &GOOD, "i386");
        return;
    }
    let error = |result: Result<_, String>| result.unwrap_err();
    let dir = TempDir::new("audit");
    let path = dir.join("program");
    let image = Image {
        is_64: false,
        text: &GOOD,
        has_data: false,
        symbols: false,
    };
    fs::write(&path, image.build().bytes).unwrap();
    assert!(error(round_trip(&path, "i386")).contains("no section of code"));
    assert!(error(send(false, &[], "i386")).contains("no section of code"));
    assert!(error(send(false, &GOOD, "i999")).contains("as does not take -march=i999"));
    // A level that does not go with the class is not an answer about the code.
    assert!(error(send(true, &[0x48, 0x31, 0xC0], "i386")).contains("-march=i386"));
    assert!(error(send(false, &[0x0F, 0x04, 0xC3], "i386")).contains("as did not judge line 1"));
    // `objdump` does not show a string table, whatever its flags say.
    let mut file = Image {
        is_64: false,
        text: &GOOD,
        has_data: true,
        symbols: true,
    }
    .build();
    file.set("sh6_flags", 4);
    fs::write(&path, &file.bytes).unwrap();
    assert!(error(round_trip(&path, "i386")).contains("objdump shows 11 of "));
    fs::write(&path, "text").unwrap();
    assert!(error(round_trip(&path, "i386")).contains("e_ident"));
    assert!(round_trip(&dir.join("absent"), "i386").is_err());
}

fn reads_tool_output() {
    let listing = "\n/tmp/x:     file format elf32-i386\n\nDisassembly of section .text:\n\n\
                   080480c0 <_start>:\n 80480c0:\t90                   \tnop\n \
                   80480c1:\te8 fa ff ff ff       \tcall   80480c0 <_start>\n";
    let lines: Vec<DisasmLine> = disassembly(listing).collect();
    let line = |address, len, text| DisasmLine { address, len, text };
    let call = "call   80480c0 <_start>";
    assert_eq!(lines, [line(0x80480C0, 1, "nop"), line(0x80480C1, 5, call)]);

    let stderr = "in.s: Assembler messages:\nin.s:3: Error: `bswap' is not supported on `i386'\n\
                  in.s:4: Warning: something\nin.s:12: Error: no such instruction: `x'\n";
    let errors: Vec<(usize, String)> = assembler_errors(stderr).collect();
    assert_eq!((errors.len(), errors[0].0, errors[1].0), (2, 3, 12));
    assert!(is_level_rejection(&errors[0].1));
    assert!(!is_level_rejection(&errors[1].1));
    assert!(is_level_rejection("unsupported instruction `popcnt'"));
}

pub fn register(h: &mut Harness) {
    h.case("audit/good_code", passes_good_code);
    h.case("audit/each_problem", finds_each_problem);
    h.case("audit/all_problems", finds_all_problems);
    h.case("audit/any_byte", survives_any_byte);
    h.case("audit/tool_output", reads_tool_output);
    h.case("audit/round_trip/accepts", round_trip_accepts);
    if tool("as").is_some() {
        for is_64 in [false, true] {
            let name = format!("audit/round_trip/every_shape/64_{is_64}");
            h.case(name, move || round_trip_takes_every_shape(is_64));
        }
    } else {
        skip_oracle("as", 2, "not found");
    }
    h.case("audit/round_trip/rejects", round_trip_rejects);
    h.case("audit/round_trip/not_vacuous", round_trip_is_not_vacuous);
}
