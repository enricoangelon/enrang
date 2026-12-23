//! Templates of inline assembly: what each means, and what is said about a wrong one.

use enrang_target::{Arch, CpuLevel, Feature, FeatureSet};
use enrang_testkit::{Harness, decode};
use enrang_x86::InlineErrorKind as E;
use enrang_x86::{
    Assembler, CodeBlob, Fixup, FixupKind, Inline, InlineError, InlineOptions, Mnemonic, Mode,
    SymbolRef, parse_inline,
};

use crate::bytes::EVERYTHING;

const SYM: SymbolRef = SymbolRef(7);
const ORIGIN: SymbolRef = SymbolRef(1);

fn symbols(name: &str) -> Option<SymbolRef> {
    match name {
        "sym" => Some(SYM),
        "origin" => Some(ORIGIN),
        _ => None,
    }
}

/// Everything a template can be allowed.
fn all(mode: Mode) -> InlineOptions<'static> {
    InlineOptions {
        naked: true,
        symbols: Some(&symbols),
        origin: Some(ORIGIN),
        ..InlineOptions::new(mode, EVERYTHING)
    }
}

/// What a user's `asm` can have.
fn user(mode: Mode) -> InlineOptions<'static> {
    InlineOptions::new(mode, EVERYTHING)
}

fn read(src: &str, options: &InlineOptions) -> Inline {
    parse_inline(src, options).unwrap_or_else(|errors| panic!("{src:?}: {errors:?}"))
}

fn blob(src: &str, options: &InlineOptions) -> CodeBlob {
    let mut code = Assembler::new(options.mode, options.allowed);
    code.inline(&read(src, options));
    code.finish()
}

fn bytes(src: &str, mode: Mode) -> Vec<u8> {
    blob(src, &all(mode)).bytes
}

/// The errors of a template, each with the text it is about.
fn errors<'a>(src: &'a str, options: &InlineOptions) -> Vec<(&'a str, E)> {
    let errors = parse_inline(src, options).expect_err(src);
    (errors.into_iter())
        .map(|InlineError { range, kind }| (&src[range], kind))
        .collect()
}

#[track_caller]
fn one_error(src: &str, options: &InlineOptions, about: &str, kind: E) {
    assert_eq!(errors(src, options), [(about, kind)], "{src:?}");
}

/// Every way a template can be unreadable: the template, what the error is about, and why.
fn syntax() {
    let number =
        "a number is decimal, or hexadecimal as in `0x1F` or `1Fh`, and has at most 64 bits";
    let factor = "a register is multiplied by 1, 2, 4 or 8";
    let table = [
        ("mov eax, 012", "012", number),
        ("mov eax, 0x", "0x", number),
        ("mov eax, 12ab", "12ab", number),
        ("mov eax, 1_000", "1_000", number),
        (
            "mov rax, 18446744073709551616",
            "18446744073709551616",
            number,
        ),
        (
            "db 'abc\nnop",
            "'abc",
            "the text has no closing quote on its line",
        ),
        ("mov eax, #1", "#", "this character has no meaning here"),
        ("nop è", "è", "this character has no meaning here"),
        ("eax: nop", "eax", "a register cannot name a label"),
        ("[eax]", "[", "an instruction starts with its name"),
        ("5 nop", "5", "an instruction starts with its name"),
        (
            "rep\nmovsb",
            "",
            "a prefix goes before an instruction on its line",
        ),
        ("jmp short 5", "5", "`short` goes before a label"),
        (
            "jmp short sym",
            "sym",
            "only a label of this `asm` is known to be near",
        ),
        ("l: jmp short l, 5", ",", "the statement should end here"),
        ("mov eax ebx", "ebx", "a comma goes between operands"),
        ("mov eax, ebx + 1", "+", "a comma goes between operands"),
        ("mov eax,", "", "an operand is missing after the comma"),
        (
            "l: mov qword ptr [rip + sym], offset l",
            "mov qword ptr [rip + sym], offset l",
            "an instruction with the address of a label has no other symbol",
        ),
        (
            "mov al, 'ab'",
            "'ab'",
            "a text is an operand only if it is one ASCII character",
        ),
        (
            "mov al, 'è'",
            "'è'",
            "a text is an operand only if it is one ASCII character",
        ),
        (
            "mov dword [eax], 5",
            "[",
            "`ptr` goes after the size of a memory operand",
        ),
        ("mov eax, offset 5", "", "`offset` goes before a symbol"),
        (
            "mov eax, sym",
            "sym",
            "write `[name]` for the memory at a symbol, and `offset name` for its address",
        ),
        ("jmp 0x10000:5", "0x10000", "a selector has 16 bits"),
        (
            "jmp 8:0x100000000",
            "0x100000000",
            "an offset has at most 32 bits",
        ),
        (
            "mov eax, st(8)",
            "st",
            "the registers of the x87 are `st(0)` to `st(7)`",
        ),
        ("mov rax, rip", "rip", "`rip` is only part of an address"),
        (
            "mov eax, dword ptr 5",
            "5",
            "a memory operand is in brackets",
        ),
        (
            "mov eax, [ebx ecx]",
            "ecx",
            "the address should end here, with `]`",
        ),
        ("mov eax, [ebx", "", "the address should end here, with `]`"),
        (
            "mov eax, [al]",
            "[",
            "an address is made of 16-, 32- or 64-bit registers",
        ),
        (
            "mov eax, [rax + ebx]",
            "[",
            "the registers of an address have one size",
        ),
        (
            "mov eax, [rax*2 + rbx*4]",
            "[",
            "an address has one scaled register",
        ),
        (
            "mov eax, [rax + rbx + rcx]",
            "[",
            "an address has at most a base and an index",
        ),
        (
            "mov eax, [rip + rax]",
            "[",
            "`rip` goes with a symbol alone",
        ),
        ("mov eax, [rip + 5]", "[", "`rip` goes with a symbol alone"),
        (
            "mov eax, [rax + 0x80000000]",
            "[",
            "the displacement does not fit the address",
        ),
        ("mov eax, 5 * 3", "3", "only a register is multiplied"),
        ("mov eax, (5", "", "a `)` is missing"),
        ("mov eax, [rax*3]", "rax", factor),
        ("mov eax, [3*rax]", "rax", factor),
        ("mov eax, [rax*rbx]", "rax", factor),
        (
            "mov eax, offset sym + origin",
            "origin",
            "one symbol can be added, and none subtracted",
        ),
        (
            "mov eax, offset 5 - sym",
            "sym",
            "one symbol can be added, and none subtracted",
        ),
        (
            "mov eax, +",
            "",
            "a number, a register or a symbol is missing here",
        ),
        (
            "mov eax, []",
            "]",
            "a number, a register or a symbol is missing here",
        ),
        (
            "mov eax, [rax - rbx]",
            "rbx",
            "a register cannot be subtracted",
        ),
        (
            "mov eax, 1 + ebx",
            "1",
            "a register can only be added to inside `[` and `]`",
        ),
        (
            "mov eax, $ - $$",
            "$",
            "`$` and `$$` are for the count of `times`",
        ),
        (
            "mov rax, 0xFFFFFFFFFFFFFFFF + 1",
            "0xFFFFFFFFFFFFFFFF",
            "the number has more than 64 bits",
        ),
        ("align 3", "3", "`align` takes a power of two up to 4096"),
        ("align 0", "0", "`align` takes a power of two up to 4096"),
        (
            "align 8192",
            "8192",
            "`align` takes a power of two up to 4096",
        ),
        (
            "align sym",
            "sym",
            "`align` takes a power of two up to 4096",
        ),
        ("align 4 5", "5", "the statement should end here"),
        (
            "times $ db 0",
            "$",
            "the count of `times` is a number, or has `$ - $$` in it",
        ),
        (
            "times sym db 0",
            "sym",
            "the count of `times` is a number, or has `$ - $$` in it",
        ),
        (
            "times 5 nop",
            "nop",
            "`times` repeats `db`, `dw`, `dd` or `dq`",
        ),
        ("times 2 dd sym", "sym", "`times` repeats numbers"),
        ("db sym", "sym", "an address does not fit a byte"),
        ("db 256", "256", "the value does not fit"),
        ("dw -0x8001", "-", "the value does not fit"),
        (
            "dd 1, 0x100000000, 2",
            "0x100000000",
            "the value does not fit",
        ),
        ("db 1 2", "2", "the statement should end here"),
    ];
    for (src, about, why) in table {
        one_error(src, &all(Mode::M64), about, E::Syntax(why));
    }
}

fn unknown_names() {
    let options = user(Mode::M32);
    match &errors("nop; MVO eax, 1", &options)[..] {
        [("MVO", E::UnknownMnemonic { name, candidates })] => {
            assert_eq!(name, "MVO");
            assert!(
                ["mov", "cmovne", "sal"]
                    .iter()
                    .all(|name| candidates.contains(name))
            );
            assert!(!candidates.contains(&"align"), "it is not a naked body");
        }
        errors => panic!("{errors:?}"),
    }
    match &errors("algn 4", &all(Mode::M32))[..] {
        [("algn", E::UnknownMnemonic { candidates, .. })] => {
            assert!(candidates.contains(&"align"));
        }
        errors => panic!("{errors:?}"),
    }
    match &errors("mov eax, exb", &options)[..] {
        [("exb", E::UnknownRegister { name, candidates })] => {
            assert_eq!(name, "exb");
            assert!(candidates.contains(&"ebx") && candidates.contains(&"st"));
            assert!(!candidates.contains(&"rbx"), "a name of another mode");
        }
        errors => panic!("{errors:?}"),
    }
    // Too far from any register to be one.
    let name = || "counter".to_owned();
    one_error(
        "mov eax, counter",
        &options,
        "counter",
        E::Symbol { name: name() },
    );
    one_error(
        "mov eax, [counter + 4]",
        &all(Mode::M32),
        "counter",
        E::Symbol { name: name() },
    );
    one_error(
        "jmp f",
        &options,
        "f",
        E::Symbol {
            name: "f".to_owned(),
        },
    );
    one_error(
        "call counter",
        &options,
        "counter",
        E::Symbol { name: name() },
    );
    // Without a function there are no symbols at all.
    let sym = E::Symbol {
        name: "sym".to_owned(),
    };
    one_error("call sym", &options, "sym", sym);
}

fn modes() {
    for (src, about) in [
        ("mov rax, 1", "rax"),
        ("mov R8d, 1", "R8d"),
        ("mov sil, 1", "sil"),
        ("addsd xmm0, xmm8", "xmm8"),
        ("mov eax, [rbx + 4]", "rbx"),
        ("mov cr8, eax", "cr8"),
        ("mov eax, [eip + 4]", "eip"),
    ] {
        let name = about.to_owned();
        one_error(src, &user(Mode::M32), about, E::RegisterMode { name });
    }
    for (src, name, mode) in [
        ("pusha", "pusha", Mode::M64),
        ("les eax, [rbx]", "les", Mode::M64),
        ("swapgs", "swapgs", Mode::M32),
        ("cdqe", "cdqe", Mode::M16),
        ("Jrcxz l; l:", "Jrcxz", Mode::M32),
    ] {
        let about = src.split(';').next().unwrap();
        let name = name.to_owned();
        one_error(src, &user(mode), about, E::InstructionMode { name });
    }
}

fn operands() {
    let m32 = user(Mode::M32);
    for src in [
        "mov eax, cx",
        "add 5, eax",
        "int 256",
        "mov [eax], [ebx]",
        "ret eax",
        "nop 5",
    ] {
        let name = src.split(' ').next().unwrap().to_owned();
        one_error(src, &m32, src, E::Operands { name });
    }
    for src in [
        "inc [eax]",
        "mov [eax], 5",
        "shl [eax], cl",
        "Fnstcw [eax + 5000]",
    ] {
        let name = src.split(' ').next().unwrap().to_owned();
        match name.as_str() {
            // An instruction with one size of memory does not need it said.
            "Fnstcw" => drop(read(src, &m32)),
            _ => one_error(src, &m32, src, E::MemorySize { name }),
        }
    }
    for src in [
        "lock mov eax, ebx",
        "lock add eax, 1",
        "rep add eax, 1",
        "repne movsb",
    ] {
        let name = src.split(' ').nth(1).unwrap().to_owned();
        one_error(src, &m32, src, E::Prefix { name });
    }
    one_error("cmpxchg8b eax", &m32, "cmpxchg8b eax", E::Cmpxchg8bRegister);
    one_error(
        "lock cmpxchg8b eax",
        &m32,
        "lock cmpxchg8b eax",
        E::Cmpxchg8bRegister,
    );
}

fn refused_families() {
    let m32 = user(Mode::M32);
    let vector = |name: &str| E::Vector {
        name: name.to_owned(),
    };
    for src in [
        "movaps xmm0, xmm1",
        "emms",
        "pfadd mm0, mm1",
        "PXOR xmm0, xmm0",
    ] {
        let name = src.split(' ').next().unwrap();
        one_error(src, &m32, name, vector(name));
    }
    one_error("movd mm3, eax", &m32, "mm3", vector("mm3"));
    for src in ["fadd st, st(1)", "fldpi", "fstp qword ptr [eax]"] {
        let name = src.split(' ').next().unwrap();
        one_error(
            src,
            &m32,
            name,
            E::X87 {
                name: name.to_owned(),
            },
        );
    }
    // What code needs to find an FPU and to save its state.
    for src in [
        "fninit",
        "fnstsw ax",
        "fnstcw word ptr [eax]",
        "fnsave [eax]",
        "frstor [eax]",
    ] {
        read(src, &m32);
    }
    for src in ["db 0x90", "align 16", "times 3 db 0"] {
        let name = src.split(' ').next().unwrap().to_owned();
        one_error(src, &m32, src, E::Data { name });
    }
}

/// Every instruction of the other decoder is known, refused as a vector one, or on this
/// list.
fn every_name_is_known() {
    let left_out = [
        // The decoder's names for string instructions, without a size.
        "cmps",
        "ins",
        "lods",
        "movs",
        "outs",
        "scas",
        "stos",
        // Later than every level, and with no feature to ask for.
        "crc32",
        "endbr32",
        "endbr64",
        "fisttp",
        "monitor",
        "mwait",
        "rdpmc",
        "rdtscp",
        "roundsd",
        "roundss", // 3DNow!, but no vector.
        "prefetch",
        "prefetchw", // For firmware and debuggers alone, or never to be run.
        "int1",
        "rsm",
        "ud0",
        "ud1", // It would need a size, as `sysretd` and `sysretq` have.
        "sysret",
    ];
    let unknown: Vec<&str> = (decode::mnemonics().into_iter())
        .filter(|name| Mnemonic::from_name(name, 1).is_none())
        .filter(|name| {
            let errors = parse_inline(name, &user(Mode::M32)).expect_err(name);
            !matches!(errors[0].kind, E::Vector { .. })
        })
        .collect();
    let mut left_out = left_out.to_vec();
    left_out.sort_unstable();
    assert_eq!(unknown, left_out);
}

fn levels() {
    let i386 = InlineOptions::new(Mode::M32, CpuLevel::I386.features(Arch::I386));
    let level = |name: &str, form: &str, missing: &[Feature]| E::Level {
        name: name.to_owned(),
        form: form.to_owned(),
        missing: FeatureSet::of(missing),
    };
    let cpuid = level("cpuid", "cpuid", &[Feature::Cpuid]);
    one_error("cpuid", &i386, "cpuid", cpuid);
    let src = "xor eax, eax\nBSWAP eax ; ret";
    one_error(
        src,
        &i386,
        "BSWAP eax",
        level("BSWAP", "bswap r32", &[Feature::Bswap]),
    );
    let src = "fcmovne st, st(1)";
    one_error(
        src,
        &i386,
        "fcmovne",
        E::X87 {
            name: "fcmovne".to_owned(),
        },
    );
    // The oldest boot code: no 32-bit registers, no `fs`, and no far `jcc`, which only the
    // layout finds out.
    let i8086 = InlineOptions {
        naked: true,
        ..InlineOptions::new(Mode::M16, FeatureSet::EMPTY)
    };
    let ia32 = [Feature::Ia32];
    for (src, form) in [
        ("mov eax, 1", "mov r32, imm"),
        ("push 1", "push imm"),
        ("mov ax, fs:[0]", "mov r16, m"),
        ("mov ax, [eax]", "mov r16, m"),
    ] {
        let name = src.split(' ').next().unwrap();
        one_error(src, &i8086, src, level(name, form, &ia32));
    }
    let src = "jc far\ntimes 200 db 0\nfar: ret";
    one_error(src, &i8086, "jc far", level("jc", "jc", &ia32));
    read("jc far\ntimes 127 db 0\nfar: ret", &i8086);
}

fn labels() {
    let m32 = user(Mode::M32);
    let duplicate = E::DuplicateLabel {
        name: "a".to_owned(),
    };
    let src = "a: nop\na: nop";
    let errors = parse_inline(src, &m32).unwrap_err();
    assert_eq!(
        errors,
        [InlineError {
            range: 7..8,
            kind: duplicate
        }]
    );
    let far = |src: &str| format!("{src} there\n{}there:", "nop\n".repeat(128));
    for src in ["loop", "jecxz", "jmp short", "jne short"] {
        one_error(&far(src), &m32, &format!("{src} there"), E::TooFar);
    }
    assert_eq!(
        bytes(&far("jne"), Mode::M32)[..6],
        [0x0F, 0x85, 0x80, 0, 0, 0]
    );

    // The address of a label is known only with a symbol for the start of the code.
    let address = E::LabelAddress {
        name: "a".to_owned(),
    };
    one_error("a: mov eax, offset a", &m32, "a", address);

    for (src, expected) in [
        ("jmp a; a:", vec![0xEB, 0x00]),
        (
            "a: b: nop; jmp a; jmp b",
            vec![0x90, 0xEB, 0xFD, 0xEB, 0xFB],
        ),
        // Names of instructions, sizes and symbols are free for labels.
        ("loop: loop loop", vec![0xE2, 0xFE]),
        ("sym: jmp sym", vec![0xEB, 0xFE]),
        (".L1:\n\tcall .L1", vec![0xE8, 0xFB, 0xFF, 0xFF, 0xFF]),
    ] {
        assert_eq!(bytes(src, Mode::M32), expected, "{src}");
    }

    // Each template has its own labels.
    let code = read("a: jmp a", &m32);
    let mut twice = Assembler::new(Mode::M32, EVERYTHING);
    twice.inline(&code);
    twice.inline(&code);
    assert_eq!(twice.finish().bytes, [0xEB, 0xFE, 0xEB, 0xFE]);
}

fn several_errors() {
    let src =
        "mvo eax, 1\nmov eax, [ebx*3], exc\nnop\nbswap eax; loop far\ndb 256\nfadd\nfar2: pusha";
    let mut options = InlineOptions::new(Mode::M64, FeatureSet::of(&[Feature::Ia32]));
    options.naked = true;
    let found = errors(src, &options);
    let abouts: Vec<&str> = found.iter().map(|(about, _)| *about).collect();
    let expected = [
        "mvo",
        "ebx",
        "exc",
        "bswap eax",
        "far",
        "256",
        "fadd",
        "pusha",
    ];
    assert_eq!(abouts, expected, "{found:?}");
}

fn popa() {
    let src = "pusha\npopa; nop\n  POPAD";
    let code = read(src, &user(Mode::M32));
    assert_eq!(code.popa, [6..10, 18..23]);
    assert_eq!(bytes(src, Mode::M32), [0x60, 0x61, 0x90, 0x61]);
    let options = InlineOptions {
        nop_after_popa: true,
        ..user(Mode::M32)
    };
    assert_eq!(
        blob(src, &options).bytes,
        [0x60, 0x61, 0x90, 0x90, 0x61, 0x90]
    );
    assert!(read("pushad; popfd", &options).popa.is_empty());
}

fn numbers() {
    for (written, value) in [
        ("31", 31),
        ("0x1F", 31),
        ("0X1f", 31),
        ("1Fh", 31),
        ("0FFH", 255),
        ("0", 0),
        ("-1", 0xFFFF_FFFF),
        ("+ 5", 5),
        ("(1 + 2) - (3 - 9)", 9),
        ("-(-(7))", 7),
        ("'A'", 65),
        ("\"'\"", 39),
        ("4294967295", 0xFFFF_FFFF),
        ("-0x80000000", 0x8000_0000),
    ] {
        let mut expected = vec![0xB8];
        expected.extend_from_slice(&u32::to_le_bytes(value));
        assert_eq!(
            bytes(&format!("mov eax, {written}"), Mode::M32),
            expected,
            "{written}"
        );
    }
    let deep = |n: usize| format!("mov eax, {}1{}", "(".repeat(n), ")".repeat(n));
    read(&deep(30), &user(Mode::M32));
    // Not a crash.
    assert!(parse_inline(&deep(100_000), &user(Mode::M32)).is_err());
}

/// The same instruction, written in other ways than ours.
fn spellings() {
    for (one, other) in [
        (
            "MOV EAX, DWORD PTR FS:[EBX+4]",
            "mov eax, dword ptr fs:[ebx + 4]",
        ),
        ("mov eax, fs:[4 + ebx]", "mov eax, dword ptr fs:[ebx + 4]"),
        ("mov eax, fs:4", "mov eax, fs:[4]"),
        ("mov eax, [2*ecx + ebx - 8]", "mov eax, [ebx + ecx*2 - 8]"),
        ("mov eax, [ebx + esp]", "mov eax, [esp + ebx*1]"),
        ("mov eax, [ebx + (4 - 8)]", "mov eax, [ebx - 4]"),
        ("mov eax, [0xFFFFFFFF]", "mov eax, [-1]"),
        ("jz a; a:", "je a; a:"),
        ("sal eax, 1", "shl eax, 1"),
        ("repz cmpsb", "repe cmpsb"),
        ("rep cmpsb", "repe cmpsb"),
        ("repnz scasb", "repne scasb"),
        ("\r\n nop \r\n;;\n ret ;", "nop\nret"),
        ("fnstsw AX", "fnstsw ax"),
        ("pushf", "pushfd"),
    ] {
        assert_eq!(bytes(one, Mode::M32), bytes(other, Mode::M32), "{one}");
    }
    assert_eq!(bytes("", Mode::M32), []);
    assert_eq!(bytes(" \n ; ", Mode::M32), []);
}

fn directives() {
    for (src, expected) in [
        ("db 1, -1, 255, 0x7F", &[1, 0xFF, 0xFF, 0x7F][..]),
        ("DB 'it''s', \"a;b\", 0", b"it\0"),
        ("db 'a', \"b;c\", 10", b"ab;c\n"),
        ("dw 0xAA55, -2", &[0x55, 0xAA, 0xFE, 0xFF]),
        ("dd 0x12345678", &[0x78, 0x56, 0x34, 0x12]),
        (
            "dq -2, 1",
            &[
                0xFE, 255, 255, 255, 255, 255, 255, 255, 1, 0, 0, 0, 0, 0, 0, 0,
            ],
        ),
        ("dq 0xFFFFFFFFFFFFFFFF", &[255; 8]),
        ("nop; align 4; ret", &[0x90, 0x90, 0x90, 0x90, 0xC3]),
        ("align 4; ret; align 1", &[0xC3]),
        ("times 2 dw 1, 2", &[1, 0, 2, 0, 1, 0, 2, 0]),
        ("times 0 db 1", &[]),
        ("nop; times 4 - ($ - $$) db 7", &[0x90, 7, 7, 7]),
        ("nop; times $ - $$ + 1 db 7", &[0x90, 7, 7]),
    ] {
        if src.contains("''") {
            // A quote does not escape itself.
            assert!(parse_inline(src, &all(Mode::M16)).is_err(), "{src}");
            continue;
        }
        assert_eq!(bytes(src, Mode::M16), expected, "{src}");
    }
    let naked = all(Mode::M16);
    assert_eq!(read("align 4; align 16; align 8", &naked).align, 16);
    assert_eq!(read("nop", &naked).align, 1);
    for (src, count) in [
        ("times -1 db 0", -1),
        ("nop; nop; times 1 - ($ - $$) db 0", -1),
        ("times 0x7FFFFFFFFFFFFFFF dq 0", i64::MAX),
    ] {
        let about = src.rsplit("; ").next().unwrap();
        one_error(src, &naked, about, E::Times(count));
    }
}

/// `$$` is where the template starts, and labels are so far from the start of the code.
fn after_other_code() {
    let options = all(Mode::M32);
    let mut code = Assembler::new(Mode::M32, EVERYTHING);
    code.bytes(&[0xCC; 3]);
    code.inline(&read(
        "nop; times 4 - ($ - $$) db 0; a: mov eax, offset a + 2; dd a",
        &options,
    ));
    let blob = code.finish();
    assert_eq!(blob.bytes.len(), 3 + 4 + 5 + 4);
    let fixup = |offset, addend| Fixup {
        offset,
        kind: FixupKind::Abs32,
        sym: ORIGIN,
        addend,
    };
    assert_eq!(blob.fixups, [fixup(8, 9), fixup(12, 7)]);
}

fn symbol_operands() {
    let fixup = |src: &str, mode| match &blob(src, &all(mode)).fixups[..] {
        &[
            Fixup {
                offset,
                kind,
                sym,
                addend,
            },
        ] => (offset, kind, sym, addend),
        fixups => panic!("{src}: {fixups:?}"),
    };
    use FixupKind::{Abs16, Abs32, Abs64, Rel16, Rel32, RipRel32};
    for (src, mode, expected) in [
        ("call sym", Mode::M32, (1, Rel32, SYM, 0)),
        ("jmp sym", Mode::M16, (1, Rel16, SYM, 0)),
        ("jne sym", Mode::M64, (2, Rel32, SYM, 0)),
        ("mov eax, offset sym", Mode::M32, (1, Abs32, SYM, 0)),
        (
            "mov eax, OFFSET sym - 4 + 1",
            Mode::M32,
            (1, Abs32, SYM, -3),
        ),
        ("mov ax, offset sym", Mode::M16, (1, Abs16, SYM, 0)),
        ("movabs rcx, offset sym", Mode::M64, (2, Abs64, SYM, 0)),
        ("mov ecx, [sym + 8]", Mode::M32, (2, Abs32, SYM, 8)),
        ("mov ecx, [sym + ebx*4 + 8]", Mode::M32, (3, Abs32, SYM, 8)),
        // In 64-bit code a symbol is always so far from `rip`, whether or not that is said.
        (
            "mov ecx, [rip + sym + 8]",
            Mode::M64,
            (2, RipRel32 { trailing: 0 }, SYM, 8),
        ),
        (
            "mov dword ptr [sym], 5",
            Mode::M64,
            (2, RipRel32 { trailing: 4 }, SYM, 0),
        ),
        ("jmp 8:sym", Mode::M16, (1, Abs16, SYM, 0)),
        ("jmpd 8:sym + 1", Mode::M16, (2, Abs32, SYM, 1)),
        ("db 1; dw sym", Mode::M16, (1, Abs16, SYM, 0)),
        ("dd sym - 1", Mode::M32, (0, Abs32, SYM, -1)),
        ("dq 5, sym, 6", Mode::M64, (8, Abs64, SYM, 0)),
        ("nop; a: lgdt [a]", Mode::M32, (4, Abs32, ORIGIN, 1)),
        (
            "nop; a: lea rax, [rip + a]",
            Mode::M64,
            (4, RipRel32 { trailing: 0 }, ORIGIN, 1),
        ),
        ("jmp 8:a; a:", Mode::M32, (1, Abs32, ORIGIN, 7)),
    ] {
        assert_eq!(fixup(src, mode), expected, "{src}");
    }
}

/// The boot sector of SPEC 7.5.
fn boot_sector() {
    let src = "
        cli
        xor ax, ax
        mov ds, ax
        mov si, offset text
    next:
        lodsb
        test al, al
        jz done
        mov ah, 0Eh
        int 10h
        jmp next
    done:
        hlt
        jmp done
    text: db 'Enrang', 0
        times 510 - ($ - $$) db 0
        dw 0xAA55";
    let options = InlineOptions {
        allowed: FeatureSet::EMPTY,
        ..all(Mode::M16)
    };
    let blob = blob(src, &options);
    assert_eq!(blob.bytes.len(), 512);
    assert_eq!(blob.bytes[510..], [0x55, 0xAA]);
    let [
        Fixup {
            offset: 6,
            kind: FixupKind::Abs16,
            sym: ORIGIN,
            addend,
        },
    ] = blob.fixups[..]
    else {
        panic!("{:?}", blob.fixups);
    };
    assert_eq!(blob.bytes[addend as usize..][..7], *b"Enrang\0");
}

pub fn register(h: &mut Harness) {
    h.case("inline/errors/syntax", syntax);
    h.case("inline/errors/unknown names", unknown_names);
    h.case("inline/errors/modes", modes);
    h.case("inline/errors/operands", operands);
    h.case("inline/errors/refused families", refused_families);
    h.case("inline/errors/levels", levels);
    h.case("inline/errors/several at once", several_errors);
    h.case("inline/every name is known", every_name_is_known);
    h.case("inline/labels", labels);
    h.case("inline/popa", popa);
    h.case("inline/numbers", numbers);
    h.case("inline/spellings", spellings);
    h.case("inline/directives", directives);
    h.case("inline/after other code", after_other_code);
    h.case("inline/symbols", symbol_operands);
    h.case("inline/boot sector", boot_sector);
}
