//! Files of the formats this compiler writes: another reader finds in them what the
//! image has, `readelf` finds the same, and the system runs one.

#![forbid(unsafe_code)]

use std::fs;
use std::io::ErrorKind;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, ExitCode, ExitStatus};
use std::thread::sleep;
use std::time::Duration;

use enrang_format::write_elf64;
use enrang_link::*;
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::elf::{Elf, check_executable, compare_loaded, compare_readelf};
use enrang_testkit::{Harness, TempDir};

/// A program that returns the sum of what its sections hold: 3 in one that is only
/// read, 4 in one with values, and 5, which it writes first, in one with none.
fn program(sections: &[Section]) -> LinkedImage {
    let mut code = vec![0x31, 0xff];
    let mut relocs = Vec::new();
    for (i, section) in sections.iter().enumerate() {
        if *section == Section::Bss {
            // mov dword ptr [rip + x], 5
            code.extend([0xc7, 0x05, 0, 0, 0, 0, 5, 0, 0, 0]);
            relocs.push((code.len() - 8, 4, i));
        }
        // add edi, [rip + x]
        code.extend([0x03, 0x3d, 0, 0, 0, 0]);
        relocs.push((code.len() - 4, 0, i));
    }
    // mov eax, 60; syscall
    code.extend([0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
    let mut pieces = vec![Piece {
        section: Section::Text,
        align: 16,
        bytes: code,
        zeros: 0,
        relocs: (relocs.iter())
            .map(|&(at, trailing, i)| Reloc {
                offset: at as u32,
                kind: RelocKind::RipRel32 { trailing },
                sym: SymId(i as u32 + 1),
                addend: 0,
            })
            .collect(),
    }];
    for &section in sections {
        let bytes = match section {
            Section::Bss => Vec::new(),
            Section::Data => vec![4, 0, 0, 0],
            _ => vec![3, 0, 0, 0],
        };
        pieces.push(Piece {
            section,
            align: 4,
            zeros: 4 - bytes.len() as u64,
            bytes,
            relocs: Vec::new(),
        });
    }
    let symbols = (0..pieces.len()).map(|i| SymbolDef {
        name: format!("piece {i}"),
        place: Place::Piece(PieceId(i as u32), 0),
    });
    let object = Object {
        symbols: symbols.collect(),
        pieces,
        entry: SymId(0),
    };
    let spec = resolve("x86_64-linux", &TargetOpts::default())
        .expect("a row")
        .0;
    link(&object, &spec).expect("an image")
}

/// Every program has constants, if only the texts of its panics.
const KINDS: [&[Section]; 5] = [
    &[Section::Rodata],
    &[Section::Rodata, Section::Trace],
    &[Section::Rodata, Section::Data],
    &[Section::Rodata, Section::Bss],
    &[Section::Rodata, Section::Trace, Section::Data, Section::Bss],
];

fn run(path: &Path) -> ExitStatus {
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).expect("a mode");
    loop {
        // A process that another case starts may still hold the file open.
        match Command::new(path).status() {
            Err(e) if e.kind() == ErrorKind::ExecutableFileBusy => sleep(Duration::from_millis(2)),
            made => return made.expect("it runs"),
        }
    }
}

fn check(sections: &[Section]) {
    let image = program(sections);
    let (plain, named) = (write_elf64(&image, false), write_elf64(&image, true));
    let dir = TempDir::new("format");
    let sum = sections.iter().map(|s| match s {
        Section::Data => 4,
        Section::Bss => 5,
        _ => 3,
    });
    let sum: i32 = sum.sum();
    for (name, bytes) in [("plain", &plain), ("named", &named)] {
        let elf = check_executable(bytes).unwrap_or_else(|e| panic!("{name}: {}", e.join("\n")));
        let path = dir.join(name);
        fs::write(&path, bytes).expect("a file");
        compare_readelf(&path, &elf).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(run(&path).code(), Some(sum), "{name}");
        assert_eq!(elf.header.entry, image.entry);
        assert_eq!(elf.loaded().count(), image.segments.len());
        for (there, here) in elf.loaded().zip(&image.segments) {
            assert_eq!(there.memory().start, here.addr);
            let size = here.bytes.len() as u64;
            assert_eq!(there.file(), here.offset..here.offset + size);
            assert_eq!(there.memory().end - there.memory().start, size + here.zeros);
        }
    }
    compare_loaded(&plain, &named).expect("the same program");
    // Without symbols the file ends with what is loaded.
    let last = image.segments.last().expect("a segment");
    assert_eq!(plain.len() as u64, last.offset + last.bytes.len() as u64);
    let elf = Elf::parse(&named).expect("a file");
    let names: Vec<(&str, u64, u64)> = (elf.symbols.iter().skip(1))
        .map(|s| (&s.name[..], s.value, s.size))
        .collect();
    let own: Vec<(&str, u64, u64)> = (image.symbols.iter())
        .map(|s| (&s.name[..], s.addr, s.size))
        .collect();
    assert_eq!(names, own);
    for (s, placed) in elf.symbols.iter().skip(1).zip(&image.symbols) {
        let section = &elf.sections[usize::from(s.shndx)];
        assert_eq!(section.name, placed.section.name());
        // `STT_FUNC` or `STT_OBJECT`.
        assert_eq!(s.info & 15, if section.name == ".text" { 2 } else { 1 });
    }
}

fn main() -> ExitCode {
    let mut h = Harness::new("format");
    for sections in KINDS {
        let names: Vec<&str> = sections.iter().map(|s| s.word()).collect();
        let name = format!("elf64/text {}", names.join(" "));
        h.case(name.trim_end(), move || check(sections));
    }
    // ARCHITECTURE 9.2, byte for byte.
    h.case("elf64/headers", || {
        let bytes = write_elf64(&program(&[Section::Rodata, Section::Data]), false);
        let u16_at = |at: usize| u16::from_le_bytes([bytes[at], bytes[at + 1]]);
        let u32_at = |at: usize| u32::from(u16_at(at)) | u32::from(u16_at(at + 2)) << 16;
        let u64_at = |at: usize| u64::from(u32_at(at)) | u64::from(u32_at(at + 4)) << 32;
        assert_eq!(bytes[..16], *b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
        assert_eq!((u16_at(16), u16_at(18), u32_at(20)), (2, 0x3e, 1));
        assert_eq!((u64_at(32), u64_at(40), u32_at(48)), (64, 0, 0));
        assert_eq!((u16_at(52), u16_at(54), u16_at(56)), (64, 56, 4));
        assert_eq!((u16_at(58), u16_at(60), u16_at(62)), (64, 0, 0));
        let segments: Vec<(u32, u32)> = (0..4)
            .map(|i| (u32_at(64 + 56 * i), u32_at(68 + 56 * i)))
            .collect();
        assert_eq!(segments, [(1, 5), (1, 4), (1, 6), (0x6474_e551, 6)]);
    });
    h.run()
}
