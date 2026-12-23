//! The ELF reader and the rules for executables: files built here are accepted, each
//! rule broken once is reported, and `readelf` reads the same in them and in real
//! programs.

use std::fs;
use std::path::Path;

use enrang_testkit::elf::{Elf, check_executable, compare_loaded, compare_readelf};
use enrang_testkit::{Harness, Rng, TempDir, rng_for, scaled, skip_oracle, tool};

use crate::decoder::PROGRAMS;

/// An executable of ARCHITECTURE 9.2 or 9.3, written field by field.
#[derive(Clone)]
pub struct Built {
    pub bytes: Vec<u8>,
    is_64: bool,
    sections_at: usize,
    symbols_at: usize,
}

/// What to put in one.
pub struct Image<'a> {
    pub is_64: bool,
    pub text: &'a [u8],
    /// With it come a `.data` and a `.bss`, and with neither there is no RW segment.
    pub has_data: bool,
    pub symbols: bool,
}

impl Image<'_> {
    pub fn base(&self) -> u64 {
        if self.is_64 { 0x40_0000 } else { 0x0804_8000 }
    }

    /// The address of the first byte of `.text`.
    pub fn start(&self) -> u64 {
        let count = if self.has_data { 4 } else { 3 };
        let headers = if self.is_64 {
            64 + 56 * count
        } else {
            52 + 32 * count
        };
        self.base() + u64::next_multiple_of(headers, 16)
    }

    pub fn build(&self) -> Built {
        let mut out = Writer {
            bytes: Vec::new(),
            is_64: self.is_64,
        };
        let is_64 = self.is_64;
        let (base, start) = (self.base(), self.start());
        let text_end = start - base + self.text.len() as u64;
        let rodata = (text_end.next_multiple_of(16), 24);
        let data = ((rodata.0 + rodata.1).next_multiple_of(8), 12);
        let file_end = if self.has_data {
            data.0 + data.1
        } else {
            rodata.0 + rodata.1
        };
        // The next page each time, at the same place in it.
        let (rodata_addr, data_addr) = (base + rodata.0 + 0x1000, base + data.0 + 0x2000);
        let bss = ((data_addr + data.1).next_multiple_of(16), 40);

        let names = b"\0.text\0.rodata\0.data\0.bss\0.symtab\0.strtab\0.shstrtab\0";
        let strings = b"\0helper\0_start\0table\0__bss_end\0limit\0";
        let symbol_size = if is_64 { 24 } else { 16 };
        let symtab = (file_end.next_multiple_of(8), 6 * symbol_size);
        let strtab = (symtab.0 + symtab.1, strings.len() as u64);
        let shstrtab = (strtab.0 + strtab.1, names.len() as u64);
        let sections = (shstrtab.0 + shstrtab.1).next_multiple_of(8);
        let count = if self.has_data { 4 } else { 3 };
        let (shoff, shnum, shstrndx) = if self.symbols {
            (sections, 8, 7)
        } else {
            (0, 0, 0)
        };

        out.bytes.extend(b"\x7FELF");
        out.bytes
            .extend([1 + u8::from(is_64), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        out.put(2, 2);
        out.put(2, if is_64 { 0x3E } else { 3 });
        out.put(4, 1);
        let (ehsize, phentsize, shentsize) = if is_64 { (64, 56, 64) } else { (52, 32, 40) };
        out.words(&[start, ehsize, shoff]);
        out.put(4, 0);
        for field in [ehsize, phentsize, count, shentsize, shnum, shstrndx] {
            out.put(2, field);
        }
        out.segment(1, 5, 0, base, [text_end; 2], 0x1000);
        out.segment(1, 4, rodata.0, rodata_addr, [rodata.1; 2], 0x1000);
        if self.has_data {
            let memory = bss.0 + bss.1 - data_addr;
            out.segment(1, 6, data.0, data_addr, [data.1, memory], 0x1000);
        }
        out.segment(0x6474_E551, 6, 0, 0, [0; 2], 16);

        out.pad_to(start - base);
        out.bytes.extend(self.text);
        out.pad_to(rodata.0);
        out.bytes.extend(*b"constants, 24 bytes long");
        if self.has_data {
            out.pad_to(data.0);
            out.bytes.extend(*b"data, twelve");
        }
        if self.symbols {
            assert!(
                self.has_data,
                "the section table here always has all sections"
            );
            out.pad_to(symtab.0);
            let text_size = self.text.len() as u64;
            out.symbol(0, 0, 0, 0, 0);
            // `objdump` starts afresh at every symbol, so none is inside an instruction.
            out.symbol(1, 2, 1, start, 1);
            out.symbol(8, 0x12, 1, start, text_size);
            out.symbol(15, 0x11, 2, rodata_addr, 8);
            out.symbol(21, 0x10, 4, bss.0 + bss.1, 0);
            out.symbol(31, 0x10, 0xFFF1, 99, 0);
            out.bytes.extend(strings);
            out.bytes.extend(names);
            out.pad_to(sections);
            out.section([0, 0, 0], [0; 3], [0, 0], [0, 0]);
            let text = [start, start - base, text_size];
            out.section([1, 1, 6], text, [0, 0], [16, 0]);
            out.section(
                [7, 1, 2],
                [rodata_addr, rodata.0, rodata.1],
                [0, 0],
                [16, 0],
            );
            out.section([15, 1, 3], [data_addr, data.0, data.1], [0, 0], [8, 0]);
            out.section([21, 8, 3], [bss.0, file_end, bss.1], [0, 0], [16, 0]);
            out.section(
                [26, 2, 0],
                [0, symtab.0, symtab.1],
                [6, 2],
                [8, symbol_size],
            );
            out.section([34, 3, 0], [0, strtab.0, strtab.1], [0, 0], [1, 0]);
            out.section([42, 3, 0], [0, shstrtab.0, shstrtab.1], [0, 0], [1, 0]);
        }
        Built {
            bytes: out.bytes,
            is_64,
            sections_at: sections as usize,
            symbols_at: symtab.0 as usize,
        }
    }
}

struct Writer {
    bytes: Vec<u8>,
    is_64: bool,
}

impl Writer {
    fn put(&mut self, size: usize, value: u64) {
        self.bytes.extend(&value.to_le_bytes()[..size]);
    }

    fn words(&mut self, values: &[u64]) {
        for &value in values {
            self.put(if self.is_64 { 8 } else { 4 }, value);
        }
    }

    fn pad_to(&mut self, offset: u64) {
        assert!(self.bytes.len() as u64 <= offset);
        self.bytes.resize(offset as usize, 0);
    }

    fn segment(
        &mut self,
        kind: u64,
        flags: u64,
        offset: u64,
        addr: u64,
        sizes: [u64; 2],
        align: u64,
    ) {
        self.put(4, kind);
        if self.is_64 {
            self.put(4, flags);
        }
        self.words(&[offset, addr, addr, sizes[0], sizes[1]]);
        if !self.is_64 {
            self.put(4, flags);
        }
        self.words(&[align]);
    }

    /// Name, type and flags; address, offset and size; link and info; alignment and
    /// entry size.
    fn section(&mut self, what: [u64; 3], place: [u64; 3], links: [u64; 2], sizes: [u64; 2]) {
        self.put(4, what[0]);
        self.put(4, what[1]);
        self.words(&[what[2]]);
        self.words(&place);
        self.put(4, links[0]);
        self.put(4, links[1]);
        self.words(&sizes);
    }

    fn symbol(&mut self, name: u64, info: u64, section: u64, value: u64, size: u64) {
        self.put(4, name);
        if !self.is_64 {
            self.words(&[value, size]);
        }
        self.put(1, info);
        self.put(1, 0);
        self.put(2, section);
        if self.is_64 {
            self.words(&[value, size]);
        }
    }
}

impl Built {
    /// Where a field is and how many bytes it has, from the tables of the ELF
    /// specification. `field` is its name there, with the index of its entry: `e_type`,
    /// `p0_flags`, `sh1_addr`, `st2_value`, or `byte40` for a byte of the file.
    fn place(&self, field: &str) -> (usize, usize) {
        type Rows<'a> = &'a [(&'a str, usize, usize, usize, usize)];
        // The name, then the offset and the size in ELF64, then in ELF32.
        const HEADER: Rows = &[
            ("type", 16, 2, 16, 2),
            ("machine", 18, 2, 18, 2),
            ("version", 20, 4, 20, 4),
            ("entry", 24, 8, 24, 4),
            ("phoff", 32, 8, 28, 4),
            ("shoff", 40, 8, 32, 4),
            ("flags", 48, 4, 36, 4),
            ("ehsize", 52, 2, 40, 2),
            ("phentsize", 54, 2, 42, 2),
            ("phnum", 56, 2, 44, 2),
            ("shentsize", 58, 2, 46, 2),
            ("shnum", 60, 2, 48, 2),
            ("shstrndx", 62, 2, 50, 2),
        ];
        const SEGMENT: Rows = &[
            ("type", 0, 4, 0, 4),
            ("flags", 4, 4, 24, 4),
            ("offset", 8, 8, 4, 4),
            ("vaddr", 16, 8, 8, 4),
            ("filesz", 32, 8, 16, 4),
            ("memsz", 40, 8, 20, 4),
            ("align", 48, 8, 28, 4),
        ];
        const SECTION: Rows = &[
            ("name", 0, 4, 0, 4),
            ("type", 4, 4, 4, 4),
            ("flags", 8, 8, 8, 4),
            ("addr", 16, 8, 12, 4),
            ("offset", 24, 8, 16, 4),
            ("size", 32, 8, 20, 4),
            ("link", 40, 4, 24, 4),
            ("info", 44, 4, 28, 4),
            ("addralign", 48, 8, 32, 4),
            ("entsize", 56, 8, 36, 4),
        ];
        const SYMBOL: Rows = &[
            ("name", 0, 4, 0, 4),
            ("info", 4, 1, 12, 1),
            ("shndx", 6, 2, 14, 2),
            ("value", 8, 8, 4, 4),
            ("size", 16, 8, 8, 4),
        ];
        if let Some(offset) = field.strip_prefix("byte") {
            return (offset.parse().unwrap(), 1);
        }
        let (entry, name) = field.split_once('_').unwrap();
        let table = entry.trim_end_matches(|c: char| c.is_ascii_digit());
        let index: usize = entry[table.len()..].parse().unwrap_or(0);
        let (rows, start, size) = match (table, self.is_64) {
            ("e", _) => (HEADER, 0, 0),
            ("p", true) => (SEGMENT, 64, 56),
            ("p", false) => (SEGMENT, 52, 32),
            ("sh", true) => (SECTION, self.sections_at, 64),
            ("sh", false) => (SECTION, self.sections_at, 40),
            ("st", true) => (SYMBOL, self.symbols_at, 24),
            ("st", false) => (SYMBOL, self.symbols_at, 16),
            _ => panic!("no field {field}"),
        };
        let row = rows.iter().find(|row| row.0 == name);
        let &(_, at_64, size_64, at_32, size_32) = row.unwrap_or_else(|| panic!("no {field}"));
        let (at, bytes) = if self.is_64 {
            (at_64, size_64)
        } else {
            (at_32, size_32)
        };
        (start + index * size + at, bytes)
    }

    fn get(&self, field: &str) -> u64 {
        let (at, size) = self.place(field);
        let bytes = &self.bytes[at..at + size];
        bytes.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))
    }

    pub fn set(&mut self, field: &str, value: u64) {
        let (at, size) = self.place(field);
        self.bytes[at..at + size].copy_from_slice(&value.to_le_bytes()[..size]);
    }
}

const CODE: [u8; 7] = [0x31, 0xC0, 0x40, 0xF7, 0xD8, 0xEB, 0xFC];

fn sample(is_64: bool, symbols: bool) -> Built {
    let text = &CODE;
    let has_data = true;
    Image {
        is_64,
        text,
        has_data,
        symbols,
    }
    .build()
}

/// What breaks a rule, as fields and how much is added to each, and a part of the
/// message it must give. `end` in place of a field cuts or lengthens the file.
type Break = (&'static [(&'static str, i64)], &'static str);

/// The rules of [`Elf::parse`].
const UNREADABLE: [Break; 32] = [
    (
        &[("end", -100_000)],
        "e_ident: 0x10 bytes at offset 0x0 go past the end",
    ),
    (&[("byte0", 1)], "the magic number is wrong"),
    (&[("byte3", 1)], "the magic number is wrong"),
    (&[("byte4", 2)], "is neither ELF32 nor ELF64"),
    (&[("byte5", 1)], "e_ident: the data encoding is 0x2"),
    (&[("byte6", 1)], "e_ident: the version is 0x2"),
    (&[("e_ehsize", 1)], "e_ehsize is"),
    (&[("e_phentsize", 8)], "e_phentsize is"),
    (&[("e_phoff", 0x10_0000)], "the program headers: "),
    (&[("e_phnum", 0x1000)], "the program headers: "),
    (&[("p1_offset", 0x10_0000)], "segment 1: "),
    (&[("p1_filesz", 0x10_0000)], "segment 1: "),
    (
        &[("p1_filesz", 1)],
        "segment 1: p_filesz 0x19 is more than p_memsz 0x18",
    ),
    (&[("e_shnum", -8)], "e_shoff with no sections is"),
    (&[("e_shentsize", -4)], "e_shentsize is"),
    (&[("e_shoff", 0x10_0000)], "the section headers: "),
    (&[("e_shnum", 1)], "the section headers: "),
    (&[("sh2_offset", 0x10_0000)], "section 2: "),
    (&[("sh2_size", 0x10_0000)], "section 2: "),
    (&[("sh0_type", 1)], "the type of section 0 is 0x1"),
    (
        &[("e_shstrndx", -6)],
        "e_shstrndx: section 1 is not a string table",
    ),
    (
        &[("e_shstrndx", 1)],
        "e_shstrndx: section 8 is not a string table",
    ),
    (&[("sh3_name", 1000)], "section 3: its name is past the end"),
    (&[("sh7_size", -1)], "section 7: its name has no end"),
    (&[("sh3_type", 1)], "two symbol tables"),
    (&[("sh5_entsize", 1)], ".symtab: sh_entsize is"),
    (
        &[("sh5_size", -1)],
        ".symtab: sh_size over its entry size is",
    ),
    (
        &[("sh5_link", -1)],
        ".symtab: sh_link: section 5 is not a string table",
    ),
    (&[("st2_name", 1000)], "symbol 2: its name is past the end"),
    (
        &[("st2_shndx", 7)],
        "symbol 2 `_start`: there is no section 8",
    ),
    (
        &[("sh5_info", 1)],
        ".symtab: sh_info is 3, and there are 2 local symbols",
    ),
    (
        &[("st4_info", -0x10)],
        ".symtab: sh_info is 2, and there are 2 local symbols",
    ),
];

/// The rules of ARCHITECTURE 9.2 and 9.3, broken in a file with symbols.
const BROKEN: [Break; 44] = [
    (&[("byte7", 3)], "e_ident: the OS ABI is 0x3"),
    (
        &[("byte15", 1)],
        "e_ident: its last eight bytes are not zero",
    ),
    (&[("e_type", 1)], "e_type is 0x3, not 0x2"),
    (&[("e_machine", 1)], "e_machine is"),
    (&[("e_version", 1)], "e_version is 0x2, not 0x1"),
    (&[("e_flags", 1)], "e_flags is 0x1, not 0x0"),
    (&[("p0_flags", 2)], "segment 0 is writable and executable"),
    (&[("p2_flags", 1)], "segment 2 is writable and executable"),
    (
        &[("p1_flags", 1)],
        "the segments are [\"LOAD RE\", \"LOAD RE\"",
    ),
    (&[("p2_flags", -2)], "the segments are"),
    (&[("p3_flags", 1)], "the segments are"),
    (&[("p3_type", 1)], "there is no PT_GNU_STACK"),
    (
        &[("p1_align", 0x1000)],
        "segment 1: p_align is 0x2000, not a page",
    ),
    (&[("p1_vaddr", 8)], "segment 1: p_offset"),
    (&[("p1_vaddr", 0x800)], "segment 1: p_offset"),
    (
        &[("p2_memsz", -0x4000)],
        "segment 2 goes past the end of the address space",
    ),
    (
        &[("p1_filesz", -24), ("p1_memsz", -24)],
        "segment 1 is empty",
    ),
    (
        &[("p1_memsz", 8)],
        "segment 1 is read-only and has memory with no bytes",
    ),
    (&[("p1_vaddr", -0x1000)], "are out of order or share a page"),
    (&[("p1_vaddr", 0x2000)], "are out of order or share a page"),
    (&[("p0_memsz", 0x1000)], "are out of order or share a page"),
    (&[("p1_filesz", -8)], "and the one before ends at"),
    (&[("p0_vaddr", 0x1000)], "not the headers at"),
    (
        &[("e_entry", -0x400)],
        "is not in the code of the executable segment",
    ),
    (
        &[("e_entry", 0x1000)],
        "is not in the code of the executable segment",
    ),
    (
        &[("e_entry", -16)],
        "is not in the code of the executable segment",
    ),
    (&[("e_entry", 7)], "is in no section of code"),
    (&[("sh1_name", 1)], "there is no .text"),
    (&[("sh1_addralign", -1)], ".text: "),
    (&[("sh3_addralign", 0xFF8)], ".data: "),
    (&[("sh2_offset", -16)], "overlap in the file"),
    (&[("sh4_addr", -16)], ".data and .bss overlap in memory"),
    (
        &[("sh4_addr", -16)],
        ".bss has no bytes, and starts before those of its segment end",
    ),
    (
        &[("sh3_flags", -2)],
        ".data is not loaded and lies among the segments",
    ),
    (&[("sh2_addr", 0x8000)], ".rodata at"),
    (&[("sh4_size", 1)], ".bss at"),
    (
        &[("sh2_flags", 1)],
        ".rodata has flags WA, in a segment with R",
    ),
    (
        &[("sh1_flags", -4)],
        ".text has flags A, in a segment with RE",
    ),
    (
        &[("sh3_size", 1)],
        ".data has bytes, and goes past those of its segment",
    ),
    (&[("sh2_offset", 8)], ".rodata: its offset"),
    (&[("st2_shndx", -1)], "`_start` is not defined"),
    (
        &[("st2_shndx", 0xFF00)],
        "`_start` is in the reserved section 0xff01",
    ),
    (&[("st1_value", -0x100)], "`helper` at"),
    (&[("st2_size", 1)], "`_start` at"),
];

/// The rules a file without sections can break. There the last field is not checked by
/// the reader, and the end of the file is known.
const BROKEN_PLAIN: [Break; 5] = [
    (&[("e_shentsize", 1)], "e_shentsize is"),
    (&[("e_shstrndx", 1)], "e_shstrndx is 1 with no sections"),
    (&[("end", 1)], "and its segments end at"),
    (&[("p2_flags", 1)], "segment 2 is writable and executable"),
    (
        &[("e_entry", -0x400)],
        "is not in the code of the executable segment",
    ),
];

fn broken(mut file: Built, changes: &[(&str, i64)]) -> Vec<u8> {
    for &(field, delta) in changes {
        if field == "end" {
            let size = file.bytes.len().saturating_add_signed(delta as isize);
            file.bytes.resize(size, 0);
        } else {
            file.set(field, file.get(field).wrapping_add_signed(delta));
        }
    }
    file.bytes
}

/// Every break gives its own message, in both classes.
fn reports_each(breaks: &[Break], symbols: bool) -> Result<(), String> {
    for is_64 in [false, true] {
        for (changes, message) in breaks {
            let bytes = broken(sample(is_64, symbols), changes);
            let errors = check_executable(&bytes).err().unwrap_or_default();
            if !errors.iter().any(|error| error.contains(message)) {
                return Err(format!(
                    "64-bit {is_64}, {changes:?}: no `{message}` in {errors:#?}"
                ));
            }
        }
    }
    Ok(())
}

fn accepts_good_files() {
    for is_64 in [false, true] {
        for (has_data, symbols) in [(false, false), (true, false), (true, true)] {
            let image = Image {
                is_64,
                text: &CODE,
                has_data,
                symbols,
            };
            let elf = check_executable(&image.build().bytes).unwrap();
            assert_eq!((elf.is_64, elf.header.entry), (is_64, image.start()));
            assert_eq!(elf.segments.len(), if has_data { 4 } else { 3 });
            let code = &elf.segments[0];
            assert_eq!((code.vaddr, code.offset), (image.base(), 0));
            assert_eq!(code.memory().end, image.start() + CODE.len() as u64);
            if symbols {
                let names: Vec<_> = elf.sections.iter().map(|s| s.name.as_str()).collect();
                let all = "|.text|.rodata|.data|.bss|.symtab|.strtab|.shstrtab";
                assert_eq!(names.join("|"), all);
                let names: Vec<_> = elf.symbols.iter().map(|s| s.name.as_str()).collect();
                assert_eq!(names.join("|"), "|helper|_start|table|__bss_end|limit");
                let start = &elf.symbols[2];
                assert_eq!((start.value, start.size), (image.start(), 7));
                assert_eq!(elf.section(".bss").unwrap().size, 40);
                assert_eq!(elf.code().count(), 1);
            }
        }
    }
}

fn names_are_utf8() {
    for is_64 in [false, true] {
        let mut file = sample(is_64, true);
        let names = file.get("sh7_offset") as usize;
        file.bytes[names + 2] = 0xFF;
        let error = Elf::parse(&file.bytes).unwrap_err();
        assert_eq!(error, "section 1: its name is not UTF-8");
    }
}

fn alignment_is_a_power_of_two() {
    for is_64 in [false, true] {
        let mut file = sample(is_64, true);
        // Every address is a multiple of itself.
        let start = file.get("sh1_addr");
        file.set("sh1_addralign", start);
        let errors = check_executable(&file.bytes).unwrap_err();
        assert_eq!(
            errors,
            [format!(".text: {start:#x} is not aligned to {start:#x}")]
        );
    }
}

/// No bytes make the reader panic, and no cut of a file is read as a whole one.
fn survives_anything() {
    let mut rng = rng_for("elf/damage");
    for is_64 in [false, true] {
        let good = sample(is_64, true);
        for size in 0..good.bytes.len() {
            assert!(
                Elf::parse(&good.bytes[..size]).is_err(),
                "cut to {size} bytes"
            );
        }
        for _ in 0..scaled(3_000) {
            let mut bytes = good.bytes.clone();
            for _ in 0..=rng.below(4) {
                let at = rng.below(bytes.len() as u64) as usize;
                bytes[at] = rng.edge_u64() as u8;
            }
            let _ = check_executable(&bytes);
            let _ = compare_loaded(&good.bytes, &bytes);
        }
    }
}

fn compares_loaded_bytes() {
    for is_64 in [false, true] {
        let (plain, full) = (sample(is_64, false), sample(is_64, true));
        compare_loaded(&plain.bytes, &full.bytes).unwrap();
        let changed = |field: &str| {
            let bytes = broken(full.clone(), &[(field, 1)]);
            compare_loaded(&plain.bytes, &bytes).unwrap_err()
        };
        let text = full.get("sh1_offset") as usize;
        assert_eq!(
            changed(&format!("byte{text}")),
            format!("offset {text:#x}: 0x31 without symbols, 0x32 with")
        );
        assert_eq!(changed("e_entry"), "the segments or the entry differ");
        assert_eq!(changed("p2_memsz"), "the segments or the entry differ");
        assert!(changed("e_flags").starts_with("offset "));
        assert!(changed("byte7").starts_with("offset 0x7: "));
    }
}

/// `readelf` reads the files built here as the reader does, and one that differs is
/// told apart.
fn agrees_on_built_files() -> Result<(), String> {
    let dir = TempDir::new("elf");
    for is_64 in [false, true] {
        for symbols in [false, true] {
            let file = sample(is_64, symbols);
            let path = dir.join("built");
            fs::write(&path, &file.bytes).unwrap();
            let elf = Elf::parse(&file.bytes)?;
            compare_readelf(&path, &elf)?;
            let fields = ["e_entry", "p1_filesz", "p1_align", "sh2_size", "st2_value"];
            for field in &fields[..if symbols { 5 } else { 3 }] {
                let mut other = file.clone();
                other.set(field, other.get(field) - 1);
                let other = Elf::parse(&other.bytes)?;
                if tool("readelf").is_some() && compare_readelf(&path, &other).is_ok() {
                    return Err(format!("no difference seen in {field}"));
                }
            }
        }
    }
    Ok(())
}

fn agrees_on(path: &str) -> Result<(), String> {
    let bytes = fs::read(path).map_err(|error| error.to_string())?;
    compare_readelf(Path::new(path), &Elf::parse(&bytes)?)
}

pub fn register(h: &mut Harness) {
    h.case("elf/good_files", accepts_good_files);
    h.case("elf/unreadable", || reports_each(&UNREADABLE, true));
    h.case("elf/broken", || reports_each(&BROKEN, true));
    h.case("elf/broken_without_sections", || {
        reports_each(&BROKEN_PLAIN, false)
    });
    h.case("elf/names_are_utf8", names_are_utf8);
    h.case("elf/alignment", alignment_is_a_power_of_two);
    h.case("elf/survives_anything", survives_anything);
    h.case("elf/loaded_bytes", compares_loaded_bytes);
    h.case("elf/readelf/built", agrees_on_built_files);
    for path in PROGRAMS {
        if Path::new(path).exists() {
            h.case(format!("elf/readelf{path}"), move || agrees_on(path));
        } else {
            skip_oracle(path, 1, "not found");
        }
    }
}
