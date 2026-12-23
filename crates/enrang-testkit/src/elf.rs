//! A strict reader of ELF files, written from the ELF specification, and the rules
//! of ARCHITECTURE 9.2 and 9.3 for the executables the compiler writes.
//!
//! [`Elf::parse`] takes any little-endian ELF32 or ELF64 whose structure is sound,
//! so that `readelf` can be asked about the same file. [`check_executable`] then
//! accepts only what the architecture document states.

use std::fmt::Write;
use std::ops::Range;
use std::path::Path;

use crate::decode::Mode;
use crate::skip::{skip_oracle, tool};

pub const PT_LOAD: u32 = 1;
pub const PT_GNU_STACK: u32 = 0x6474_E551;
pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

pub const SHT_NULL: u32 = 0;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_NOBITS: u32 = 8;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;

const SHN_UNDEF: u16 = 0;
const SHN_ABS: u16 = 0xFFF1;
const SHN_COMMON: u16 = 0xFFF2;
const PAGE: u64 = 0x1000;

/// The file header. The names are those of the specification, without `e_`.
#[derive(Clone, Eq, PartialEq, Debug, Default)]
pub struct Header {
    pub ident: [u8; 16],
    pub kind: u16,
    pub machine: u16,
    pub version: u32,
    pub entry: u64,
    pub phoff: u64,
    pub shoff: u64,
    pub flags: u32,
    pub ehsize: u16,
    pub phentsize: u16,
    pub phnum: u16,
    pub shentsize: u16,
    pub shnum: u16,
    pub shstrndx: u16,
}

/// A program header, without `p_`.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Segment {
    pub kind: u32,
    pub flags: u32,
    pub offset: u64,
    pub vaddr: u64,
    pub paddr: u64,
    pub filesz: u64,
    pub memsz: u64,
    pub align: u64,
}

impl Segment {
    /// The addresses it takes up.
    pub fn memory(&self) -> Range<u64> {
        self.vaddr..self.vaddr.saturating_add(self.memsz)
    }

    /// The part of the file it maps.
    pub fn file(&self) -> Range<u64> {
        self.offset..self.offset + self.filesz
    }
}

/// A section header, without `sh_`, and its name.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Section {
    pub name: String,
    pub kind: u32,
    pub flags: u64,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub link: u32,
    pub info: u32,
    pub align: u64,
    pub entsize: u64,
}

impl Section {
    pub fn memory(&self) -> Range<u64> {
        self.addr..self.addr.saturating_add(self.size)
    }

    /// The part of the file it takes up, which is none for `.bss`.
    pub fn file(&self) -> Range<u64> {
        let size = if self.kind == SHT_NOBITS {
            0
        } else {
            self.size
        };
        self.offset..self.offset + size
    }

    pub fn is(&self, flag: u64) -> bool {
        self.flags & flag != 0
    }
}

/// An entry of `.symtab`, without `st_`, and its name.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Symbol {
    pub name: String,
    pub value: u64,
    pub size: u64,
    pub info: u8,
    pub other: u8,
    pub shndx: u16,
}

/// What an ELF file says about itself.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Elf {
    pub is_64: bool,
    pub header: Header,
    pub segments: Vec<Segment>,
    pub sections: Vec<Section>,
    /// The entries of `.symtab`, with the null one that starts it.
    pub symbols: Vec<Symbol>,
}

/// Reads little-endian fields one after another. Addresses, offsets and sizes are
/// the fields that differ between the two classes.
struct Fields<'a> {
    bytes: &'a [u8],
    is_64: bool,
}

impl Fields<'_> {
    fn number(&mut self, size: usize) -> u64 {
        let (field, rest) = self.bytes.split_at(size);
        self.bytes = rest;
        field.iter().rev().fold(0, |n, &b| n << 8 | u64::from(b))
    }

    fn u8(&mut self) -> u8 {
        self.number(1) as u8
    }

    fn u16(&mut self) -> u16 {
        self.number(2) as u16
    }

    fn u32(&mut self) -> u32 {
        self.number(4) as u32
    }

    fn word(&mut self) -> u64 {
        self.number(if self.is_64 { 8 } else { 4 })
    }
}

/// `count` entries of `size` bytes at `offset`, or why they are not there.
fn entries<'a>(
    bytes: &'a [u8],
    what: &str,
    offset: u64,
    count: u64,
    size: u64,
) -> Result<std::slice::ChunksExact<'a, u8>, String> {
    let range = part(bytes, what, offset, count * size)?;
    Ok(range.chunks_exact(size as usize))
}

fn part<'a>(bytes: &'a [u8], what: &str, offset: u64, size: u64) -> Result<&'a [u8], String> {
    offset
        .checked_add(size)
        .filter(|&end| end <= bytes.len() as u64)
        .map(|end| &bytes[offset as usize..end as usize])
        .ok_or_else(|| {
            format!(
                "{what}: {size:#x} bytes at offset {offset:#x} go past the end of the file, {:#x}",
                bytes.len()
            )
        })
}

/// The string at `offset` of a string table.
fn string(table: &[u8], what: &str, offset: u32) -> Result<String, String> {
    let tail = table
        .get(offset as usize..)
        .ok_or_else(|| format!("{what}: its name is past the end of the string table"))?;
    let end = tail
        .iter()
        .position(|&byte| byte == 0)
        .ok_or_else(|| format!("{what}: its name has no end"))?;
    String::from_utf8(tail[..end].to_vec()).map_err(|_| format!("{what}: its name is not UTF-8"))
}

fn expect(what: &str, found: impl Into<u64>, wanted: impl Into<u64>) -> Result<(), String> {
    let (found, wanted) = (found.into(), wanted.into());
    if found == wanted {
        return Ok(());
    }
    Err(format!("{what} is {found:#x}, not {wanted:#x}"))
}

impl Elf {
    /// Reads the headers, the names and the symbols. The error is the first thing
    /// that is not where the file says it is, or not what the specification allows.
    pub fn parse(bytes: &[u8]) -> Result<Elf, String> {
        let ident: [u8; 16] = part(bytes, "e_ident", 0, 16)?.try_into().unwrap();
        if ident[..4] != *b"\x7FELF" {
            return Err("not an ELF file: the magic number is wrong".to_owned());
        }
        let is_64 = match ident[4] {
            1 => false,
            2 => true,
            other => return Err(format!("e_ident: class {other} is neither ELF32 nor ELF64")),
        };
        expect("e_ident: the data encoding", ident[5], 1u8)?;
        expect("e_ident: the version", ident[6], 1u8)?;

        let ehsize = if is_64 { 64 } else { 52 };
        let mut f = Fields {
            bytes: &part(bytes, "the file header", 0, ehsize)?[16..],
            is_64,
        };
        let header = Header {
            ident,
            kind: f.u16(),
            machine: f.u16(),
            version: f.u32(),
            entry: f.word(),
            phoff: f.word(),
            shoff: f.word(),
            flags: f.u32(),
            ehsize: f.u16(),
            phentsize: f.u16(),
            phnum: f.u16(),
            shentsize: f.u16(),
            shnum: f.u16(),
            shstrndx: f.u16(),
        };
        expect("e_ehsize", header.ehsize, ehsize)?;

        let mut elf = Elf {
            is_64,
            header,
            segments: Vec::new(),
            sections: Vec::new(),
            symbols: Vec::new(),
        };
        elf.read_segments(bytes)?;
        elf.read_sections(bytes)?;
        elf.read_symbols(bytes)?;
        Ok(elf)
    }

    fn read_segments(&mut self, bytes: &[u8]) -> Result<(), String> {
        let (is_64, header) = (self.is_64, &self.header);
        if header.phnum == 0 {
            return Ok(());
        }
        let size = if is_64 { 56u16 } else { 32 };
        expect("e_phentsize", header.phentsize, size)?;
        let table = entries(
            bytes,
            "the program headers",
            header.phoff,
            header.phnum.into(),
            size.into(),
        )?;
        for (index, bytes_of) in table.enumerate() {
            let mut f = Fields {
                bytes: bytes_of,
                is_64,
            };
            let kind = f.u32();
            // The one field whose place differs between the classes.
            let early_flags = if is_64 { f.u32() } else { 0 };
            let [offset, vaddr, paddr, filesz, memsz] = std::array::from_fn(|_| f.word());
            let flags = if is_64 { early_flags } else { f.u32() };
            let align = f.word();
            part(bytes, &format!("segment {index}"), offset, filesz)?;
            if kind == PT_LOAD && filesz > memsz {
                return Err(format!(
                    "segment {index}: p_filesz {filesz:#x} is more than p_memsz {memsz:#x}"
                ));
            }
            self.segments.push(Segment {
                kind,
                flags,
                offset,
                vaddr,
                paddr,
                filesz,
                memsz,
                align,
            });
        }
        Ok(())
    }

    fn read_sections(&mut self, bytes: &[u8]) -> Result<(), String> {
        let (is_64, header) = (self.is_64, &self.header);
        if header.shnum == 0 {
            return expect("e_shoff with no sections", header.shoff, 0u8);
        }
        let size = if is_64 { 64u16 } else { 40 };
        expect("e_shentsize", header.shentsize, size)?;
        let table = entries(
            bytes,
            "the section headers",
            header.shoff,
            header.shnum.into(),
            size.into(),
        )?;
        let mut names = Vec::new();
        for (index, bytes_of) in table.enumerate() {
            let mut f = Fields {
                bytes: bytes_of,
                is_64,
            };
            names.push(f.u32());
            let section = Section {
                name: String::new(),
                kind: f.u32(),
                flags: f.word(),
                addr: f.word(),
                offset: f.word(),
                size: f.word(),
                link: f.u32(),
                info: f.u32(),
                align: f.word(),
                entsize: f.word(),
            };
            if section.kind != SHT_NOBITS {
                let what = format!("section {index}");
                part(bytes, &what, section.offset, section.size)?;
            }
            self.sections.push(section);
        }
        expect("the type of section 0", self.sections[0].kind, SHT_NULL)?;
        let strings = self.string_table(bytes, "e_shstrndx", header.shstrndx.into())?;
        for (index, name) in names.into_iter().enumerate() {
            self.sections[index].name = string(strings, &format!("section {index}"), name)?;
        }
        Ok(())
    }

    fn string_table<'a>(
        &self,
        bytes: &'a [u8],
        what: &str,
        index: u32,
    ) -> Result<&'a [u8], String> {
        match self.sections.get(index as usize) {
            Some(section) if section.kind == SHT_STRTAB => {
                part(bytes, what, section.offset, section.size)
            }
            _ => Err(format!("{what}: section {index} is not a string table")),
        }
    }

    fn read_symbols(&mut self, bytes: &[u8]) -> Result<(), String> {
        let is_64 = self.is_64;
        let mut tables = self.sections.iter().filter(|s| s.kind == SHT_SYMTAB);
        let Some(table) = tables.next() else {
            return Ok(());
        };
        if tables.next().is_some() {
            return Err("two symbol tables".to_owned());
        }
        let size = if is_64 { 24u64 } else { 16 };
        expect(".symtab: sh_entsize", table.entsize, size)?;
        expect(
            ".symtab: sh_size over its entry size",
            table.size % size,
            0u8,
        )?;
        let strings = self.string_table(bytes, ".symtab: sh_link", table.link)?;
        let count = table.size / size;
        let mut symbols = Vec::new();
        for (index, bytes_of) in entries(bytes, ".symtab", table.offset, count, size)?.enumerate() {
            let mut f = Fields {
                bytes: bytes_of,
                is_64,
            };
            let name = string(strings, &format!("symbol {index}"), f.u32())?;
            let (value, size, info, other, shndx);
            if is_64 {
                (info, other, shndx) = (f.u8(), f.u8(), f.u16());
                (value, size) = (f.word(), f.word());
            } else {
                (value, size) = (f.word(), f.word());
                (info, other, shndx) = (f.u8(), f.u8(), f.u16());
            }
            if shndx < 0xFF00 && usize::from(shndx) >= self.sections.len() {
                return Err(format!(
                    "symbol {index} `{name}`: there is no section {shndx}"
                ));
            }
            symbols.push(Symbol {
                name,
                value,
                size,
                info,
                other,
                shndx,
            });
        }
        let locals = symbols.iter().take_while(|s| s.info >> 4 == 0).count();
        let global_first = symbols[locals..].iter().any(|s| s.info >> 4 == 0);
        if global_first || locals as u64 != u64::from(table.info) {
            return Err(format!(
                ".symtab: sh_info is {}, and there are {locals} local symbols before the first \
                 other",
                table.info
            ));
        }
        self.symbols = symbols;
        Ok(())
    }

    /// The mode its code runs in.
    pub fn mode(&self) -> Mode {
        if self.is_64 {
            Mode::Bits64
        } else {
            Mode::Bits32
        }
    }

    pub fn section(&self, name: &str) -> Option<&Section> {
        self.sections.iter().find(|section| section.name == name)
    }

    /// The sections that hold code.
    pub fn code(&self) -> impl Iterator<Item = &Section> {
        let code = |s: &&Section| s.is(SHF_EXECINSTR) && s.kind != SHT_NOBITS;
        self.sections.iter().filter(code)
    }

    /// The segments that are mapped.
    pub fn loaded(&self) -> impl Iterator<Item = &Segment> {
        self.segments.iter().filter(|s| s.kind == PT_LOAD)
    }
}

/// Reads an executable and checks it against ARCHITECTURE 9.2 for ELF64 or 9.3 for
/// ELF32. The error lists every rule it breaks.
pub fn check_executable(bytes: &[u8]) -> Result<Elf, Vec<String>> {
    let elf = Elf::parse(bytes).map_err(|error| vec![error])?;
    let mut broken = Vec::new();
    check_header(&elf, &mut broken);
    check_segments(&elf, bytes.len() as u64, &mut broken);
    check_sections(&elf, &mut broken);
    check_symbols(&elf, &mut broken);
    if broken.is_empty() {
        Ok(elf)
    } else {
        Err(broken)
    }
}

fn check_header(elf: &Elf, broken: &mut Vec<String>) {
    let h = &elf.header;
    let machine = if elf.is_64 { 0x3E } else { 3 };
    let fixed: [(&str, u64, u64); 7] = [
        ("e_ident: the OS ABI", h.ident[7].into(), 0),
        ("e_type", h.kind.into(), 2),
        ("e_machine", h.machine.into(), machine),
        ("e_version", h.version.into(), 1),
        ("e_phoff", h.phoff, h.ehsize.into()),
        ("e_flags", h.flags.into(), 0),
        // Written whether or not there are sections.
        (
            "e_shentsize",
            h.shentsize.into(),
            if elf.is_64 { 64 } else { 40 },
        ),
    ];
    broken.extend(
        fixed
            .iter()
            .filter_map(|&(what, found, wanted)| expect(what, found, wanted).err()),
    );
    if h.ident[8..] != [0; 8] {
        broken.push("e_ident: its last eight bytes are not zero".to_owned());
    }
    if h.shnum == 0 && h.shstrndx != 0 {
        broken.push(format!("e_shstrndx is {} with no sections", h.shstrndx));
    }
}

fn check_segments(elf: &Elf, file_size: u64, broken: &mut Vec<String>) {
    let mut say = |text: String| broken.push(text);
    let shape: Vec<_> = elf.segments.iter().map(|s| (s.kind, s.flags)).collect();
    let (code, constants) = ((PT_LOAD, PF_R | PF_X), (PT_LOAD, PF_R));
    let (data, stack) = ((PT_LOAD, PF_R | PF_W), (PT_GNU_STACK, PF_R | PF_W));
    if shape != [code, constants, data, stack] && shape != [code, constants, stack] {
        let found: Vec<_> = shape
            .iter()
            .map(|&(kind, flags)| format!("{} {}", segment_kind(kind), segment_flags(flags)))
            .collect();
        say(format!(
            "the segments are {found:?}, not LOAD R E, LOAD R, LOAD RW unless empty, GNU_STACK RW"
        ));
    }
    if !elf.segments.iter().any(|s| s.kind == PT_GNU_STACK) {
        say("there is no PT_GNU_STACK, so the stack may be executable".to_owned());
    }

    for (index, s) in elf.segments.iter().enumerate() {
        if s.flags & (PF_W | PF_X) == PF_W | PF_X {
            say(format!("segment {index} is writable and executable"));
        }
        if s.kind != PT_LOAD {
            continue;
        }
        if s.align != PAGE {
            say(format!(
                "segment {index}: p_align is {:#x}, not a page",
                s.align
            ));
        }
        if s.offset % PAGE != s.vaddr % PAGE {
            say(format!(
                "segment {index}: p_offset {:#x} and p_vaddr {:#x} differ modulo the page",
                s.offset, s.vaddr
            ));
        }
        if s.vaddr
            .checked_add(s.memsz)
            .is_none_or(|end| !elf.is_64 && end > 1 << 32)
        {
            say(format!(
                "segment {index} goes past the end of the address space"
            ));
        }
        if s.memsz == 0 {
            say(format!("segment {index} is empty and should be left out"));
        }
        if s.memsz != s.filesz && s.flags & PF_W == 0 {
            say(format!(
                "segment {index} is read-only and has memory with no bytes"
            ));
        }
    }

    let loaded: Vec<&Segment> = elf.loaded().collect();
    for pair in loaded.windows(2) {
        let (before, after) = (pair[0], pair[1]);
        // Whole pages, since the second mapping would replace a page they shared.
        let end = before.memory().end.div_ceil(PAGE);
        if after.vaddr / PAGE < end {
            say(format!(
                "the segments at {:#x} and {:#x} are out of order or share a page",
                before.vaddr, after.vaddr
            ));
        }
        // The next segment may start at the alignment of its first section, and no
        // further. A file with no sections does not say what that is.
        let first = elf
            .sections
            .iter()
            .find(|s| s.is(SHF_ALLOC) && s.addr == after.vaddr);
        let room = first.map_or(64, |section| section.align.max(1));
        let end = before.file().end;
        if after.offset < end || after.offset - end >= room {
            say(format!(
                "the segment at {:#x} starts at offset {:#x}, and the one before ends at {end:#x}",
                after.vaddr, after.offset
            ));
        }
    }

    let table = u64::from(elf.header.phnum) * u64::from(elf.header.phentsize);
    let headers = elf.header.phoff.saturating_add(table);
    if let Some(first) = loaded.first() {
        let base = if elf.is_64 { 0x40_0000 } else { 0x0804_8000 };
        if first.vaddr != base || first.offset != 0 || first.filesz < headers {
            say(format!(
                "the first segment maps offset {:#x} at {:#x}, not the headers at {base:#x}",
                first.offset, first.vaddr
            ));
        }
        let code = first.vaddr.saturating_add(headers)..first.vaddr.saturating_add(first.filesz);
        if first.flags & PF_X == 0 || !code.contains(&elf.header.entry) {
            say(format!(
                "the entry {:#x} is not in the code of the executable segment, {code:#x?}",
                elf.header.entry
            ));
        }
    }
    let end = loaded.iter().map(|s| s.file().end).max().unwrap_or(0);
    if elf.sections.is_empty() && end != file_size {
        say(format!(
            "the file has {file_size:#x} bytes, and its segments end at {end:#x}"
        ));
    }
}

fn check_sections(elf: &Elf, broken: &mut Vec<String>) {
    let mut say = |text: String| broken.push(text);
    if elf.sections.is_empty() {
        return;
    }
    for name in [".text", ".symtab", ".strtab", ".shstrtab"] {
        if elf.section(name).is_none() {
            say(format!("there is no {name}"));
        }
    }
    let image_end = elf.loaded().map(|s| s.file().end).max().unwrap_or(0);
    for (index, s) in elf.sections.iter().enumerate().skip(1) {
        let name = &s.name;
        if s.align > 1 && (!s.align.is_power_of_two() || s.addr % s.align != 0) {
            say(format!(
                "{name}: {:#x} is not aligned to {:#x}",
                s.addr, s.align
            ));
        }
        for other in &elf.sections[index + 1..] {
            if overlap(&s.file(), &other.file()) {
                say(format!("{name} and {} overlap in the file", other.name));
            }
            if s.is(SHF_ALLOC) && other.is(SHF_ALLOC) && overlap(&s.memory(), &other.memory()) {
                say(format!("{name} and {} overlap in memory", other.name));
            }
        }
        if !s.is(SHF_ALLOC) {
            if s.file().start < image_end {
                say(format!("{name} is not loaded and lies among the segments"));
            }
            continue;
        }
        let holds = |p: &&Segment| p.vaddr <= s.addr && s.memory().end <= p.memory().end;
        let Some(segment) = elf.loaded().find(holds) else {
            say(format!("{name} at {:#x} is in no segment", s.addr));
            continue;
        };
        let write = s.is(SHF_WRITE) == (segment.flags & PF_W != 0);
        if !write || s.is(SHF_EXECINSTR) != (segment.flags & PF_X != 0) {
            say(format!(
                "{name} has flags {}, in a segment with {}",
                section_flags(s.flags),
                segment_flags(segment.flags)
            ));
        }
        let bytes_end = segment.vaddr.saturating_add(segment.filesz);
        if s.kind == SHT_NOBITS {
            if s.addr < bytes_end {
                say(format!(
                    "{name} has no bytes, and starts before those of its segment end"
                ));
            }
        } else if s.memory().end > bytes_end {
            say(format!(
                "{name} has bytes, and goes past those of its segment"
            ));
        } else if s.offset.wrapping_sub(segment.offset) != s.addr - segment.vaddr {
            say(format!(
                "{name}: its offset {:#x} is not where {:#x} is mapped",
                s.offset, s.addr
            ));
        }
    }
    if !elf.code().any(|s| s.memory().contains(&elf.header.entry)) {
        say(format!(
            "the entry {:#x} is in no section of code",
            elf.header.entry
        ));
    }
}

fn check_symbols(elf: &Elf, broken: &mut Vec<String>) {
    for symbol in elf.symbols.iter().skip(1) {
        let (name, start) = (&symbol.name, symbol.value);
        let end = start.saturating_add(symbol.size);
        let section = match symbol.shndx {
            SHN_ABS => continue,
            SHN_UNDEF | SHN_COMMON => {
                broken.push(format!("`{name}` is not defined"));
                continue;
            }
            index => elf.sections.get(usize::from(index)),
        };
        let Some(section) = section else {
            broken.push(format!(
                "`{name}` is in the reserved section {:#x}",
                symbol.shndx
            ));
            continue;
        };
        // An end marker such as `__bss_end` is one past the last byte.
        if start < section.addr || end > section.memory().end {
            broken.push(format!(
                "`{name}` at {start:#x}..{end:#x} is outside its section {}",
                section.name
            ));
        }
    }
}

fn overlap(a: &Range<u64>, b: &Range<u64>) -> bool {
    a.start.max(b.start) < a.end.min(b.end)
}

/// Whether the build with `--symbols` loads the same bytes as the one without
/// (TESTING 15.4 item 3), so that auditing one is auditing the other. The three
/// fields of the file header that name the section table are the only difference
/// allowed. The error names the first other one.
pub fn compare_loaded(plain: &[u8], with_symbols: &[u8]) -> Result<(), String> {
    let (a, b) = (Elf::parse(plain)?, Elf::parse(with_symbols)?);
    if a.segments != b.segments || a.header.entry != b.header.entry {
        return Err("the segments or the entry differ".to_owned());
    }
    let (shoff, shnum) = if a.is_64 {
        (40..48, 60..64)
    } else {
        (32..36, 48..52)
    };
    for segment in a.loaded() {
        for at in segment.file() {
            let at = at as usize;
            if plain[at] != with_symbols[at] && !shoff.contains(&at) && !shnum.contains(&at) {
                return Err(format!(
                    "offset {at:#x}: {:#04x} without symbols, {:#04x} with",
                    plain[at], with_symbols[at]
                ));
            }
        }
    }
    Ok(())
}

/// Compares what [`Elf::parse`] read with what `readelf -hlSsW` prints for the same
/// file. With no `readelf` it notes one skipped oracle test and passes.
pub fn compare_readelf(path: &Path, elf: &Elf) -> Result<(), String> {
    let Some(readelf) = tool("readelf") else {
        skip_oracle("readelf", 1, "not found");
        return Ok(());
    };
    let output = readelf
        .command()
        .arg("-hlSsW")
        .arg(path)
        .env("LC_ALL", "C")
        .output()
        .map_err(|error| format!("cannot run readelf: {error}"))?;
    let warnings = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() || !warnings.trim().is_empty() {
        return Err(format!("readelf {}: {warnings}", path.display()));
    }
    let theirs = readelf_facts(&String::from_utf8_lossy(&output.stdout));
    let ours = our_facts(elf);
    let mut differences = String::new();
    for index in 0..ours.len().max(theirs.len()) {
        let (a, b) = (ours.get(index), theirs.get(index));
        if a != b {
            let _ = writeln!(differences, "  read {a:?}, readelf {b:?}");
        }
    }
    if differences.is_empty() {
        return Ok(());
    }
    Err(format!(
        "{} differs from readelf:\n{differences}",
        path.display()
    ))
}

/// The facts of a `readelf` listing: a line each, with no spaces, since the columns
/// of the flags have spaces of their own.
fn readelf_facts(listing: &str) -> Vec<String> {
    let mut facts = Vec::new();
    let mut table = "";
    for line in listing.lines() {
        let squeezed: String = line.split_whitespace().collect();
        if !line.starts_with(' ') {
            table = match line {
                "ELF Header:" => "header",
                "Section Headers:" => "sections",
                "Program Headers:" => "segments",
                _ if line.starts_with("Symbol table '.symtab'") => "symbols",
                _ => "",
            };
            continue;
        }
        let wanted = match table {
            "header" => true,
            "sections" => squeezed.starts_with('[') && !squeezed.starts_with("[Nr]"),
            "segments" => line.contains(" 0x"),
            "symbols" => !squeezed.starts_with("Num:"),
            _ => false,
        };
        if wanted {
            // Notes such as `(bytes into file)` and `(Position-Independent ...)`.
            let fact = squeezed.split('(').next().unwrap_or("");
            facts.push(fact.to_owned());
        }
    }
    facts
}

/// The same facts from the reader, in the order `readelf` prints them.
fn our_facts(elf: &Elf) -> Vec<String> {
    let h = &elf.header;
    let digits = if elf.is_64 { 16 } else { 8 };
    let magic: String = h.ident.iter().map(|byte| format!("{byte:02x}")).collect();
    let kind = match h.kind {
        1 => "REL",
        2 => "EXEC",
        3 => "DYN",
        _ => "other",
    };
    let machine = match h.machine {
        0x3E => "AdvancedMicroDevicesX86-64",
        3 => "Intel80386",
        _ => "other",
    };
    let abi = match h.ident[7] {
        0 => "UNIX-SystemV",
        3 => "UNIX-GNU",
        _ => "other",
    };
    let mut facts = vec![
        format!("Magic:{magic}"),
        format!("Class:ELF{}", if elf.is_64 { 64 } else { 32 }),
        "Data:2'scomplement,littleendian".to_owned(),
        "Version:1".to_owned(),
        format!("OS/ABI:{abi}"),
        format!("ABIVersion:{}", h.ident[8]),
        format!("Type:{kind}"),
        format!("Machine:{machine}"),
        format!("Version:{:#x}", h.version),
        format!("Entrypointaddress:{:#x}", h.entry),
        format!("Startofprogramheaders:{}", h.phoff),
        format!("Startofsectionheaders:{}", h.shoff),
        format!("Flags:{:#x}", h.flags),
        format!("Sizeofthisheader:{}", h.ehsize),
        format!("Sizeofprogramheaders:{}", h.phentsize),
        format!("Numberofprogramheaders:{}", h.phnum),
        format!("Sizeofsectionheaders:{}", h.shentsize),
        format!("Numberofsectionheaders:{}", h.shnum),
        format!("Sectionheaderstringtableindex:{}", h.shstrndx),
    ];
    for (index, s) in elf.sections.iter().enumerate() {
        facts.push(format!(
            "[{index}]{}{}{:0digits$x}{:06x}{:06x}{:02x}{}{}{}{}",
            s.name,
            section_kind(s.kind),
            s.addr,
            s.offset,
            s.size,
            s.entsize,
            section_flags(s.flags),
            s.link,
            s.info,
            s.align
        ));
    }
    let sizes = if elf.is_64 { 6 } else { 5 };
    for s in &elf.segments {
        facts.push(format!(
            "{}0x{:06x}0x{:0digits$x}0x{:0digits$x}0x{:0sizes$x}0x{:0sizes$x}{}{:#x}",
            segment_kind(s.kind),
            s.offset,
            s.vaddr,
            s.paddr,
            s.filesz,
            s.memsz,
            segment_flags(s.flags),
            s.align
        ));
    }
    for (index, s) in elf.symbols.iter().enumerate() {
        let size = match s.size {
            0..=99_999 => s.size.to_string(),
            large => format!("{large:#x}"),
        };
        let place = match s.shndx {
            SHN_UNDEF => "UND".to_owned(),
            SHN_ABS => "ABS".to_owned(),
            SHN_COMMON => "COM".to_owned(),
            index => index.to_string(),
        };
        // A section symbol has no name of its own and is shown with the section's.
        let name = match (s.info & 15, elf.sections.get(usize::from(s.shndx))) {
            (3, Some(section)) if s.name.is_empty() => &section.name,
            _ => &s.name,
        };
        let name: String = name.split_whitespace().collect();
        let kind = [
            "NOTYPE", "OBJECT", "FUNC", "SECTION", "FILE", "COMMON", "TLS",
        ];
        let binding = ["LOCAL", "GLOBAL", "WEAK"];
        let visibility = ["DEFAULT", "INTERNAL", "HIDDEN", "PROTECTED"];
        let fact = format!(
            "{index}:{:0digits$x}{size}{}{}{}{place}{name}",
            s.value,
            kind.get(usize::from(s.info & 15)).unwrap_or(&"other"),
            binding.get(usize::from(s.info >> 4)).unwrap_or(&"other"),
            visibility[usize::from(s.other & 3)],
        );
        facts.push(fact.split('(').next().unwrap_or("").to_owned());
    }
    facts
}

fn segment_kind(kind: u32) -> String {
    let name = match kind {
        1 => "LOAD",
        2 => "DYNAMIC",
        3 => "INTERP",
        4 => "NOTE",
        6 => "PHDR",
        7 => "TLS",
        0x6474_E550 => "GNU_EH_FRAME",
        0x6474_E551 => "GNU_STACK",
        0x6474_E552 => "GNU_RELRO",
        0x6474_E553 => "GNU_PROPERTY",
        other => return format!("type {other:#x}"),
    };
    name.to_owned()
}

fn segment_flags(flags: u32) -> String {
    letters(flags.into(), &[(4, 'R'), (2, 'W'), (1, 'E')])
}

fn section_kind(kind: u32) -> String {
    let name = match kind {
        0 => "NULL",
        1 => "PROGBITS",
        2 => "SYMTAB",
        3 => "STRTAB",
        4 => "RELA",
        5 => "HASH",
        6 => "DYNAMIC",
        7 => "NOTE",
        8 => "NOBITS",
        9 => "REL",
        11 => "DYNSYM",
        14 => "INIT_ARRAY",
        15 => "FINI_ARRAY",
        19 => "RELR",
        0x6FFF_FFF6 => "GNU_HASH",
        0x6FFF_FFFD => "VERDEF",
        0x6FFF_FFFE => "VERNEED",
        0x6FFF_FFFF => "VERSYM",
        other => return format!("type {other:#x}"),
    };
    name.to_owned()
}

fn section_flags(flags: u64) -> String {
    let names = [
        (1, 'W'),
        (2, 'A'),
        (4, 'X'),
        (0x10, 'M'),
        (0x20, 'S'),
        (0x40, 'I'),
        (0x80, 'L'),
        (0x100, 'O'),
        (0x200, 'G'),
        (0x400, 'T'),
        (0x800, 'C'),
        (0x20_0000, 'R'),
        (0x8000_0000, 'E'),
    ];
    letters(flags, &names)
}

fn letters(flags: u64, names: &[(u64, char)]) -> String {
    let set = names.iter().filter(|(bit, _)| flags & bit != 0);
    set.map(|&(_, letter)| letter).collect()
}
