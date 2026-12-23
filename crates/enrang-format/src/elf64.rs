//! Static ELF64 executables (ARCHITECTURE 9.2).

use enrang_link::{LinkedImage, Section};

const EHDR: u64 = 64;
const PHDR: u64 = 56;
const SHDR: u64 = 64;
const SYM: u64 = 24;

/// Little-endian fields, one after the other.
#[derive(Default)]
struct Out(Vec<u8>);

impl Out {
    fn u16(&mut self, v: u16) {
        self.0.extend(v.to_le_bytes());
    }

    fn u32(&mut self, v: u32) {
        self.0.extend(v.to_le_bytes());
    }

    fn u64(&mut self, v: u64) {
        self.0.extend(v.to_le_bytes());
    }

    fn program_header(
        &mut self,
        kind: u32,
        flags: u32,
        [offset, addr, file, mem, align]: [u64; 5],
    ) {
        self.u32(kind);
        self.u32(flags);
        for v in [offset, addr, addr, file, mem, align] {
            self.u64(v);
        }
    }

    /// Fields in the order of the format: name, type, flags, address, offset, size,
    /// link, info, alignment, entry size.
    fn section_header(&mut self, h: &SectionHeader) {
        self.u32(h.name);
        self.u32(h.kind);
        for v in [h.flags, h.addr, h.offset, h.size] {
            self.u64(v);
        }
        self.u32(h.link);
        self.u32(h.info);
        self.u64(h.align);
        self.u64(h.entry);
    }
}

#[derive(Default)]
struct SectionHeader {
    name: u32,
    kind: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    align: u64,
    entry: u64,
}

/// NUL-terminated names after an empty one.
struct Strings(Vec<u8>);

impl Strings {
    fn new() -> Strings {
        Strings(vec![0])
    }

    fn add(&mut self, name: &str) -> u32 {
        let at = self.0.len() as u32;
        self.0.extend(name.bytes());
        self.0.push(0);
        at
    }
}

/// With `symbols`, a symbol table and section headers follow the image, which stays
/// the same byte for byte but for the header fields that point at them.
pub fn write_elf64(image: &LinkedImage, symbols: bool) -> Vec<u8> {
    let mut file: Vec<u8> = Vec::new();
    for segment in &image.segments {
        file.resize(segment.offset as usize, 0);
        file.extend(&segment.bytes);
    }
    let (mut table, mut count) = (0, 0);
    if symbols {
        (table, count) = append_symbols(image, &mut file);
    }
    let mut out = Out::default();
    // 64-bit, little-endian, version 1.
    out.0.extend([0x7f, b'E', b'L', b'F', 2, 1, 1]);
    out.0.resize(16, 0);
    out.u16(2); // ET_EXEC
    out.u16(0x3e); // EM_X86_64
    out.u32(1);
    out.u64(image.entry);
    out.u64(EHDR);
    out.u64(table);
    out.u32(0);
    out.u16(EHDR as u16);
    out.u16(PHDR as u16);
    out.u16(image.segments.len() as u16 + 1);
    out.u16(SHDR as u16);
    out.u16(count);
    out.u16(count.saturating_sub(1));
    for s in &image.segments {
        let flags = 4 | u32::from(s.write) << 1 | u32::from(s.execute);
        let size = s.bytes.len() as u64;
        out.program_header(1, flags, [s.offset, s.addr, size, size + s.zeros, 0x1000]);
    }
    // Without PT_GNU_STACK the stack may be executable.
    out.program_header(0x6474_e551, 6, [0, 0, 0, 0, 16]);
    file[..out.0.len()].copy_from_slice(&out.0);
    file
}

/// Appends `.symtab`, `.strtab`, `.shstrtab` and the section headers; returns where
/// those are and how many. The last one names the sections.
fn append_symbols(image: &LinkedImage, file: &mut Vec<u8>) -> (u64, u16) {
    let mut section_names = Strings::new();
    let mut headers = vec![SectionHeader::default()];
    let placed: Vec<_> = image.sections.iter().filter(|s| s.size != 0).collect();
    for s in &placed {
        headers.push(SectionHeader {
            name: section_names.add(s.section.name()),
            kind: if s.section == Section::Bss { 8 } else { 1 },
            flags: match s.section {
                Section::Text => 6,
                Section::Rodata | Section::Trace => 2,
                Section::Data | Section::Bss => 3,
            },
            addr: s.addr,
            offset: s.offset,
            size: s.size,
            align: u64::from(s.align),
            ..SectionHeader::default()
        });
    }
    let mut names = Strings::new();
    let mut table = Out(vec![0; SYM as usize]);
    for s in &image.symbols {
        let section = placed.iter().position(|p| p.section == s.section);
        table.u32(names.add(&s.name));
        // A local function or object.
        table.0.push(if s.section == Section::Text { 2 } else { 1 });
        table.0.push(0);
        // `SHN_ABS` for what has no size, in a section with nothing else.
        table.u16(section.map_or(0xfff1, |i| i as u16 + 1));
        table.u64(s.addr);
        table.u64(s.size);
    }
    file.resize(file.len().next_multiple_of(8), 0);
    let symbols = SectionHeader {
        name: section_names.add(".symtab"),
        kind: 2,
        offset: file.len() as u64,
        size: table.0.len() as u64,
        link: headers.len() as u32 + 1,
        // All are local, which one past the last says.
        info: image.symbols.len() as u32 + 1,
        align: 8,
        entry: SYM,
        ..SectionHeader::default()
    };
    file.extend(table.0);
    let strings = SectionHeader {
        name: section_names.add(".strtab"),
        kind: 3,
        offset: file.len() as u64,
        size: names.0.len() as u64,
        align: 1,
        ..SectionHeader::default()
    };
    file.extend(names.0);
    let name = section_names.add(".shstrtab");
    let last = SectionHeader {
        name,
        kind: 3,
        offset: file.len() as u64,
        size: section_names.0.len() as u64,
        align: 1,
        ..SectionHeader::default()
    };
    file.extend(section_names.0);
    file.resize(file.len().next_multiple_of(8), 0);
    headers.extend([symbols, strings, last]);
    let at = file.len() as u64;
    let mut out = Out::default();
    for h in &headers {
        out.section_header(h);
    }
    file.extend(out.0);
    (at, headers.len() as u16)
}
