//! Placement and relocation.

use std::fmt::{self, Display, Formatter};

use enrang_target::TargetSpec;

use crate::object::{LinkerSym, Object, PieceId, Place, RelocKind, Section, SymId};

/// Part of the image with one protection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub write: bool,
    pub execute: bool,
    pub addr: u64,
    /// Where `bytes` begin in the file.
    pub offset: u64,
    /// The first segment starts with the headers' room, zero here.
    pub bytes: Vec<u8>,
    /// Zeros after the bytes, which the file leaves out.
    pub zeros: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlacedSection {
    pub section: Section,
    pub addr: u64,
    pub offset: u64,
    pub size: u64,
    pub align: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlacedSymbol {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub section: Section,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedImage {
    pub base: u64,
    pub entry: u64,
    /// Those that are not empty.
    pub segments: Vec<Segment>,
    pub sections: Vec<PlacedSection>,
    /// The first of each piece, by address.
    pub symbols: Vec<PlacedSymbol>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkError {
    /// The image spans more than code can reach from its other end.
    TooLarge {
        bytes: u64,
        /// The largest piece, and what it takes of them.
        most: (String, u64),
    },
    /// A distance or an address that its field cannot hold.
    OutOfReach { from: String, to: String },
}

/// The most bytes from the first of an image to the last where code names data by its
/// distance (SPEC 11).
pub const SPAN_MAX: u64 = (1 << 31) - 1;

impl Display for LinkError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            LinkError::TooLarge { bytes, .. } => write!(f, "an image of {bytes} bytes"),
            LinkError::OutOfReach { from, to } => write!(f, "`{to}` is out of reach of `{from}`"),
        }
    }
}

/// The room for an image's headers with so many loaded segments.
fn header_bytes(segments: usize) -> u64 {
    // An ELF64 header, a program header for each and one for the stack.
    64 + 56 * (segments as u64 + 1)
}

/// Which pieces something reaches from the entry or the trace table.
fn reached(o: &Object) -> Vec<bool> {
    let mut kept: Vec<bool> = (o.pieces.iter())
        .map(|p| p.section == Section::Trace)
        .collect();
    let mut work: Vec<usize> = (0..kept.len()).filter(|&p| kept[p]).collect();
    let mut add = |sym: SymId, work: &mut Vec<usize>| {
        if let Place::Piece(p, _) = o.symbols[sym.index()].place
            && !std::mem::replace(&mut kept[p.index()], true)
        {
            work.push(p.index());
        }
    };
    add(o.entry, &mut work);
    while let Some(p) = work.pop() {
        for r in &o.pieces[p].relocs {
            add(r.sym, &mut work);
        }
    }
    kept
}

const SEGMENTS: [(bool, bool, &[Section]); 3] = [
    (false, true, &[Section::Text]),
    (false, false, &[Section::Rodata, Section::Trace]),
    (true, false, &[Section::Data, Section::Bss]),
];

pub fn link(o: &Object, spec: &TargetSpec) -> Result<LinkedImage, LinkError> {
    let kept = reached(o);
    let pieces_of = |section: Section| {
        (o.pieces.iter().zip(&kept).enumerate())
            .filter(move |(_, (p, kept))| **kept && p.section == section)
            .map(|(i, (p, _))| (i, p))
    };
    let used = (SEGMENTS.iter())
        .filter(|(_, _, sections)| sections.iter().any(|&s| pieces_of(s).next().is_some()));
    let page = u64::from(spec.image.page_size);
    let mut image = LinkedImage {
        base: spec.image.base,
        entry: 0,
        segments: Vec::new(),
        sections: Vec::new(),
        symbols: Vec::new(),
    };
    let mut addrs = vec![0; o.pieces.len()];
    // Where the next byte goes, in the file and in memory.
    let mut offset = 0;
    let mut addr = spec.image.base;
    let count = used.clone().count();
    for (n, &(write, execute, sections)) in used.enumerate() {
        let mut segment = Segment {
            write,
            execute,
            addr,
            offset,
            bytes: Vec::new(),
            zeros: 0,
        };
        if n == 0 {
            segment.bytes = vec![0; header_bytes(count) as usize];
        } else {
            // The page of the file that both share is mapped twice. A large alignment
            // is reached in the segment, where it may be of zeros the file leaves out.
            let first = (sections.iter()).find_map(|&s| pieces_of(s).map(|(_, p)| p.align).max());
            offset = offset.next_multiple_of(u64::from(first.map_or(1, |align| align.min(64))));
            segment.offset = offset;
            segment.addr = addr.next_multiple_of(page) + offset % page;
        }
        for &section in sections {
            let align = pieces_of(section).map(|(_, p)| p.align).max().unwrap_or(1);
            let mut at = segment.addr + segment.bytes.len() as u64 + segment.zeros;
            at = at.next_multiple_of(u64::from(align));
            let start = at;
            for (i, piece) in pieces_of(section) {
                at = at.next_multiple_of(u64::from(piece.align));
                addrs[i] = at;
                let from = (at - segment.addr) as usize;
                at += piece.bytes.len() as u64 + piece.zeros;
                if section == Section::Bss {
                    segment.zeros = at - segment.addr - segment.bytes.len() as u64;
                    continue;
                }
                let filler = if execute { 0xcc } else { 0 };
                if n == 0 && segment.bytes.len() as u64 == header_bytes(count) {
                    segment.bytes.resize(from, 0);
                }
                segment.bytes.resize(from, filler);
                segment.bytes.extend(&piece.bytes);
                segment.bytes.resize((at - segment.addr) as usize, 0);
            }
            image.sections.push(PlacedSection {
                section,
                addr: start,
                offset: segment.offset + (start - segment.addr),
                size: at - start,
                align,
            });
        }
        offset = segment.offset + segment.bytes.len() as u64;
        addr = segment.addr + segment.bytes.len() as u64 + segment.zeros;
        // What has no size still has an address.
        if !segment.bytes.is_empty() || segment.zeros != 0 {
            image.segments.push(segment);
        }
    }
    let bytes = addr - image.base;
    if spec.layout.ptr_bytes == 8 && bytes > SPAN_MAX {
        let size = |i: usize| o.pieces[i].bytes.len() as u64 + o.pieces[i].zeros;
        let most = (0..o.pieces.len())
            .filter(|&i| kept[i])
            .max_by_key(|&i| size(i));
        let most = most.expect("a large piece");
        return Err(LinkError::TooLarge {
            bytes,
            most: (name_of(o, PieceId(most as u32)), size(most)),
        });
    }
    let place = |sym: SymId| match o.symbols[sym.index()].place {
        Place::Piece(p, at) => addrs[p.index()] + u64::from(at),
        Place::Linker(LinkerSym::Start(s)) => bounds(&image.sections, s).0,
        Place::Linker(LinkerSym::End(s)) => bounds(&image.sections, s).1,
    };
    let text = bounds(&image.sections, Section::Text).0;
    let mut patches = Vec::new();
    for (i, piece) in o.pieces.iter().enumerate().filter(|(i, _)| kept[*i]) {
        for r in &piece.relocs {
            let at = addrs[i] + u64::from(r.offset);
            let target = place(r.sym).wrapping_add_signed(r.addend) as i64;
            let end = at as i64 + 4;
            let value = match r.kind {
                RelocKind::Abs32 | RelocKind::Abs64 => target,
                RelocKind::Rel32 => target - end,
                RelocKind::RipRel32 { trailing } => target - end - i64::from(trailing),
                RelocKind::TextOff32 => target - text as i64,
            };
            if r.kind != RelocKind::Abs64 && i32::try_from(value).is_err() {
                return Err(LinkError::OutOfReach {
                    from: name_of(o, PieceId(i as u32)),
                    to: o.symbols[r.sym.index()].name.clone(),
                });
            }
            patches.push((at, value, r.kind.bytes()));
        }
    }
    image.entry = place(o.entry);
    let mut named = vec![false; o.pieces.len()];
    for sym in &o.symbols {
        let Place::Piece(p, 0) = sym.place else {
            continue;
        };
        let piece = &o.pieces[p.index()];
        if kept[p.index()] && !std::mem::replace(&mut named[p.index()], true) {
            image.symbols.push(PlacedSymbol {
                name: sym.name.clone(),
                addr: addrs[p.index()],
                size: piece.bytes.len() as u64 + piece.zeros,
                section: piece.section,
            });
        }
    }
    image.symbols.sort_by_key(|s| s.addr);
    for (at, value, bytes) in patches {
        let segment = (image.segments.iter_mut())
            .rfind(|s| s.addr <= at)
            .expect("a piece is in a segment");
        let at = (at - segment.addr) as usize;
        segment.bytes[at..at + bytes].copy_from_slice(&value.to_le_bytes()[..bytes]);
    }
    Ok(image)
}

/// Where a section starts and ends; where it would, if the image has none.
fn bounds(sections: &[PlacedSection], wanted: Section) -> (u64, u64) {
    let found = sections.iter().find(|s| s.section == wanted);
    found.map_or((0, 0), |s| (s.addr, s.addr + s.size))
}

fn name_of(o: &Object, piece: PieceId) -> String {
    let found = (o.symbols.iter()).find(|s| s.place == Place::Piece(piece, 0));
    found.map_or_else(String::new, |s| s.name.clone())
}
