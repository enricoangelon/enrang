//! The linker on objects made by hand and at random. What must hold of an image is
//! worked out here from the object alone.

#![forbid(unsafe_code)]

use std::process::ExitCode;

use enrang_link::*;
use enrang_target::{TargetOpts, TargetSpec, resolve};
use enrang_testkit::{Harness, Rng, Xoshiro256, rng_for, scaled};

fn spec() -> TargetSpec {
    let target = resolve("x86_64-linux", &TargetOpts::default());
    target.expect("a row").0
}

fn piece(section: Section, align: u32, bytes: &[u8]) -> Piece {
    Piece {
        section,
        align,
        bytes: bytes.to_vec(),
        zeros: 0,
        relocs: Vec::new(),
    }
}

fn reloc(offset: u32, kind: RelocKind, sym: u32, addend: i64) -> Reloc {
    Reloc {
        offset,
        kind,
        sym: SymId(sym),
        addend,
    }
}

/// An object with a symbol for each piece, by its number, and `more` after them.
fn object(pieces: Vec<Piece>, more: &[Place]) -> Object {
    let own = (0..pieces.len()).map(|i| Place::Piece(PieceId(i as u32), 0));
    let symbols = (own.chain(more.iter().copied()).enumerate())
        .map(|(i, place)| SymbolDef {
            name: format!("s{i}"),
            place,
        })
        .collect();
    Object {
        pieces,
        symbols,
        entry: SymId(0),
    }
}

/// The byte at an address, as a loaded program has it.
fn byte(image: &LinkedImage, addr: u64) -> Option<u8> {
    let s = (image.segments.iter())
        .find(|s| (s.addr..s.addr + s.bytes.len() as u64 + s.zeros).contains(&addr))?;
    Some(s.bytes.get((addr - s.addr) as usize).copied().unwrap_or(0))
}

fn word(image: &LinkedImage, addr: u64, bytes: usize) -> u64 {
    let read = (0..bytes).map(|i| byte(image, addr + i as u64).expect("a byte"));
    read.rev().fold(0, |v, b| v << 8 | u64::from(b))
}

fn addr(image: &LinkedImage, name: &str) -> Option<u64> {
    let found = image.symbols.iter().find(|s| s.name == name);
    found.map(|s| s.addr)
}

/// Which pieces the entry or the trace table comes to.
fn wanted(o: &Object) -> Vec<bool> {
    let mut kept: Vec<bool> = (o.pieces.iter())
        .map(|p| p.section == Section::Trace)
        .collect();
    kept[0] = true;
    // As many turns as the longest way can take.
    for _ in 0..o.pieces.len() {
        for p in 0..o.pieces.len() {
            if !kept[p] {
                continue;
            }
            for r in &o.pieces[p].relocs {
                if let Place::Piece(to, _) = o.symbols[r.sym.index()].place {
                    kept[to.index()] = true;
                }
            }
        }
    }
    kept
}

/// What holds of every image.
fn check(o: &Object, image: &LinkedImage) {
    let page = 0x1000;
    let kept = wanted(o);
    let place = |p: usize| addr(image, &format!("s{p}"));
    // The segments: aligned with the file, apart in memory, and none both written and
    // run.
    assert_eq!(image.segments[0].offset, 0);
    assert_eq!(image.segments[0].addr, image.base);
    for s in &image.segments {
        assert!(!(s.write && s.execute));
        assert_eq!(s.addr % page, s.offset % page);
        assert!(!s.bytes.is_empty() || s.zeros != 0);
    }
    for pair in image.segments.windows(2) {
        let end = pair[0].addr + pair[0].bytes.len() as u64 + pair[0].zeros;
        assert!(pair[1].addr / page >= end.div_ceil(page));
        let end = pair[0].offset + pair[0].bytes.len() as u64;
        assert!((0..64).contains(&(pair[1].offset - end)));
    }
    for s in &image.sections {
        let pieces = o.pieces.iter().zip(&kept);
        let aligns = pieces.filter(|(p, kept)| **kept && p.section == s.section);
        assert_eq!(s.align, aligns.map(|(p, _)| p.align).max().unwrap_or(1));
        assert_eq!(s.addr % u64::from(s.align), 0);
    }
    assert!(image.symbols.is_sorted_by_key(|s| s.addr));
    let headers = 64 + 56 * (image.segments.len() as u64 + 1);
    let mut last: Vec<(Section, u64)> = Vec::new();
    for (p, piece) in o.pieces.iter().enumerate() {
        let Some(at) = place(p) else {
            assert!(!kept[p], "piece {p} is left out");
            continue;
        };
        assert!(kept[p], "nothing comes to piece {p}");
        assert_eq!(at % u64::from(piece.align), 0, "piece {p}");
        assert!(at >= image.base + headers);
        // The order in a section is the object's.
        let end = at + piece.bytes.len() as u64 + piece.zeros;
        match last.iter_mut().find(|(s, _)| *s == piece.section) {
            Some((_, before)) => {
                assert!(*before <= at, "piece {p} is over the one before it");
                *before = end;
            }
            None => last.push((piece.section, end)),
        }
        let section = image.sections.iter().find(|s| s.section == piece.section);
        let section = section.expect("its section");
        assert!(section.addr <= at && end <= section.addr + section.size);
        if at == end {
            // It has an address, and may be in no segment.
            continue;
        }
        let segment = image.segments.iter().rfind(|s| s.addr <= at);
        let segment = segment.expect("its segment");
        assert_eq!(segment.execute, piece.section == Section::Text);
        let written = matches!(piece.section, Section::Data | Section::Bss);
        assert_eq!(segment.write, written);
        assert_eq!(section.offset - segment.offset, section.addr - segment.addr);
        // Its bytes, but where a relocation is.
        let in_reloc = |i: usize| {
            let mut all = piece.relocs.iter();
            all.any(|r| (r.offset as usize..r.offset as usize + r.kind.bytes()).contains(&i))
        };
        for i in (0..piece.bytes.len() + piece.zeros as usize).filter(|&i| !in_reloc(i)) {
            let wanted = piece.bytes.get(i).copied().unwrap_or(0);
            assert_eq!(
                byte(image, at + i as u64),
                Some(wanted),
                "piece {p}, byte {i}"
            );
        }
        for r in &piece.relocs {
            let bounds = |s| {
                let found = image.sections.iter().find(|f| f.section == s);
                found.map_or((0, 0), |f| (f.addr, f.addr + f.size))
            };
            let target = match o.symbols[r.sym.index()].place {
                Place::Piece(to, off) => place(to.index()).expect("it is kept") + u64::from(off),
                Place::Linker(LinkerSym::Start(s)) => bounds(s).0,
                Place::Linker(LinkerSym::End(s)) => bounds(s).1,
            };
            let target = target.wrapping_add_signed(r.addend);
            let from = at + u64::from(r.offset);
            let value = match r.kind {
                RelocKind::Abs64 | RelocKind::Abs32 => target,
                RelocKind::Rel32 => target.wrapping_sub(from + 4),
                RelocKind::RipRel32 { trailing } => {
                    target.wrapping_sub(from + 4 + u64::from(trailing))
                }
                RelocKind::TextOff32 => target.wrapping_sub(bounds(Section::Text).0),
            };
            let bytes = r.kind.bytes();
            let mask = u64::MAX >> (64 - 8 * bytes);
            assert_eq!(word(image, from, bytes), value & mask, "piece {p}, {r:?}");
        }
    }
    assert_eq!(Some(image.entry), place(0));
    // No two pieces share a byte, whatever their sections.
    let mut spans: Vec<(u64, u64)> = (image.symbols.iter())
        .map(|s| (s.addr, s.addr + s.size))
        .filter(|(from, to)| from != to)
        .collect();
    spans.sort_unstable();
    assert!(spans.windows(2).all(|w| w[0].1 <= w[1].0));
}

fn random(rng: &mut Xoshiro256) -> Object {
    let below = |rng: &mut Xoshiro256, n: usize| rng.below(n as u64) as usize;
    let count = 1 + below(rng, 12);
    let mut pieces = Vec::new();
    for p in 0..count {
        let section = match p {
            0 => Section::Text,
            _ => Section::ALL[below(rng, 5)],
        };
        let most = if below(rng, 9) == 0 { 13 } else { 6 };
        let align = 1 << below(rng, most);
        let size = below(rng, 90);
        let mut made = piece(section, align, &[]);
        if section == Section::Bss {
            made.zeros = size as u64;
        } else {
            made.bytes = (0..size).map(|_| rng.next_u64() as u8).collect();
            made.zeros = below(rng, 3) as u64 * 5;
        }
        pieces.push(made);
    }
    let linker = |s| {
        [
            Place::Linker(LinkerSym::Start(s)),
            Place::Linker(LinkerSym::End(s)),
        ]
    };
    let mut more: Vec<Place> = Section::ALL.into_iter().flat_map(linker).collect();
    more.push(Place::Piece(PieceId(below(rng, count) as u32), 3));
    for piece in &mut pieces {
        // One field after another.
        let mut at = 0;
        while at + 8 <= piece.bytes.len() && below(rng, 3) != 0 {
            let kind = match (piece.section, below(rng, 4)) {
                (Section::Text, 0) => RelocKind::Rel32,
                (Section::Text, 1) => RelocKind::RipRel32 {
                    trailing: below(rng, 5) as u8,
                },
                (_, 2) => RelocKind::TextOff32,
                (_, 3) => RelocKind::Abs32,
                _ => RelocKind::Abs64,
            };
            let sym = below(rng, count + more.len()) as u32;
            let addend = below(rng, 64) as i64 - 32;
            piece.relocs.push(reloc(at as u32, kind, sym, addend));
            at += kind.bytes() + below(rng, 9);
        }
    }
    object(pieces, &more)
}

fn main() -> ExitCode {
    let mut h = Harness::new("link");
    h.case("link/random objects", || {
        let (spec, mut rng) = (spec(), rng_for("link"));
        for _ in 0..scaled(3000) {
            let o = random(&mut rng);
            match link(&o, &spec) {
                Ok(image) => {
                    check(&o, &image);
                    assert_eq!(link(&o, &spec), Ok(image));
                }
                // The bounds of a section that is not there are at 0, which is far.
                Err(LinkError::OutOfReach { ref to, .. }) if to.starts_with('s') => {}
                Err(e) => panic!("{e}"),
            }
        }
    });
    h.case("link/a program of one instruction", || {
        let o = object(vec![piece(Section::Text, 16, &[0xc3])], &[]);
        let image = link(&o, &spec()).expect("an image");
        check(&o, &image);
        assert_eq!(image.segments.len(), 1);
        // After the headers, at the next address that ends in a zero.
        assert_eq!((image.base, image.entry), (0x40_0000, 0x40_00b0));
    });
    h.case("link/what lies between functions stops a program", || {
        let mut start = piece(Section::Text, 1, &[0x90; 5]);
        start.relocs.push(reloc(1, RelocKind::Rel32, 1, 0));
        start.relocs[0].addend = 0;
        let o = object(vec![start, piece(Section::Text, 16, &[0xc3])], &[]);
        let image = link(&o, &spec()).expect("an image");
        check(&o, &image);
        let next = addr(&image, "s1").expect("it is reached");
        for at in image.entry + 5..next {
            assert_eq!(byte(&image, at), Some(0xcc), "{at:#x}");
        }
    });
    h.case("link/zeros take no room in the file", || {
        let mut start = piece(Section::Text, 1, &[0; 8]);
        start.relocs.push(reloc(0, RelocKind::Abs64, 1, 0));
        let mut table = piece(Section::Bss, 4096, &[]);
        table.zeros = 1 << 30;
        let o = object(vec![start, table], &[]);
        let image = link(&o, &spec()).expect("an image");
        assert_eq!(image.segments.len(), 2);
        assert_eq!(image.segments[1].bytes, []);
        assert_eq!(addr(&image, "s1").expect("it is reached") % 4096, 0);
    });
    // The first page holds the headers and the code, and the rest is the table's.
    h.case("link/as much as code can reach", || {
        for more in [0, 1] {
            let mut start = piece(Section::Text, 1, &[0xc3; 8]);
            start.relocs.push(reloc(0, RelocKind::Abs64, 1, 0));
            let mut table = piece(Section::Bss, 1, &[]);
            table.zeros = 1 << 20;
            let near = object(vec![start.clone(), table.clone()], &[]);
            let from = addr(&link(&near, &spec()).expect("an image"), "s1").expect("a table");
            table.zeros = SPAN_MAX - (from - spec().image.base) + more;
            let most = ("s1".to_owned(), table.zeros);
            let made = link(&object(vec![start, table], &[]), &spec());
            match more {
                0 => drop(made.expect("it reaches")),
                _ => assert_eq!(
                    made.expect_err("it is too large"),
                    LinkError::TooLarge {
                        bytes: SPAN_MAX + 1,
                        most
                    },
                ),
            }
        }
    });
    h.case("link/out of reach", || {
        for (kind, addend, reaches) in [
            (RelocKind::Rel32, i64::from(i32::MAX), true),
            (RelocKind::Rel32, i64::from(i32::MAX) + 200, false),
            (RelocKind::Rel32, i64::from(i32::MIN) - 200, false),
            (RelocKind::Abs32, 0x7fff_ffff - 0x40_00b0, true),
            (RelocKind::Abs32, 0x7fff_ffff - 0x40_00b0 + 1, false),
            (RelocKind::Abs64, i64::MAX, true),
        ] {
            let mut start = piece(Section::Text, 8, &[0; 8]);
            start.relocs.push(reloc(0, kind, 0, addend));
            let made = link(&object(vec![start], &[]), &spec());
            match made {
                Ok(_) => assert!(reaches, "{kind:?} {addend}"),
                Err(e) => {
                    assert!(!reaches, "{kind:?} {addend}");
                    assert_eq!(e.to_string(), "`s0` is out of reach of `s0`");
                }
            }
        }
    });
    h.run()
}
