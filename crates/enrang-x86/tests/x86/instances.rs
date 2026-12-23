//! Operands to try each form with (TESTING 14, `GenInstr`): every register, every kind of
//! address, the boundaries of every immediate, and random mixes.

use enrang_target::{Reg, Xmm};
use enrang_testkit::{Rng, Xoshiro256, rng_for, scaled};
use enrang_x86::{Form, HighReg, Kind, Mem, MemSize, Mnemonic, Mode, Operand, SegReg, Width};

use crate::text::Instance;

pub const MODES: [Mode; 3] = [Mode::M16, Mode::M32, Mode::M64];

pub fn mode_name(mode: Mode) -> &'static str {
    match mode {
        Mode::M16 => "16",
        Mode::M32 => "32",
        Mode::M64 => "64",
    }
}

fn registers(mode: Mode) -> &'static [Reg] {
    if mode == Mode::M64 {
        &Reg::ALL
    } else {
        &Reg::ALL[..8]
    }
}

/// The registers of `width`, `ah` to `bh` among the bytes.
fn general(width: Width, mode: Mode) -> Vec<Operand> {
    let mut all: Vec<Operand> = registers(mode)
        .iter()
        .filter(|reg| width != Width::B || mode == Mode::M64 || reg.number() < 4)
        .map(|&reg| Operand::Reg(reg, width))
        .collect();
    if width == Width::B {
        all.extend([HighReg::Ah, HighReg::Ch, HighReg::Dh, HighReg::Bh].map(Operand::High));
    }
    all
}

/// Displacements on both sides of each size, and the wide ones an address of `width` has.
fn displacements(width: Width) -> &'static [i32] {
    match width {
        Width::W => &[
            0, 1, -1, 127, 128, -128, -129, 0x1234, 0x7FFF, -0x8000, 0xFFFF,
        ],
        _ => &[
            0,
            1,
            -1,
            127,
            128,
            -128,
            -129,
            0x1234_5678,
            i32::MAX,
            i32::MIN,
        ],
    }
}

fn pick<T: Copy>(rng: &mut Xoshiro256, from: &[T]) -> T {
    from[rng.below(from.len() as u64) as usize]
}

fn segment(rng: &mut Xoshiro256) -> Option<SegReg> {
    (rng.below(5) == 0).then(|| pick(rng, &SegReg::ALL))
}

/// An address size `mode` has: its own four times in five.
fn address_width(rng: &mut Xoshiro256, mode: Mode) -> Width {
    let own = Mem::absolute(mode).addr;
    match mode {
        _ if rng.below(5) != 0 => own,
        Mode::M16 | Mode::M64 => Width::D,
        Mode::M32 => Width::W,
    }
}

pub fn random_memory(rng: &mut Xoshiro256, mode: Mode, size: Option<MemSize>) -> Mem {
    let addr = address_width(rng, mode);
    let mut disp = match rng.below(3) {
        0 => rng.edge_u64() as i32,
        _ => pick(rng, displacements(addr)),
    };
    let (base, index) = if addr == Width::W {
        disp = (disp as i16).into();
        let base = pick(rng, &[None, Some(Reg::Bx), Some(Reg::Bp)]);
        let index = pick(rng, &[None, Some(Reg::Si), Some(Reg::Di)]);
        match (base, index) {
            (None, Some(index)) => (Some(index), None),
            (base, index) => (base, index.map(|reg| (reg, 1))),
        }
    } else {
        let base = (rng.below(8) != 0).then(|| pick(rng, registers(mode)));
        let index = (rng.below(2) == 0)
            .then(|| (pick(rng, registers(mode)), pick(rng, &[1, 2, 4, 8])))
            .filter(|&(reg, _)| reg != Reg::Sp);
        (base, index)
    };
    // 64-bit code reaches a constant address only through 64-bit addressing.
    let constant = base.is_none() && index.is_none();
    let addr = if constant && mode == Mode::M64 {
        Width::Q
    } else {
        addr
    };
    let seg = segment(rng);
    Mem {
        size,
        seg,
        base,
        index,
        disp,
        sym: None,
        addr,
    }
}

/// The addresses whose encoding is an exception: `sp`, `bp`, `r12` and `r13` as bases, no
/// base, `r12` as index, constants, the other address size, and every segment.
fn special_memory(mode: Mode, size: Option<MemSize>) -> Vec<Mem> {
    let own = Mem {
        size,
        ..Mem::absolute(mode)
    };
    let mut all = Vec::new();
    let bases: &[Reg] = match mode {
        Mode::M16 => &[Reg::Bx, Reg::Bp, Reg::Si, Reg::Di],
        Mode::M32 => &[Reg::Ax, Reg::Sp, Reg::Bp],
        Mode::M64 => &[Reg::Ax, Reg::Sp, Reg::Bp, Reg::R12, Reg::R13],
    };
    for &base in bases {
        for disp in [0, -128, 128] {
            all.push(Mem {
                base: Some(base),
                disp,
                ..own
            });
        }
    }
    all.push(Mem {
        disp: 0x1234,
        ..own
    });
    all.push(Mem {
        disp: 0x10,
        seg: Some(SegReg::Fs),
        ..own
    });
    if mode == Mode::M16 {
        for base in [Reg::Bx, Reg::Bp] {
            for index in [Reg::Si, Reg::Di] {
                all.push(Mem {
                    base: Some(base),
                    index: Some((index, 1)),
                    ..own
                });
            }
        }
    } else {
        all.push(Mem {
            index: Some((Reg::Cx, 4)),
            ..own
        });
        all.push(Mem {
            base: Some(Reg::Bp),
            index: Some((Reg::Ax, 1)),
            ..own
        });
        all.push(Mem {
            base: Some(Reg::Sp),
            index: Some((Reg::Bp, 8)),
            disp: 1,
            ..own
        });
    }
    if mode == Mode::M64 {
        all.push(Mem {
            index: Some((Reg::R12, 2)),
            ..own
        });
        all.push(Mem {
            base: Some(Reg::R13),
            index: Some((Reg::R12, 1)),
            ..own
        });
    }
    let other = if mode == Mode::M32 {
        Width::W
    } else {
        Width::D
    };
    all.push(Mem {
        base: Some(Reg::Bp),
        addr: other,
        ..own
    });
    all.push(Mem {
        base: Some(Reg::Bx),
        index: Some((Reg::Si, 1)),
        addr: other,
        ..own
    });
    if mode != Mode::M64 {
        all.push(Mem {
            disp: 0x1234,
            addr: other,
            ..own
        });
    }
    for seg in SegReg::ALL {
        all.push(Mem {
            base: Some(Reg::Bx),
            seg: Some(seg),
            ..own
        });
        all.push(Mem {
            base: Some(Reg::Bp),
            seg: Some(seg),
            ..own
        });
    }
    all
}

/// The immediates of `width` where an encoding changes.
fn immediates(width: Width) -> Vec<i64> {
    let (low, high) = match width {
        Width::B => (-0x80, 0xFF),
        Width::W => (-0x8000, 0xFFFF),
        Width::D => (-0x8000_0000, 0xFFFF_FFFF),
        Width::Q => (-0x8000_0000, 0x7FFF_FFFF),
    };
    let around = [
        0,
        0x80,
        0x100,
        0x8000,
        0x1_0000,
        0x8000_0000,
        0x1_0000_0000,
        0x1234_5678,
    ];
    let mut all: Vec<i64> = around
        .iter()
        .flat_map(|&n: &i64| [n - 1, n, n + 1, -n - 1, -n, -n + 1])
        .filter(|n| (low..=high).contains(n))
        .collect();
    all.sort_unstable();
    all.dedup();
    all
}

fn form_width(form: &Form) -> Width {
    form.width().unwrap_or(Width::B)
}

/// The values of `kind` worth trying one by one, and a random one if it has too many.
fn values(rng: &mut Xoshiro256, kind: Kind, form: &Form, mode: Mode) -> Vec<Operand> {
    let wide = form_width(form);
    let memory = |rng: &mut Xoshiro256, size: Option<MemSize>| {
        let mut all = special_memory(mode, size);
        all.push(random_memory(rng, mode, size));
        if size.is_some() && !matches!(form.mnemonic(), Mnemonic::Movzx | Mnemonic::Movsx) {
            // The other operands may say the size, or not. `as` does not see that a 16-bit
            // `movzx` can only read a byte.
            all.push(Mem {
                size: None,
                ..all[0]
            });
        }
        all.into_iter().map(Operand::Mem).collect::<Vec<_>>()
    };
    let sse = || {
        let count = if mode == Mode::M64 { 16 } else { 8 };
        Xmm::ALL[..count]
            .iter()
            .map(|&x| Operand::Xmm(x))
            .collect::<Vec<_>>()
    };
    match kind {
        Kind::Reg(w) | Kind::RmReg(w) | Kind::Low(w) => general(w.unwrap_or(wide), mode),
        Kind::Both | Kind::LowNotAcc => general(wide, mode),
        Kind::Rm(w) => {
            let width = w.unwrap_or(wide);
            [general(width, mode), memory(rng, Some(width.into()))].concat()
        }
        Kind::Acc => vec![Operand::Reg(Reg::Ax, wide)],
        Kind::Ax => vec![Operand::Reg(Reg::Ax, Width::W)],
        Kind::Cl => vec![Operand::Reg(Reg::Cx, Width::B)],
        Kind::Dx => vec![Operand::Reg(Reg::Dx, Width::W)],
        Kind::Mem(size) => memory(rng, Some(size)),
        Kind::MemWide => memory(rng, Some(wide.into())),
        Kind::MemAny | Kind::MemBare => memory(rng, None),
        Kind::Moffs => {
            let own = Mem::absolute(mode).sized(wide);
            (displacements(own.addr).iter())
                .flat_map(|&disp| [None, Some(SegReg::Es)].map(|seg| Mem { disp, seg, ..own }))
                .map(Operand::Mem)
                .collect()
        }
        Kind::Imm(w) => immediates(w.unwrap_or(wide))
            .into_iter()
            .map(Operand::Imm)
            .collect(),
        Kind::ImmU(w) => (immediates(w).into_iter())
            .filter(|&n| n >= 0)
            .map(Operand::Imm)
            .collect(),
        Kind::ImmS8 => [-128, -1, 0, 5, 127].map(Operand::Imm).to_vec(),
        Kind::Imm64 => [
            i64::MIN,
            -0x8000_0001,
            -1,
            0x8000_0000,
            0xFFFF_FFFF,
            i64::MAX,
        ]
        .map(Operand::Imm)
        .to_vec(),
        Kind::Const(n) => vec![Operand::Imm(n)],
        Kind::Seg => SegReg::ALL.map(Operand::Seg).to_vec(),
        Kind::SegLoad => (SegReg::ALL.into_iter())
            .filter(|&seg| seg != SegReg::Cs)
            .map(Operand::Seg)
            .collect(),
        Kind::SegIs(seg) => vec![Operand::Seg(seg)],
        Kind::Cr => [0, 2, 3].map(Operand::Cr).to_vec(),
        Kind::Cr4 => vec![Operand::Cr(4)],
        Kind::Cr8 => vec![Operand::Cr(8)],
        Kind::Dr => (0..8).map(Operand::Dr).collect(),
        Kind::Xmm => sse(),
        Kind::XmmRm(size) => [sse(), memory(rng, Some(size))].concat(),
        Kind::St0 => vec![Operand::St(0)],
        Kind::St => (0..8).map(Operand::St).collect(),
        // Branches have targets, not values: `relax` and `fixups` try them.
        Kind::Rel8 | Kind::Rel => Vec::new(),
        Kind::Far => [0, 0x1234, 0xFFFF, 0x1234_5678]
            .into_iter()
            .filter(|&offset| wide == Width::D || offset <= 0xFFFF)
            .map(|offset| Operand::Far(0x18, offset))
            .collect(),
    }
}

/// The operand lists to try `form` with in `mode`: each value of each operand once, with the
/// others random, and then random mixes. None for a branch.
pub fn of_form(form: &Form, mode: Mode) -> Vec<Instance> {
    let mut rng = rng_for(&format!("{form} in {}-bit code", mode_name(mode)));
    let mut all = Vec::new();
    let mut columns: Vec<Vec<Operand>> = Vec::new();
    for &kind in form.kinds() {
        columns.push(values(&mut rng, kind, form, mode));
    }
    if columns.is_empty() {
        all.push(Instance::new(form.mnemonic(), &[]));
    }
    if columns.iter().any(Vec::is_empty) {
        return all;
    }
    let mut add = |rng: &mut Xoshiro256, fixed: Option<(usize, Operand)>| {
        let mut ops: Vec<Operand> = columns.iter().map(|column| pick(rng, column)).collect();
        match fixed {
            Some((i, op)) => ops[i] = op,
            None => {
                for op in &mut ops {
                    if let Operand::Mem(mem) = op
                        && form.kinds().iter().all(|kind| *kind != Kind::Moffs)
                    {
                        *mem = random_memory(rng, mode, mem.size);
                    }
                }
            }
        }
        all.push(Instance::new(form.mnemonic(), &ops));
    };
    for (i, column) in columns.iter().enumerate() {
        for &op in column {
            add(&mut rng, Some((i, op)));
        }
    }
    for _ in 0..scaled(6) {
        add(&mut rng, None);
    }
    all
}

/// Every address `mode` can write, with a displacement of each size.
pub fn every_address(mode: Mode) -> Vec<Mem> {
    let mut all = Vec::new();
    let own = Mem::absolute(mode);
    let widths = match mode {
        Mode::M16 => [Width::W, Width::D],
        Mode::M32 => [Width::D, Width::W],
        Mode::M64 => [Width::Q, Width::D],
    };
    for addr in widths {
        for disp in [0, 1, -128, 128, 0x1234] {
            let own = Mem { addr, disp, ..own };
            if addr == Width::W {
                for base in [Reg::Bx, Reg::Bp] {
                    for index in [Reg::Si, Reg::Di] {
                        all.push(Mem {
                            base: Some(base),
                            index: Some((index, 1)),
                            ..own
                        });
                    }
                }
                for base in [Reg::Bx, Reg::Bp, Reg::Si, Reg::Di] {
                    all.push(Mem {
                        base: Some(base),
                        ..own
                    });
                }
                continue;
            }
            let bases = registers(mode).iter().map(|&reg| Some(reg)).chain([None]);
            for base in bases {
                for &index in registers(mode).iter().filter(|&&reg| reg != Reg::Sp) {
                    for scale in [1, 2, 4, 8] {
                        all.push(Mem {
                            base,
                            index: Some((index, scale)),
                            ..own
                        });
                    }
                }
                if base.is_some() {
                    all.push(Mem { base, ..own });
                }
            }
        }
    }
    all
}
