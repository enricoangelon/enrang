//! Functions made at random, each instruction with operands that it may have: every read
//! is of bits that something wrote, and every address is of room that there is.

use enrang_lir::*;
use enrang_target::{Reg, Xmm};
use enrang_testkit::{Rng, Xoshiro256};

use crate::machine::{ROOM, STATIC_COUNT, STATICS};

/// What a register holds, all along.
#[derive(Copy, Clone, Debug, PartialEq)]
enum Kind {
    Int(Width),
    /// At most 7, in all its bits.
    Small,
    /// An address with 40 bytes of room after it.
    Ptr,
    F(FpWidth),
}

impl Kind {
    fn class(self) -> Class {
        match self {
            Kind::F(_) => Class::X,
            _ => Class::G,
        }
    }
}

/// Where the pieces of a slot are that nothing points at.
const PIECES: [(i32, Width); 7] = [
    (0, Width::Q),
    (8, Width::D),
    (12, Width::D),
    (16, Width::B),
    (17, Width::B),
    (18, Width::W),
    (24, Width::Q),
];

const CONDS: [Cond; 10] = [
    Cond::E,
    Cond::Ne,
    Cond::B,
    Cond::Ae,
    Cond::Be,
    Cond::A,
    Cond::L,
    Cond::Ge,
    Cond::Le,
    Cond::G,
];

struct Maker<'a> {
    rng: &'a mut Xoshiro256,
    f: LirFn,
    /// Those that hold a value from the first block on, and those of this block.
    long: Vec<(VReg, Kind)>,
    short: Vec<(VReg, Kind)>,
    /// Slots with addresses taken, and slots of [`PIECES`].
    open: Vec<SlotId>,
    pieces: Vec<SlotId>,
    out: Vec<Inst>,
    /// What the last comparison of the block gave.
    tested: Option<VReg>,
}

/// A function, and what to call it with.
pub fn function(rng: &mut Xoshiro256) -> (LirFn, Vec<u64>) {
    let mut m = Maker {
        rng,
        f: LirFn {
            name: "random".to_owned(),
            ..LirFn::default()
        },
        long: Vec::new(),
        short: Vec::new(),
        open: Vec::new(),
        pieces: Vec::new(),
        out: Vec::new(),
        tested: None,
    };
    let mut args = Vec::new();
    for _ in 0..m.below(9) {
        let kind = match m.below(4) {
            0 => Kind::F(FpWidth::D),
            1 => Kind::Ptr,
            _ => Kind::Int(Width::Q),
        };
        let v = m.f.vreg(kind.class());
        m.f.params.push(v);
        m.long.push((v, kind));
        args.push(match kind {
            Kind::F(_) => (m.below(2000) as f64 / 8.0 - 100.0).to_bits(),
            Kind::Ptr => STATICS + 0x1000 * m.below(STATIC_COUNT) as u64,
            _ => m.rng.edge_u64(),
        });
    }
    let blocks = 1 + m.below(9);
    m.start();
    for _ in 0..blocks {
        for _ in 0..m.below(12) {
            m.inst();
        }
        m.leave();
        m.end(blocks);
        let block = std::mem::take(&mut m.out);
        m.f.blocks.push(block);
        m.short.clear();
        m.tested = None;
    }
    // A register that a later block gives its value has no other one before.
    while m.one_in(2) {
        let live = liveness(&m.f).leave.swap_remove(0);
        let regs = m.f.blocks[0].iter().flat_map(Inst::regs);
        let all: Vec<VReg> = regs.map(|(v, _)| v).collect();
        let unread = |i: &Inst| match i.regs().last() {
            Some((v, Role::Def)) => {
                let named = all.iter().filter(|l| *l == v).count();
                i.is_pure() && named == 1 && !live.contains(*v)
            }
            _ => false,
        };
        let in_site = |i: &Inst| {
            let mut found = false;
            let made = i.regs().last().map(|r| r.0);
            for site in &m.f.sites {
                site.walk(&mut |v, _| found |= Some(*v) == made);
            }
            found
        };
        let keep: Vec<bool> = (m.f.blocks[0].iter())
            .map(|i| !unread(i) || in_site(i))
            .collect();
        let mut keep = keep.iter();
        m.f.blocks[0].retain(|_| *keep.next().unwrap());
    }
    (m.f, args)
}

impl Maker<'_> {
    fn below(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn of<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())]
    }

    fn width(&mut self) -> Width {
        self.of(&[Width::B, Width::W, Width::D, Width::Q])
    }

    fn fp_width(&mut self) -> FpWidth {
        self.of(&[FpWidth::S, FpWidth::D])
    }

    fn imm(&mut self) -> i32 {
        match self.below(3) {
            0 => self.rng.edge_u64() as i32,
            _ => self.below(200) as i32 - 100,
        }
    }

    /// Gives slots and registers their first values.
    fn start(&mut self) {
        for _ in 0..self.below(3) {
            let slot = self.f.slot(ROOM as u32, 8);
            self.open.push(slot);
            let byte = self.below(256) as u8;
            self.out.push(Inst::Fill {
                dst: Mem::at(Base::Slot(slot), 0),
                byte,
                bytes: ROOM as u32,
            });
        }
        for _ in 0..self.below(3) {
            let slot = self.f.slot(32, 8);
            self.pieces.push(slot);
            for (at, w) in PIECES {
                let src = Val::Imm(self.imm());
                let mem = Mem::at(Base::Slot(slot), at);
                self.out.push(Inst::Store { mem, src, w });
            }
        }
        for _ in 0..2 + self.below(14) {
            let kind = self.kind();
            let v = self.first(kind);
            self.long.push((v, kind));
        }
    }

    fn kind(&mut self) -> Kind {
        match self.below(8) {
            0 => Kind::Small,
            1 => Kind::Ptr,
            2 | 3 => Kind::F(self.fp_width()),
            _ => Kind::Int(self.width()),
        }
    }

    /// A new register with a value of its own.
    fn first(&mut self, kind: Kind) -> VReg {
        let dst = self.f.vreg(kind.class());
        match kind {
            Kind::Int(Width::Q) if self.one_in(3) => {
                let imm = self.rng.edge_u64();
                self.out.push(Inst::MovImm64 { dst, imm });
            }
            Kind::Int(_) => {
                let src = Val::Imm(self.imm());
                self.out.push(Inst::Mov { dst, src });
            }
            Kind::Small => {
                let src = Val::Imm(self.below(8) as i32);
                self.out.push(Inst::Mov { dst, src });
            }
            Kind::Ptr => {
                let disp = self.below(4) as i32 * 8;
                let base = self.home();
                let mem = Mem::at(base, disp);
                self.out.push(Inst::Lea { dst, mem });
            }
            Kind::F(w) => {
                let src = self.first(Kind::Int(Width::Q));
                let signed = self.one_in(2);
                self.out.push(Inst::IntToFp {
                    dst,
                    src,
                    signed,
                    w,
                });
            }
        }
        dst
    }

    /// A slot with its address taken, or a static.
    fn home(&mut self) -> Base {
        if self.open.is_empty() || self.one_in(3) {
            Base::Sym(Sym(self.below(STATIC_COUNT) as u32))
        } else {
            let open = self.open.clone();
            Base::Slot(self.of(&open))
        }
    }

    /// A register to read.
    fn reg(&mut self, wanted: impl Fn(Kind) -> bool, kind: Kind) -> VReg {
        let all = self.long.iter().chain(&self.short);
        let found: Vec<VReg> = all.filter(|(_, k)| wanted(*k)).map(|(v, _)| *v).collect();
        if found.is_empty() {
            let v = self.first(kind);
            self.short.push((v, kind));
            return v;
        }
        // The newest are read most, as in what a compiler makes.
        let last = found.len().min(4);
        match self.one_in(2) {
            true => found[found.len() - 1 - self.below(last)],
            false => self.of(&found),
        }
    }

    /// One with at least the bits of `w`.
    fn int(&mut self, w: Width) -> VReg {
        let wanted = |k| match k {
            Kind::Int(has) => has >= w,
            Kind::Small => true,
            _ => false,
        };
        self.reg(wanted, Kind::Int(w))
    }

    fn exact(&mut self, kind: Kind) -> VReg {
        self.reg(|k| k == kind, kind)
    }

    fn val(&mut self, w: Width) -> Val {
        match self.one_in(3) {
            true => Val::Imm(self.imm()),
            false => Val::V(self.int(w)),
        }
    }

    /// A register to write.
    fn dst(&mut self, kind: Kind) -> VReg {
        let found: Vec<VReg> = (self.long.iter())
            .filter(|(_, k)| *k == kind)
            .map(|(v, _)| *v)
            .collect();
        if !found.is_empty() && self.one_in(2) {
            return self.of(&found);
        }
        let v = self.f.vreg(kind.class());
        self.short.push((v, kind));
        v
    }

    /// An address with 16 bytes of room.
    fn mem(&mut self) -> Mem {
        let mut mem = match self.one_in(3) {
            true => {
                let base = self.home();
                Mem::at(base, self.below(5) as i32 * 4)
            }
            false => Mem::at(Base::V(self.exact(Kind::Ptr)), self.below(3) as i32 * 4),
        };
        if self.one_in(3) {
            let index = self.exact(Kind::Small);
            mem.index = Some((index, self.of(&[1, 2])));
        }
        mem
    }

    fn site(&mut self) -> SiteId {
        let mut args = Vec::new();
        for _ in 0..self.below(5) {
            args.push(match self.below(5) {
                0 => SiteArg::Fp(self.exact(Kind::F(FpWidth::D))),
                1 => SiteArg::Wide(self.rng.edge_u64()),
                2 => SiteArg::Addr(Sym(self.below(STATIC_COUNT) as u32)),
                _ => {
                    let w = self.width();
                    SiteArg::Int(self.val(w), w, self.one_in(2))
                }
            });
        }
        self.f.sites.push(Site {
            target: Sym(0),
            args,
            loc: None,
        });
        SiteId(self.f.sites.len() as u32 - 1)
    }

    /// Notes what a new register of this block holds, once nothing of the instruction
    /// can read it any more.
    fn push(&mut self, inst: Inst) {
        self.out.push(inst);
    }

    fn inst(&mut self) {
        let inst = match self.below(34) {
            0..=3 => {
                let kind = self.kind();
                let src = self.exact(kind);
                let src = match kind {
                    Kind::Int(_) if self.one_in(4) => Val::Imm(self.imm()),
                    _ => Val::V(src),
                };
                let dst = self.dst(kind);
                Inst::Mov { dst, src }
            }
            4..=7 => {
                let w = self.width();
                let op = self.of(AluOp::ALL);
                let (a, b) = (self.val(w), self.val(w));
                let dst = self.dst(Kind::Int(w));
                Inst::Alu { op, dst, a, b, w }
            }
            8 | 9 => {
                let w = self.width();
                let op = self.of(&[AluOp::Add, AluOp::Sub, AluOp::Mul]);
                let (a, b) = (self.val(w), self.val(w));
                let (signed, site) = (self.one_in(2), self.site());
                let dst = self.dst(Kind::Int(w));
                Inst::Checked {
                    op,
                    dst,
                    a,
                    b,
                    w,
                    signed,
                    site,
                }
            }
            10 => {
                let from = self.width();
                let src = self.int(from);
                let signed = self.one_in(2);
                let dst = self.dst(Kind::Int(Width::Q));
                Inst::Ext {
                    dst,
                    src,
                    from,
                    signed,
                }
            }
            11 | 12 => {
                let (mem, kind, w) = self.place();
                let dst = self.dst(kind);
                Inst::Load { dst, mem, w }
            }
            13 | 14 => {
                let (mem, kind, w) = self.place();
                let src = match kind {
                    Kind::Int(w) => self.val(w),
                    kind => Val::V(self.exact(kind)),
                };
                Inst::Store { mem, src, w }
            }
            15 => {
                let (mem, _, from) = self.place();
                let signed = self.one_in(2);
                let dst = self.dst(Kind::Int(Width::Q));
                Inst::LoadExt {
                    dst,
                    mem,
                    from,
                    signed,
                }
            }
            16 | 17 => {
                let base = self.home();
                let mem = Mem::at(base, self.below(4) as i32 * 8);
                let dst = self.dst(Kind::Ptr);
                Inst::Lea { dst, mem }
            }
            18 => {
                let w = self.width();
                let op = self.of(UnaryOp::ALL);
                let a = self.int(w);
                let dst = self.dst(Kind::Int(w));
                Inst::Unary { op, dst, a, w }
            }
            19 => {
                let w = self.width();
                let op = self.of(DivOp::ALL);
                let (a, signed) = (self.val(w), self.one_in(2));
                let b = match signed {
                    true => Val::Imm(1 + self.below(100) as i32),
                    false => {
                        let b = self.int(w);
                        let site = self.site();
                        self.push(Inst::Guard {
                            cc: Cond::E,
                            a: Val::V(b),
                            b: Val::Imm(0),
                            w,
                            site,
                        });
                        Val::V(b)
                    }
                };
                let dst = self.dst(Kind::Int(w));
                Inst::Div {
                    op,
                    dst,
                    a,
                    b,
                    w,
                    signed,
                }
            }
            20 => {
                let w = self.width();
                let op = self.of(ShiftOp::ALL);
                let a = self.val(w);
                let count = match self.one_in(2) {
                    true => Val::Imm(self.below(w.bits() as usize) as i32),
                    false => Val::V(self.exact(Kind::Small)),
                };
                let dst = self.dst(Kind::Int(w));
                Inst::Shift {
                    op,
                    dst,
                    a,
                    count,
                    w,
                }
            }
            21 => {
                let w = self.width();
                let (cc, a, b) = (self.of(&CONDS), self.val(w), self.val(w));
                let site = self.site();
                Inst::Guard { cc, a, b, w, site }
            }
            22 | 23 => {
                let w = self.width();
                let (cc, a, b) = (self.of(&CONDS), self.val(w), self.val(w));
                let dst = match a {
                    Val::V(v) if self.long.contains(&(v, Kind::Int(Width::B))) => v,
                    _ => self.dst(Kind::Int(Width::B)),
                };
                self.tested = Some(dst);
                Inst::Set { cc, dst, a, b, w }
            }
            24 | 25 => {
                let w = self.fp_width();
                let op = self.of(FpOp::ALL);
                let (a, b) = (self.exact(Kind::F(w)), self.exact(Kind::F(w)));
                let dst = self.dst(Kind::F(w));
                Inst::Fp { op, dst, a, b, w }
            }
            26 => {
                let w = self.fp_width();
                let (cc, a) = (self.of(FpCond::ALL), self.exact(Kind::F(w)));
                let b = self.exact(Kind::F(w));
                let dst = self.dst(Kind::Int(Width::B));
                Inst::FpSet { cc, dst, a, b, w }
            }
            27 => self.convert(),
            28 => self.bytes(),
            29 => self.atomic(),
            30 => self.asm(),
            _ => self.call(),
        };
        self.push(inst);
    }

    /// Memory with what it holds. A piece of a slot is read as it is written, but for
    /// one in ten.
    fn place(&mut self) -> (Mem, Kind, Width) {
        if self.pieces.is_empty() || self.one_in(3) {
            let mem = self.mem();
            if self.one_in(4) {
                let w = self.fp_width();
                let bytes = if w == FpWidth::S { Width::D } else { Width::Q };
                // What lies there is any number, or none.
                return (mem, Kind::F(w), bytes);
            }
            let w = self.width();
            return (mem, Kind::Int(w), w);
        }
        let pieces = self.pieces.clone();
        let (slot, (at, mut w)) = (self.of(&pieces), self.of(&PIECES));
        if self.one_in(10) {
            w = Width::B;
        }
        // One read as the other class than it is written.
        if self.one_in(12) && matches!(w, Width::D | Width::Q) {
            let kind = Kind::F(if w == Width::D {
                FpWidth::S
            } else {
                FpWidth::D
            });
            return (Mem::at(Base::Slot(slot), at), kind, w);
        }
        (Mem::at(Base::Slot(slot), at), Kind::Int(w), w)
    }

    /// Moves values of this block to where other blocks have them.
    fn leave(&mut self) {
        for _ in 0..self.below(4) {
            let long = self.long.clone();
            let (dst, kind) = self.of(&long);
            let found: Vec<VReg> = (self.short.iter())
                .filter(|(_, k)| *k == kind)
                .map(|(v, _)| *v)
                .collect();
            if !found.is_empty() {
                let src = Val::V(self.of(&found));
                self.push(Inst::Mov { dst, src });
            }
        }
    }

    fn convert(&mut self) -> Inst {
        let w = self.fp_width();
        match self.below(5) {
            0 => {
                let src = self.exact(Kind::F(w));
                let to = match w {
                    FpWidth::S => FpWidth::D,
                    FpWidth::D => FpWidth::S,
                };
                let dst = self.dst(Kind::F(to));
                Inst::FpConv { dst, src, from: w }
            }
            1 => {
                let a = self.exact(Kind::F(w));
                let dst = self.dst(Kind::F(w));
                Inst::Sqrt { dst, a, w }
            }
            2 => {
                let src = self.int(Width::Q);
                let signed = self.one_in(2);
                let dst = self.dst(Kind::F(w));
                Inst::IntToFp {
                    dst,
                    src,
                    signed,
                    w,
                }
            }
            3 => {
                let src = self.exact(Kind::F(w));
                let bits = if w == FpWidth::S { Width::D } else { Width::Q };
                let dst = self.dst(Kind::Int(bits));
                Inst::MovBits { dst, src, w }
            }
            _ => {
                let src = self.exact(Kind::F(w));
                let to = self.width();
                let (signed, site) = (self.one_in(2), self.site());
                let dst = self.dst(Kind::Int(to));
                Inst::FpToInt {
                    dst,
                    src,
                    from: w,
                    to,
                    signed,
                    site,
                }
            }
        }
    }

    fn bytes(&mut self) -> Inst {
        match self.below(4) {
            0 => Inst::Copy {
                dst: self.mem(),
                src: self.mem(),
                bytes: 1 + self.below(16) as u32,
            },
            1 => Inst::Fill {
                dst: self.mem(),
                byte: self.below(256) as u8,
                bytes: 1 + self.below(16) as u32,
            },
            2 => Inst::CopyDyn {
                dst: self.exact(Kind::Ptr),
                src: self.exact(Kind::Ptr),
                bytes: self.exact(Kind::Small),
                overlap: true,
            },
            _ => Inst::FillDyn {
                dst: self.exact(Kind::Ptr),
                byte: self.val(Width::B),
                bytes: self.exact(Kind::Small),
            },
        }
    }

    fn atomic(&mut self) -> Inst {
        let op = self.of(AtomicOp::ALL);
        let w = match op {
            AtomicOp::SetBit | AtomicOp::ClearBit => self.of(&[Width::W, Width::D, Width::Q]),
            _ => self.width(),
        };
        let mem = self.mem();
        let val = match op {
            AtomicOp::Xchg | AtomicOp::FetchAdd | AtomicOp::CmpXchg => Val::V(self.int(w)),
            _ => self.val(w),
        };
        let expected = (op == AtomicOp::CmpXchg).then(|| self.int(w));
        let dst = match op {
            AtomicOp::Add | AtomicOp::Sub | AtomicOp::And | AtomicOp::Or | AtomicOp::Xor => None,
            AtomicOp::Inc | AtomicOp::Dec | AtomicOp::SetBit | AtomicOp::ClearBit => {
                Some(self.dst(Kind::Int(Width::B)))
            }
            _ => Some(self.dst(Kind::Int(w))),
        };
        Inst::Atomic {
            op,
            dst,
            mem,
            val,
            expected,
            w,
        }
    }

    fn asm(&mut self) -> Inst {
        let mut regs = vec![
            Phys::G(Reg::Ax, Width::Q),
            Phys::G(Reg::Cx, Width::D),
            Phys::G(Reg::Dx, Width::B),
            Phys::G(Reg::Bx, Width::Q),
            Phys::G(Reg::Si, Width::W),
            Phys::G(Reg::Di, Width::Q),
            Phys::G(Reg::R12, Width::Q),
            Phys::X(Xmm::Xmm0),
            Phys::X(Xmm::Xmm9),
        ];
        let mut some = |m: &mut Self| {
            let count = m.below(3);
            let picked = (0..count).map(|_| regs.remove(m.below(regs.len())));
            picked.collect::<Vec<_>>()
        };
        let (ins, outs, clobbers) = (some(self), some(self), some(self));
        let kind = |p: &Phys| match p {
            Phys::G(_, w) => Kind::Int(*w),
            _ => Kind::F(FpWidth::D),
        };
        let ins: Vec<_> = ins.into_iter().map(|p| (p, self.exact(kind(&p)))).collect();
        let mut bound: Vec<(Phys, VReg)> = Vec::new();
        for p in outs {
            let v = self.dst(kind(&p));
            // Two outputs do not go to one register.
            if bound.iter().all(|(_, other)| *other != v) {
                bound.push((p, v));
            }
        }
        Inst::Asm(Box::new(Asm {
            text: "nop".to_owned(),
            ins,
            outs: bound,
            clobbers,
        }))
    }

    fn call(&mut self) -> Inst {
        let count = self.below(10);
        let mut args = Vec::new();
        for _ in 0..count {
            args.push(match self.below(8) {
                0 => Arg::None(self.of(&[Class::G, Class::X])),
                1 | 2 => Arg::Val(Val::V(self.exact(Kind::F(FpWidth::D)))),
                3 => Arg::Val(Val::Imm(self.imm())),
                4 => Arg::Val(Val::V(self.exact(Kind::Ptr))),
                _ => Arg::Val(Val::V(self.int(Width::Q))),
            });
        }
        let target = match self.below(4) {
            0 => {
                let v = self.f.vreg(Class::G);
                let mem = Mem::at(Base::Sym(Sym(1)), 0);
                self.push(Inst::Lea { dst: v, mem });
                Target::Ptr(v)
            }
            1 => Target::Mem(self.mem()),
            _ => Target::Sym(Sym(self.below(STATIC_COUNT) as u32)),
        };
        let ret = self.one_in(2).then(|| self.dst(Kind::Int(Width::Q)));
        Inst::Call {
            target,
            args,
            ret,
            loc: None,
        }
    }

    /// Ends a block with a jump to any of `blocks` but the first, or for good.
    fn end(&mut self, blocks: usize) {
        let to = |m: &mut Self| BlockId(1 + m.below(blocks - 1) as u32);
        let inst = match self.below(9) {
            _ if blocks == 1 => self.ret(),
            0 | 1 => self.ret(),
            2 if self.one_in(3) => Inst::Trap,
            2 | 3 => Inst::Jmp(to(self)),
            4 => {
                let w = self.fp_width();
                let (cc, a) = (self.of(FpCond::ALL), self.exact(Kind::F(w)));
                Inst::FpBranch {
                    cc,
                    a,
                    b: self.exact(Kind::F(w)),
                    w,
                    then_: to(self),
                    else_: to(self),
                }
            }
            // A test of a `bool`.
            5 | 6 => {
                let a = match self.tested {
                    Some(v) => v,
                    None => self.int(Width::B),
                };
                Inst::Branch {
                    cc: self.of(&[Cond::E, Cond::Ne]),
                    a: Val::V(a),
                    b: Val::Imm(0),
                    w: Width::B,
                    then_: to(self),
                    else_: to(self),
                }
            }
            _ => {
                let w = self.width();
                Inst::Branch {
                    cc: self.of(&CONDS),
                    a: self.val(w),
                    b: self.val(w),
                    w,
                    then_: to(self),
                    else_: to(self),
                }
            }
        };
        self.push(inst);
    }

    fn ret(&mut self) -> Inst {
        Inst::Ret(match self.below(3) {
            0 => None,
            1 => Some(self.exact(Kind::F(FpWidth::D))),
            _ => Some(self.int(Width::Q)),
        })
    }
}
