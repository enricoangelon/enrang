//! Runs a function of the LIR, with its values where the function has them, or where an
//! allocator puts them. What an instruction leaves undefined is noise, different in each
//! run, and so is every register that something destroys: two runs that tell the same
//! depend on none of it.

use enrang_lir::*;
use enrang_target::{CallConv, Reg, Xmm};
use enrang_testkit::{Rng, Xoshiro256};

/// What others see of a run.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Call(u64, Vec<Told>),
    Asm(String, Vec<u64>),
    Panic(Sym, Vec<u64>),
    /// What it returned, and what its statics hold.
    Return(Option<u64>, Vec<u8>),
    Trap,
}

/// An argument: its value, or, for the address of a slot, what lies there.
#[derive(Clone, Debug, PartialEq)]
pub enum Told {
    Value(u64),
    Bytes(Vec<u8>),
}

/// Where statics and slots lie, each in a page of its own.
pub const STATICS: u64 = 0x5_0000_0000;
const SLOTS: u64 = 0x7_0000_0000;
const PAGE: u64 = 0x1000;
/// How many statics a function may name, and the bytes of each.
pub const STATIC_COUNT: usize = 3;
pub const ROOM: usize = 64;

pub struct Machine<'a> {
    f: &'a LirFn,
    cc: &'a CallConv,
    places: Option<&'a Allocation>,
    /// By virtual register; or 16 general ones, 16 of SSE, and the frame's words.
    values: Vec<u64>,
    statics: Vec<u8>,
    slots: Vec<Vec<u8>>,
    noise: Xoshiro256,
    events: Vec<Event>,
}

/// What happens after an instruction.
enum Next {
    On,
    Block(BlockId),
    End,
}

fn mask(v: u64, w: Width) -> u64 {
    v & (u64::MAX >> (64 - w.bits()))
}

fn extend(v: u64, w: Width, signed: bool) -> u64 {
    let by = 64 - w.bits();
    match signed {
        true => ((v << by) as i64 >> by) as u64,
        false => mask(v, w),
    }
}

fn wide(v: u64, w: Width, signed: bool) -> i128 {
    match signed {
        true => i128::from(extend(v, w, true) as i64),
        false => i128::from(mask(v, w)),
    }
}

fn holds(cc: Cond, a: u64, b: u64, w: Width) -> bool {
    let (ua, ub) = (wide(a, w, false), wide(b, w, false));
    let (sa, sb) = (wide(a, w, true), wide(b, w, true));
    match cc {
        Cond::E => ua == ub,
        Cond::Ne => ua != ub,
        Cond::B => ua < ub,
        Cond::Ae => ua >= ub,
        Cond::Be => ua <= ub,
        Cond::A => ua > ub,
        Cond::L => sa < sb,
        Cond::Ge => sa >= sb,
        Cond::Le => sa <= sb,
        Cond::G => sa > sb,
        _ => panic!("no comparison asks for {cc:?}"),
    }
}

fn hash(parts: impl IntoIterator<Item = u64>) -> u64 {
    parts.into_iter().fold(0xcbf2_9ce4_8422_2325, |h, p| {
        (h ^ p).wrapping_mul(0x0000_0100_0000_01b3).rotate_left(17)
    })
}

fn float(bits: u64, w: FpWidth) -> f64 {
    match w {
        FpWidth::S => f64::from(f32::from_bits(bits as u32)),
        FpWidth::D => f64::from_bits(bits),
    }
}

impl Machine<'_> {
    /// Runs `f` on `args` for `steps` instructions at most, and returns what it told.
    pub fn run(
        f: &LirFn,
        cc: &CallConv,
        places: Option<&Allocation>,
        args: &[u64],
        seed: u64,
        steps: usize,
    ) -> Vec<Event> {
        let mut noise = Xoshiro256::new(seed);
        let count = places.map_or(f.vregs.len(), |a| 32 + a.spills as usize);
        let mut m = Machine {
            f,
            cc,
            places,
            values: (0..count).map(|_| noise.next_u64()).collect(),
            statics: (0..STATIC_COUNT * ROOM).map(|i| i as u8).collect(),
            slots: (f.slots.iter())
                .map(|s| (0..s.size).map(|_| noise.next_u64() as u8).collect())
                .collect(),
            noise,
            events: Vec::new(),
        };
        for (&p, &arg) in f.params.iter().zip(args) {
            if places.is_none_or(|a| a.locs[p.index()].is_some()) {
                m.set(p, arg);
            }
        }
        let (mut block, mut at) = (0, 0);
        for _ in 0..steps {
            match m.step(&f.blocks[block][at]) {
                Next::On => at += 1,
                Next::Block(b) => (block, at) = (b.index(), 0),
                Next::End => break,
            }
        }
        m.events
    }

    fn place(&self, v: VReg) -> usize {
        let Some(a) = self.places else {
            return v.index();
        };
        match a.locs[v.index()] {
            Some(Loc::G(r)) => usize::from(r.number()),
            Some(Loc::X(x)) => 16 + usize::from(x.number()),
            Some(Loc::Spill(word)) => {
                assert!(word < a.spills, "a word outside the frame");
                32 + word as usize
            }
            None => panic!("{v} is used and has no place"),
        }
    }

    fn get(&self, v: VReg) -> u64 {
        self.values[self.place(v)]
    }

    fn set(&mut self, v: VReg, value: u64) {
        let at = self.place(v);
        self.values[at] = value;
    }

    /// Sets the low bits of `v`; the others are noise.
    fn set_low(&mut self, v: VReg, value: u64, w: Width) {
        let noise = self.noise.next_u64();
        self.set(v, mask(value, w) | (noise & !mask(u64::MAX, w)));
    }

    fn set_float(&mut self, v: VReg, value: f64, w: FpWidth) {
        // The bits of a NaN are not told apart.
        let value = if value.is_nan() { f64::NAN } else { value };
        match w {
            FpWidth::S => self.set_low(v, u64::from((value as f32).to_bits()), Width::D),
            FpWidth::D => self.set(v, value.to_bits()),
        }
    }

    fn val(&self, v: Val) -> u64 {
        match v {
            Val::V(v) => self.get(v),
            Val::Imm(i) => i64::from(i) as u64,
        }
    }

    fn address(&self, m: &Mem) -> u64 {
        let base = match m.base {
            Base::V(v) => self.get(v),
            Base::Slot(s) => SLOTS + PAGE * u64::from(s.0),
            Base::Sym(s) => STATICS + PAGE * u64::from(s.0),
        };
        let index = m
            .index
            .map_or(0, |(v, scale)| self.get(v).wrapping_mul(u64::from(scale)));
        base.wrapping_add(index)
            .wrapping_add_signed(i64::from(m.disp))
    }

    fn bytes(&mut self, at: u64, count: usize) -> &mut [u8] {
        let offset = (at % PAGE) as usize;
        let page = (at / PAGE) as usize;
        let from = match at {
            SLOTS.. => &mut self.slots[page - (SLOTS / PAGE) as usize][..],
            _ => {
                let n = page - (STATICS / PAGE) as usize;
                &mut self.statics[n * ROOM..(n + 1) * ROOM]
            }
        };
        &mut from[offset..offset + count]
    }

    fn load(&mut self, at: u64, w: Width) -> u64 {
        let mut out = [0; 8];
        let count = w.bytes() as usize;
        out[..count].copy_from_slice(self.bytes(at, count));
        u64::from_le_bytes(out)
    }

    fn store(&mut self, at: u64, value: u64, w: Width) {
        let count = w.bytes() as usize;
        let bytes = value.to_le_bytes();
        self.bytes(at, count).copy_from_slice(&bytes[..count]);
    }

    /// Makes noise of what an instruction does not leave as it was, once it has read
    /// its operands.
    fn destroy(&mut self, inst: &Inst) {
        if self.places.is_none() {
            return;
        }
        let g = |r: &Reg| usize::from(r.number());
        let x = |x: &Xmm| 16 + usize::from(x.number());
        let (regs, calls) = inst.clobbers();
        let mut gone: Vec<usize> = self.cc.scratch.iter().chain(&regs).map(g).collect();
        gone.extend(
            self.cc
                .xmm_scratch
                .iter()
                .chain(&inst.xmm_clobbers())
                .map(x),
        );
        if calls {
            gone.extend(self.cc.alloc_caller.iter().map(g));
            gone.extend(self.cc.xmm_alloc.iter().map(x));
        }
        for at in gone {
            self.values[at] = self.noise.next_u64();
        }
    }

    fn panic(&mut self, site: SiteId) -> Next {
        let site = &self.f.sites[site.index()];
        let args = site.args.iter().map(|arg| match *arg {
            SiteArg::Int(v, w, signed) => extend(self.val(v), w, signed),
            SiteArg::Fp(v) => self.get(v),
            SiteArg::Wide(i) => i,
            SiteArg::Addr(s) => u64::from(s.0),
        });
        let event = Event::Panic(site.target, args.collect());
        self.events.push(event);
        Next::End
    }

    fn step(&mut self, inst: &Inst) -> Next {
        match *inst {
            Inst::Mov { dst, src } => {
                let v = self.val(src);
                self.destroy(inst);
                self.set(dst, v);
            }
            Inst::MovImm64 { dst, imm } => {
                self.destroy(inst);
                self.set(dst, imm);
            }
            Inst::MovBits { dst, src, w } => {
                let v = self.get(src);
                self.destroy(inst);
                let w = if w == FpWidth::S { Width::D } else { Width::Q };
                self.set_low(dst, v, w);
            }
            Inst::Ext {
                dst,
                src,
                from,
                signed,
            } => {
                let v = extend(self.get(src), from, signed);
                self.destroy(inst);
                self.set(dst, v);
            }
            Inst::Load { dst, ref mem, w } => {
                let v = self.load(self.address(mem), w);
                self.destroy(inst);
                self.set_low(dst, v, w);
            }
            Inst::LoadExt {
                dst,
                ref mem,
                from,
                signed,
            } => {
                let v = self.load(self.address(mem), from);
                self.destroy(inst);
                self.set(dst, extend(v, from, signed));
            }
            Inst::Store { ref mem, src, w } => {
                self.store(self.address(mem), self.val(src), w);
                self.destroy(inst);
            }
            Inst::Lea { dst, ref mem } => {
                let v = self.address(mem);
                self.destroy(inst);
                self.set(dst, v);
            }
            Inst::Alu { op, dst, a, b, w } => {
                let v = alu(op, self.val(a), self.val(b));
                self.destroy(inst);
                self.set_low(dst, v, w);
            }
            Inst::Unary { op, dst, a, w } => {
                let v = match op {
                    UnaryOp::Neg => self.get(a).wrapping_neg(),
                    UnaryOp::Not => !self.get(a),
                };
                self.destroy(inst);
                self.set_low(dst, v, w);
            }
            Inst::Checked {
                op,
                dst,
                a,
                b,
                w,
                signed,
                site,
            } => {
                let (x, y) = (self.val(a), self.val(b));
                let (wx, wy) = (wide(x, w, signed), wide(y, w, signed));
                let exact = match op {
                    AluOp::Add => wx + wy,
                    AluOp::Sub => wx - wy,
                    // Too large for an `i128` is too large.
                    _ => wx.checked_mul(wy).unwrap_or(i128::MAX),
                };
                if exact != wide(exact as u64, w, signed) {
                    return self.panic(site);
                }
                self.destroy(inst);
                self.set_low(dst, exact as u64, w);
            }
            Inst::Div {
                op,
                dst,
                a,
                b,
                w,
                signed,
            } => {
                let a = wide(self.val(a), w, signed);
                let b = wide(self.val(b), w, signed);
                let v = if op == DivOp::Quot { a / b } else { a % b };
                self.destroy(inst);
                self.set_low(dst, v as u64, w);
            }
            Inst::Shift {
                op,
                dst,
                a,
                count,
                w,
            } => {
                let count = mask(self.val(count), Width::B);
                assert!(count < u64::from(w.bits()), "a shift by {count}");
                let v = match op {
                    ShiftOp::Shl => self.val(a) << count,
                    ShiftOp::Shr => mask(self.val(a), w) >> count,
                    ShiftOp::Sar => (extend(self.val(a), w, true) as i64 >> count) as u64,
                };
                self.destroy(inst);
                self.set_low(dst, v, w);
            }
            Inst::Guard { cc, a, b, w, site } => {
                if holds(cc, self.val(a), self.val(b), w) {
                    return self.panic(site);
                }
                self.destroy(inst);
            }
            Inst::Set { cc, dst, a, b, w } => {
                let v = holds(cc, self.val(a), self.val(b), w);
                self.destroy(inst);
                self.set_low(dst, u64::from(v), Width::B);
            }
            Inst::Fp { op, dst, a, b, w } => {
                let (a, b) = (float(self.get(a), w), float(self.get(b), w));
                let v = match op {
                    FpOp::Add => a + b,
                    FpOp::Sub => a - b,
                    FpOp::Mul => a * b,
                    FpOp::Div => a / b,
                };
                self.destroy(inst);
                self.set_float(dst, v, w);
            }
            Inst::Sqrt { dst, a, w } => {
                let v = float(self.get(a), w).sqrt();
                self.destroy(inst);
                self.set_float(dst, v, w);
            }
            Inst::FpSet { cc, dst, a, b, w } => {
                let v = fp_holds(cc, float(self.get(a), w), float(self.get(b), w));
                self.destroy(inst);
                self.set_low(dst, u64::from(v), Width::B);
            }
            Inst::FpConv { dst, src, from } => {
                let v = float(self.get(src), from);
                let to = match from {
                    FpWidth::S => FpWidth::D,
                    FpWidth::D => FpWidth::S,
                };
                self.destroy(inst);
                self.set_float(dst, v, to);
            }
            Inst::IntToFp {
                dst,
                src,
                signed,
                w,
            } => {
                let v = self.get(src);
                self.destroy(inst);
                let bits = match (w, signed) {
                    (FpWidth::S, true) => u64::from((v as i64 as f32).to_bits()),
                    (FpWidth::S, false) => u64::from((v as f32).to_bits()),
                    (FpWidth::D, true) => (v as i64 as f64).to_bits(),
                    (FpWidth::D, false) => (v as f64).to_bits(),
                };
                let w = if w == FpWidth::S { Width::D } else { Width::Q };
                self.set_low(dst, bits, w);
            }
            Inst::FpToInt {
                dst,
                src,
                from,
                to,
                signed,
                site,
            } => {
                let v = float(self.get(src), from).trunc();
                let int = v as i128;
                if v.is_nan() || int != wide(int as u64, to, signed) {
                    return self.panic(site);
                }
                self.destroy(inst);
                self.set_low(dst, int as u64, to);
            }
            Inst::Copy {
                ref dst,
                ref src,
                bytes,
            } => {
                let (to, from) = (self.address(dst), self.address(src));
                let copied = self.bytes(from, bytes as usize).to_vec();
                self.bytes(to, bytes as usize).copy_from_slice(&copied);
                self.destroy(inst);
            }
            Inst::CopyDyn {
                dst, src, bytes, ..
            } => {
                let (to, from) = (self.get(dst), self.get(src));
                let bytes = self.get(bytes) as usize;
                let copied = self.bytes(from, bytes).to_vec();
                self.bytes(to, bytes).copy_from_slice(&copied);
                self.destroy(inst);
            }
            Inst::Fill {
                ref dst,
                byte,
                bytes,
            } => {
                let at = self.address(dst);
                self.bytes(at, bytes as usize).fill(byte);
                self.destroy(inst);
            }
            Inst::FillDyn { dst, byte, bytes } => {
                let (at, byte) = (self.get(dst), self.val(byte) as u8);
                let bytes = self.get(bytes) as usize;
                self.bytes(at, bytes).fill(byte);
                self.destroy(inst);
            }
            Inst::Atomic {
                op,
                dst,
                ref mem,
                val,
                expected,
                w,
            } => {
                let at = self.address(mem);
                let (old, v) = (self.load(at, w), self.val(val));
                let bit = 1u64 << (v % u64::from(w.bits()));
                let same = expected.is_some_and(|e| mask(self.get(e), w) == old);
                let new = match op {
                    AtomicOp::Xchg => v,
                    AtomicOp::Add | AtomicOp::FetchAdd => old.wrapping_add(v),
                    AtomicOp::Sub => old.wrapping_sub(v),
                    AtomicOp::And => old & v,
                    AtomicOp::Or => old | v,
                    AtomicOp::Xor => old ^ v,
                    AtomicOp::Inc => old.wrapping_add(1),
                    AtomicOp::Dec => old.wrapping_sub(1),
                    AtomicOp::SetBit => old | bit,
                    AtomicOp::ClearBit => old & !bit,
                    AtomicOp::CmpXchg => {
                        if same {
                            v
                        } else {
                            old
                        }
                    }
                };
                self.store(at, new, w);
                self.destroy(inst);
                if let Some(dst) = dst {
                    match op {
                        AtomicOp::Inc | AtomicOp::Dec => {
                            self.set_low(dst, u64::from(mask(new, w) == 0), Width::B);
                        }
                        AtomicOp::SetBit | AtomicOp::ClearBit => {
                            self.set_low(dst, u64::from(old & bit != 0), Width::B);
                        }
                        _ => self.set_low(dst, old, w),
                    }
                }
            }
            Inst::Fence => self.destroy(inst),
            Inst::Call {
                ref target,
                ref args,
                ret,
                ..
            } => {
                let target = match target {
                    Target::Sym(s) => STATICS + PAGE * u64::from(s.0),
                    Target::Ptr(v) => self.get(*v),
                    Target::Mem(m) => self.load(self.address(m), Width::Q),
                };
                let given: Vec<u64> = (args.iter())
                    .filter_map(|a| match a {
                        Arg::Val(v) => Some(self.val(*v)),
                        Arg::None(_) => None,
                    })
                    .collect();
                let mut told = Vec::new();
                for &v in &given {
                    let slot = (SLOTS..SLOTS + PAGE * self.slots.len() as u64).contains(&v);
                    told.push(match slot {
                        true => Told::Bytes(self.bytes(v, 16).to_vec()),
                        false => Told::Value(v),
                    });
                }
                let parts = told.iter().map(|t| match t {
                    Told::Value(v) => *v,
                    Told::Bytes(b) => hash(b.iter().map(|&b| u64::from(b))),
                });
                let result = hash([target].into_iter().chain(parts));
                // The callee writes where it is pointed to, and to a static.
                for (&v, told) in given.iter().zip(&told) {
                    if let Told::Bytes(_) = told {
                        self.store(v + 8, result.rotate_left(9), Width::Q);
                    }
                }
                self.store(STATICS, result.rotate_left(23), Width::Q);
                self.events.push(Event::Call(target, told));
                self.destroy(inst);
                if let Some(dst) = ret {
                    self.set(dst, result >> 1);
                }
            }
            Inst::Asm(ref asm) => {
                let width = |p: &Phys| match p {
                    Phys::G(_, w) => *w,
                    Phys::High(_) => Width::B,
                    Phys::X(_) => Width::Q,
                };
                let ins: Vec<u64> = (asm.ins.iter())
                    .map(|(p, v)| mask(self.get(*v), width(p)))
                    .collect();
                let result = hash(ins.iter().copied());
                self.events.push(Event::Asm(asm.text.clone(), ins));
                self.destroy(inst);
                for (n, (p, v)) in asm.outs.iter().enumerate() {
                    self.set_low(*v, hash([result, n as u64]) >> 1, width(p));
                }
            }
            Inst::Jmp(b) => return Next::Block(b),
            Inst::Branch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => {
                let to = holds(cc, self.val(a), self.val(b), w);
                self.destroy(inst);
                return Next::Block(if to { then_ } else { else_ });
            }
            Inst::FpBranch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => {
                let to = fp_holds(cc, float(self.get(a), w), float(self.get(b), w));
                self.destroy(inst);
                return Next::Block(if to { then_ } else { else_ });
            }
            Inst::Ret(v) => {
                let event = Event::Return(v.map(|v| self.get(v)), self.statics.clone());
                self.events.push(event);
                return Next::End;
            }
            Inst::Trap => {
                self.events.push(Event::Trap);
                return Next::End;
            }
        }
        Next::On
    }
}

fn alu(op: AluOp, a: u64, b: u64) -> u64 {
    match op {
        AluOp::Add => a.wrapping_add(b),
        AluOp::Sub => a.wrapping_sub(b),
        AluOp::And => a & b,
        AluOp::Or => a | b,
        AluOp::Xor => a ^ b,
        AluOp::Mul => a.wrapping_mul(b),
    }
}

fn fp_holds(cc: FpCond, a: f64, b: f64) -> bool {
    match cc {
        FpCond::Eq => a == b,
        FpCond::Ne => a != b,
        FpCond::Lt => a < b,
        FpCond::Le => a <= b,
        FpCond::Gt => a > b,
        FpCond::Ge => a >= b,
    }
}
