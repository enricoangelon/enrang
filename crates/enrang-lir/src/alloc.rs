//! The register allocators (ARCHITECTURE 7.4). A register has one location for its
//! whole life, from its first write to its last read.

use enrang_target::{CallConv, Reg, Xmm};

use crate::abi::{ArgLoc, assign};
use crate::inst::{Arg, Class, Inst, LirFn, Role, VReg, Val};
use crate::live::liveness;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum AllocMode {
    /// Everything in the frame.
    None,
    #[default]
    Linear,
    /// Any location that is allowed, by seed.
    Chaos(u64),
}

impl AllocMode {
    /// Reads `none`, `linear` or `chaos:<seed>`.
    pub fn parse(text: &str) -> Option<AllocMode> {
        match text {
            "none" => Some(AllocMode::None),
            "linear" => Some(AllocMode::Linear),
            _ => {
                let seed = text.strip_prefix("chaos:")?;
                Some(AllocMode::Chaos(seed.parse().ok()?))
            }
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Loc {
    G(Reg),
    X(Xmm),
    /// An 8-byte word of the frame.
    Spill(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Allocation {
    /// By register; `None` for one that nothing reads or writes in the body.
    pub locs: Vec<Option<Loc>>,
    pub spills: u32,
    /// What the function changes and must give back.
    pub saved: Vec<Reg>,
}

/// A location's bit: general registers first, then the SSE ones.
fn bit(loc: Loc) -> u32 {
    match loc {
        Loc::G(r) => 1 << r.number(),
        Loc::X(x) => 1 << (16 + x.number()),
        Loc::Spill(_) => 0,
    }
}

/// Where a register holds a value: positions `2i` for what instruction `i` reads and
/// `2i + 1` for what it writes, both ends included.
#[derive(Copy, Clone, Debug)]
struct Interval {
    vreg: VReg,
    start: u32,
    end: u32,
}

/// The positions of a function's instructions, and what each destroys.
struct Layout {
    intervals: Vec<Interval>,
    /// The registers that instruction `i` leaves changed, for those that destroy any.
    clobbers: Vec<(u32, u32)>,
    /// All of them together.
    any: u32,
}

fn layout(f: &LirFn, cc: &CallConv) -> Layout {
    let live = liveness(f);
    let mut range: Vec<Option<(u32, u32)>> = vec![None; f.vregs.len()];
    let mut touch = |v: VReg, at: u32| {
        let r = range[v.index()].get_or_insert((at, at));
        *r = (r.0.min(at), r.1.max(at));
    };
    let caller: u32 = (cc.alloc_caller.iter().map(|&r| bit(Loc::G(r))))
        .chain(cc.xmm_alloc.iter().map(|&x| bit(Loc::X(x))))
        .fold(0, |a, b| a | b);
    let mut clobbers = Vec::new();
    // Position 1 is where the parameters arrive.
    let mut i = 1;
    for (b, block) in f.blocks.iter().enumerate() {
        for v in live.enter[b].iter() {
            touch(v, 2 * i);
        }
        for inst in block {
            inst.walk(&mut |v, role| touch(*v, 2 * i + u32::from(role == Role::Def)));
            if let Some(site) = inst.site() {
                f.sites[site.index()].walk(&mut |v, _| touch(*v, 2 * i));
            }
            let (regs, calls) = inst.clobbers();
            let mask = (regs.iter().map(|&r| bit(Loc::G(r))))
                .chain(inst.xmm_clobbers().iter().map(|&x| bit(Loc::X(x))))
                .fold(if calls { caller } else { 0 }, |a, b| a | b);
            if mask != 0 {
                clobbers.push((i, mask));
            }
            i += 1;
        }
        for v in live.leave[b].iter() {
            touch(v, 2 * i - 1);
        }
    }
    for &p in &f.params {
        if let Some(r) = &mut range[p.index()] {
            r.0 = 1;
        }
    }
    let mut intervals: Vec<Interval> = range
        .iter()
        .enumerate()
        .filter_map(|(v, r)| {
            r.map(|(start, end)| Interval {
                vreg: VReg(v as u32),
                start,
                end,
            })
        })
        .collect();
    intervals.sort_by_key(|i| (i.start, i.vreg));
    let any = clobbers.iter().fold(0, |a, c| a | c.1);
    Layout {
        intervals,
        clobbers,
        any,
    }
}

impl Layout {
    /// The registers that something destroys while `i` holds its value.
    fn blocked(&self, i: &Interval) -> u32 {
        let from = self.clobbers.partition_point(|c| 2 * c.0 < i.start);
        let mut mask = 0;
        for &(at, regs) in &self.clobbers[from..] {
            if 2 * at + 1 > i.end || mask == self.any {
                break;
            }
            mask |= regs;
        }
        mask
    }
}

/// The registers of each class, in the order to try them.
fn choices(cc: &CallConv, class: Class) -> Vec<Loc> {
    match class {
        Class::G => (cc.alloc_caller.iter().chain(cc.alloc_callee))
            .map(|&r| Loc::G(r))
            .collect(),
        Class::X => cc.xmm_alloc.iter().map(|&x| Loc::X(x)).collect(),
    }
}

/// Words of the frame, each free again after what it held is no longer read.
#[derive(Default)]
struct Spills(Vec<u32>);

impl Spills {
    fn take(&mut self, i: &Interval) -> Loc {
        let word = match self.0.iter().position(|&end| end < i.start) {
            Some(word) => {
                self.0[word] = i.end;
                word
            }
            None => {
                self.0.push(i.end);
                self.0.len() - 1
            }
        };
        Loc::Spill(word as u32)
    }
}

/// The general values that are only made to be returned by the next instruction, which
/// the register that returns them can hold.
fn returned(f: &LirFn) -> Vec<bool> {
    let mut mentions = vec![0u32; f.vregs.len()];
    let mut paired = vec![0u32; f.vregs.len()];
    for block in &f.blocks {
        for inst in block {
            inst.walk(&mut |v, _| mentions[v.index()] += 1);
        }
        if let [.., made, Inst::Ret(Some(v))] = &block[..]
            && made.regs().contains(&(*v, Role::Def))
        {
            paired[v.index()] += 2;
        }
    }
    let sites = f.sites.iter();
    sites.for_each(|s| s.walk(&mut |v, _| mentions[v.index()] += 1));
    (0..f.vregs.len())
        .map(|v| f.vregs[v] == Class::G && mentions[v] > 0 && mentions[v] == paired[v])
        .collect()
}

pub fn allocate(f: &LirFn, cc: &CallConv, mode: AllocMode) -> Allocation {
    let mut layout = layout(f, cc);
    let mut out = Allocation {
        locs: vec![None; f.vregs.len()],
        ..Allocation::default()
    };
    match mode {
        AllocMode::None => {
            for i in &layout.intervals {
                out.locs[i.vreg.index()] = Some(Loc::Spill(out.spills));
                out.spills += 1;
            }
        }
        AllocMode::Linear | AllocMode::Chaos(_) => {
            let returned = returned(f);
            layout.intervals.retain(|i| {
                let direct = returned[i.vreg.index()];
                if direct {
                    out.locs[i.vreg.index()] = Some(Loc::G(cc.int_ret[0]));
                }
                !direct
            });
            match mode {
                AllocMode::Chaos(seed) => chaos(f, cc, &layout, seed, &mut out),
                _ => linear(f, cc, &layout, &mut out),
            }
        }
    }
    let named = f.blocks.iter().flatten().flat_map(|i| match i {
        Inst::Asm(_) => i.clobbers().0,
        _ => Vec::new(),
    });
    let given = out.locs.iter().filter_map(|l| match l {
        Some(Loc::G(r)) => Some(*r),
        _ => None,
    });
    let used: Vec<Reg> = given.chain(named).collect();
    out.saved = (cc.callee_saved.iter().copied())
        .filter(|r| used.contains(r) && cc.alloc_callee.contains(r))
        .collect();
    out
}

/// Where a register would save a move: the registers it is copied from and to, and
/// where the convention has it.
fn hints(f: &LirFn, cc: &CallConv) -> Vec<Vec<Result<Loc, VReg>>> {
    let mut hints = vec![Vec::new(); f.vregs.len()];
    let fixed = |loc: &ArgLoc| match *loc {
        ArgLoc::G(r) => Some(Loc::G(r)),
        ArgLoc::X(x) => Some(Loc::X(x)),
        ArgLoc::Stack(_) => None,
    };
    let (locs, _) = assign(cc, f.params.iter().map(|&p| f.class(p)));
    for (p, loc) in f.params.iter().zip(&locs) {
        hints[p.index()].extend(fixed(loc).map(Ok));
    }
    for inst in f.blocks.iter().flatten() {
        match inst {
            Inst::Mov {
                dst,
                src: Val::V(src),
            } => {
                hints[dst.index()].push(Err(*src));
                hints[src.index()].push(Err(*dst));
            }
            Inst::Call { args, .. } => {
                let classes = args.iter().map(|a| arg_class(f, a));
                let (locs, _) = assign(cc, classes);
                for (arg, loc) in args.iter().zip(&locs) {
                    if let Arg::Val(Val::V(v)) = arg {
                        hints[v.index()].extend(fixed(loc).map(Ok));
                    }
                }
            }
            _ => {}
        }
    }
    hints
}

/// The class of the parameter that an argument fills.
pub fn arg_class(f: &LirFn, arg: &Arg) -> Class {
    match arg {
        Arg::Val(Val::V(v)) => f.class(*v),
        Arg::Val(Val::Imm(_)) => Class::G,
        Arg::None(class) => *class,
    }
}

fn linear(f: &LirFn, cc: &CallConv, layout: &Layout, out: &mut Allocation) {
    let hints = hints(f, cc);
    let order = [choices(cc, Class::G), choices(cc, Class::X)];
    let mut spills = Spills::default();
    let mut active: Vec<(Interval, Loc)> = Vec::new();
    for i in &layout.intervals {
        active.retain(|(a, _)| a.end >= i.start);
        let blocked = layout.blocked(i);
        let taken = active.iter().fold(0, |m, (_, loc)| m | bit(*loc));
        let all = &order[f.class(i.vreg) as usize];
        let allowed = |loc: &Loc| all.contains(loc) && bit(*loc) & blocked == 0;
        let free = |loc: &Loc| allowed(loc) && bit(*loc) & taken == 0;
        let hinted = hints[i.vreg.index()].iter().filter_map(|h| match h {
            Ok(loc) => Some(*loc),
            Err(v) => out.locs[v.index()],
        });
        let chosen = hinted.chain(all.iter().copied()).find(free);
        let loc = chosen.unwrap_or_else(|| {
            // The one that is needed for longest gives way.
            let victim = (0..active.len())
                .filter(|&a| allowed(&active[a].1) && active[a].0.end > i.end)
                .max_by_key(|&a| (active[a].0.end, active[a].0.vreg));
            match victim {
                Some(a) => {
                    let (old, loc) = active.remove(a);
                    out.locs[old.vreg.index()] = Some(spills.take(&old));
                    loc
                }
                None => spills.take(i),
            }
        });
        out.locs[i.vreg.index()] = Some(loc);
        if bit(loc) != 0 {
            active.push((*i, loc));
        }
    }
    out.spills = spills.0.len() as u32;
}

fn chaos(f: &LirFn, cc: &CallConv, layout: &Layout, seed: u64, out: &mut Allocation) {
    let order = [choices(cc, Class::G), choices(cc, Class::X)];
    let mut state = f.name.bytes().fold(seed, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    // SplitMix64.
    let mut below = |n: usize| {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % n as u64) as usize
    };
    let mut spills = Spills::default();
    let mut active: Vec<(Interval, Loc)> = Vec::new();
    for i in &layout.intervals {
        active.retain(|(a, _)| a.end >= i.start);
        let not_free = (active.iter()).fold(layout.blocked(i), |m, (_, loc)| m | bit(*loc));
        let free: Vec<Loc> = (order[f.class(i.vreg) as usize].iter().copied())
            .filter(|&loc| bit(loc) & not_free == 0)
            .collect();
        // One in four goes to the frame though a register is free.
        let loc = if free.is_empty() || below(4) == 0 {
            spills.take(i)
        } else {
            free[below(free.len())]
        };
        out.locs[i.vreg.index()] = Some(loc);
        if bit(loc) != 0 {
            active.push((*i, loc));
        }
    }
    out.spills = spills.0.len() as u32;
}
