//! `--opt=1`: unreachable blocks and jumps to jumps go, copies are read at their
//! source and addresses where they are used, what is in the frame though nothing points
//! at it moves to a register, a comparison joins the branch that reads it, one of two
//! constants is decided, and what nothing reads goes.

use std::collections::HashMap;

use enrang_target::{Cond, Width};

use crate::inst::*;
use crate::live::{liveness, step};
use crate::slots::promote;

pub fn simplify(f: &mut LirFn) {
    thread_jumps(f);
    merge_blocks(f);
    propagate(f);
    // An address that nothing reads any more keeps nothing in the frame.
    while remove_dead(f) {}
    if promote(f) {
        propagate(f);
        while remove_dead(f) {}
    }
    make_in_place(f);
    thread_jumps(f);
    merge_blocks(f);
    order_blocks(f);
}

/// Sends a jump to a block that only jumps on to where that one goes, and returns
/// where the block it goes to does nothing else.
fn thread_jumps(f: &mut LirFn) {
    let next: Vec<Option<BlockId>> = (f.blocks.iter())
        .map(|b| match b[..] {
            [Inst::Jmp(to)] => Some(to),
            _ => None,
        })
        .collect();
    let end = |start: BlockId| {
        let mut at = start;
        for _ in 0..next.len() {
            match next[at.index()] {
                Some(to) => at = to,
                None => return at,
            }
        }
        // A loop of empty blocks.
        start
    };
    let returns: Vec<Option<Inst>> = (f.blocks.iter())
        .map(|b| match &b[..] {
            [ret @ Inst::Ret(_)] => Some(ret.clone()),
            _ => None,
        })
        .collect();
    for block in &mut f.blocks {
        if let Some(last) = block.last_mut() {
            for to in last.successors_mut() {
                *to = end(*to);
            }
            if let Inst::Jmp(to) = last
                && let Some(ret) = &returns[to.index()]
            {
                *last = ret.clone();
            }
            if let Inst::Branch { then_, else_, .. } | Inst::FpBranch { then_, else_, .. } = last
                && then_ == else_
            {
                *last = Inst::Jmp(*then_);
            }
        }
    }
}

/// Appends a block to the only one that jumps to it, drops those that nothing
/// reaches, and keeps the order of the rest.
fn merge_blocks(f: &mut LirFn) {
    let mut jumps = vec![0u32; f.blocks.len()];
    let mut reached = vec![false; f.blocks.len()];
    let mut work = vec![BlockId(0)];
    reached[0] = true;
    jumps[0] = 1;
    while let Some(b) = work.pop() {
        for to in f.blocks[b.index()].last().unwrap().successors() {
            jumps[to.index()] += 1;
            if !std::mem::replace(&mut reached[to.index()], true) {
                work.push(to);
            }
        }
    }
    for b in 0..f.blocks.len() {
        if !reached[b] {
            continue;
        }
        while let Some(&Inst::Jmp(to)) = f.blocks[b].last() {
            if jumps[to.index()] != 1 || to.index() == b {
                break;
            }
            f.blocks[b].pop();
            let tail = std::mem::take(&mut f.blocks[to.index()]);
            reached[to.index()] = false;
            f.blocks[b].extend(tail);
        }
    }
    let order = (0..f.blocks.len()).filter(|&b| reached[b]).collect();
    reorder(f, order);
}

/// Leaves the blocks that `order` lists, in that order.
fn reorder(f: &mut LirFn, order: Vec<usize>) {
    let mut numbers = vec![BlockId(0); f.blocks.len()];
    for (n, &b) in order.iter().enumerate() {
        numbers[b] = BlockId(n as u32);
    }
    let mut old = std::mem::take(&mut f.blocks);
    for b in order {
        let mut block = std::mem::take(&mut old[b]);
        for to in block.last_mut().unwrap().successors_mut() {
            *to = numbers[to.index()];
        }
        f.blocks.push(block);
    }
}

/// Puts after each block one that it goes to, where one is left, so that few jumps
/// are taken. Those that stop the program come last.
fn order_blocks(f: &mut LirFn) {
    let stops = |b: BlockId| matches!(f.blocks[b.index()].last(), Some(Inst::Trap));
    let mut placed = vec![false; f.blocks.len()];
    let mut order = Vec::new();
    let mut work = vec![BlockId(0)];
    let mut last = Vec::new();
    while let Some(b) = work.pop() {
        if std::mem::replace(&mut placed[b.index()], true) {
            continue;
        }
        order.push(b.index());
        let (end, on): (Vec<_>, Vec<_>) = (f.blocks[b.index()].last().unwrap().successors())
            .into_iter()
            .partition(|&to| stops(to));
        last.extend(end);
        work.extend(on.into_iter().rev());
    }
    for b in last {
        if !std::mem::replace(&mut placed[b.index()], true) {
            order.push(b.index());
        }
    }
    reorder(f, order);
}

/// Makes a value where it is copied to, when it is only made for that.
fn make_in_place(f: &mut LirFn) {
    let mut mentions = vec![0u32; f.vregs.len()];
    let mut mention = |v: &VReg, _| mentions[v.index()] += 1;
    f.blocks.iter().flatten().for_each(|i| i.walk(&mut mention));
    f.sites.iter().for_each(|s| s.walk(&mut mention));
    for &p in &f.params {
        mention(&p, Role::Def);
    }
    let LirFn { blocks, sites, .. } = f;
    for block in blocks {
        for i in 0..block.len() {
            let Inst::Mov {
                dst,
                src: Val::V(v),
            } = block[i]
            else {
                continue;
            };
            if mentions[v.index()] != 2 {
                continue;
            }
            let names = |inst: &Inst| {
                let mut found = false;
                inst.walk(&mut |r, _| found |= *r == dst);
                if let Some(site) = inst.site() {
                    sites[site.index()].walk(&mut |r, _| found |= *r == dst);
                }
                found
            };
            for j in (0..i).rev() {
                if block[j].regs().contains(&(v, Role::Def)) {
                    // An `asm` may have both as outputs.
                    if block[j].regs().contains(&(dst, Role::Def)) {
                        break;
                    }
                    block[j].walk_mut(&mut |r, role| {
                        if role == Role::Def && *r == v {
                            *r = dst;
                        }
                    });
                    block[i] = Inst::Mov {
                        dst,
                        src: Val::V(dst),
                    };
                    break;
                }
                if names(&block[j]) {
                    break;
                }
            }
        }
        let same = |i: &Inst| matches!(i, Inst::Mov { dst, src } if *src == Val::V(*dst));
        block.retain(|i| !same(i));
    }
}

/// What a register holds, while the registers it is told in keep their values.
#[derive(Clone, Copy)]
enum Known {
    Copy(Val),
    Addr(Mem),
    Cmp(Cond, Val, Val, Width),
    FpCmp(FpCond, VReg, VReg, FpWidth),
}

impl Known {
    fn mentions(&self, v: VReg) -> bool {
        match *self {
            Known::Copy(a) => a == Val::V(v),
            Known::Addr(m) => m.base == Base::V(v) || m.index.is_some_and(|(i, _)| i == v),
            Known::Cmp(_, a, b, _) => a == Val::V(v) || b == Val::V(v),
            Known::FpCmp(_, a, b, _) => a == v || b == v,
        }
    }
}

fn propagate(f: &mut LirFn) {
    let everywhere = everywhere(f);
    for block in &mut f.blocks {
        propagate_block(block, &mut f.sites, &everywhere);
    }
    // Without what a decided comparison leaves out.
    merge_blocks(f);
    drop_sites(f);
}

/// What registers that are written once hold, when it is the same all along: every read
/// comes after the write.
fn everywhere(f: &LirFn) -> HashMap<VReg, Known> {
    let mut writes = vec![0u32; f.vregs.len()];
    for inst in f.blocks.iter().flatten() {
        inst.walk(&mut |v, role| writes[v.index()] += u32::from(role == Role::Def));
    }
    let mut out = HashMap::new();
    for inst in f.blocks.iter().flatten() {
        let (dst, fact, same) = match *inst {
            Inst::Mov { dst, src } => {
                let same = match src {
                    Val::Imm(_) => true,
                    Val::V(v) => f.params.contains(&v) && writes[v.index()] == 0,
                };
                (dst, Known::Copy(src), same)
            }
            Inst::Lea { dst, mem } => {
                let same = matches!(mem.base, Base::Slot(_)) && mem.index.is_none();
                (dst, Known::Addr(mem), same)
            }
            _ => continue,
        };
        if same && writes[dst.index()] == 1 && !f.params.contains(&dst) {
            out.insert(dst, fact);
        }
    }
    out
}

/// What the registers hold at one place.
struct Facts<'a> {
    here: HashMap<VReg, Known>,
    everywhere: &'a HashMap<VReg, Known>,
}

impl Facts<'_> {
    fn get(&self, v: VReg) -> Option<&Known> {
        self.here.get(&v).or_else(|| self.everywhere.get(&v))
    }
}

fn propagate_block(block: &mut Vec<Inst>, sites: &mut [Site], everywhere: &HashMap<VReg, Known>) {
    let mut known = Facts {
        here: HashMap::new(),
        everywhere,
    };
    // The registers that something known mentions.
    let mut told: HashMap<VReg, Vec<VReg>> = HashMap::new();
    block.retain_mut(|inst| {
        read_sources(inst, sites, &known);
        fuse(inst, &known);
        if !decide(inst) {
            return false;
        }
        let mut defs = Vec::new();
        inst.walk(&mut |v, role| {
            if role == Role::Def {
                defs.push(*v);
            }
        });
        for d in &defs {
            known.here.remove(d);
            for holder in told.remove(d).unwrap_or_default() {
                if known.here.get(&holder).is_some_and(|k| k.mentions(*d)) {
                    known.here.remove(&holder);
                }
            }
        }
        let (dst, fact) = match *inst {
            Inst::Mov { dst, src } => (dst, Known::Copy(src)),
            // From the program counter an address takes more bytes than from a register.
            Inst::Lea { dst, mem } if !matches!(mem.base, Base::Sym(_)) => (dst, Known::Addr(mem)),
            Inst::Set { cc, dst, a, b, w } => (dst, Known::Cmp(cc, a, b, w)),
            Inst::FpSet { cc, dst, a, b, w } => (dst, Known::FpCmp(cc, a, b, w)),
            _ => return true,
        };
        // `v = v < 5` says nothing of the new `v`.
        if fact.mentions(dst) {
            return true;
        }
        let parts = match fact {
            Known::Copy(a) => [Some(a), None],
            Known::Addr(m) => {
                let base = match m.base {
                    Base::V(v) => Some(Val::V(v)),
                    _ => None,
                };
                [base, m.index.map(|(v, _)| Val::V(v))]
            }
            Known::Cmp(_, a, b, _) => [Some(a), Some(b)],
            Known::FpCmp(_, a, b, _) => [Some(Val::V(a)), Some(Val::V(b))],
        };
        for part in parts.into_iter().flatten() {
            if let Val::V(v) = part {
                told.entry(v).or_default().push(dst);
            }
        }
        known.here.insert(dst, fact);
        true
    });
}

/// Reads each copy at its source.
fn read_sources(inst: &mut Inst, sites: &mut [Site], known: &Facts<'_>) {
    let source = |v: VReg| match known.get(v) {
        Some(Known::Copy(src)) => Some(*src),
        _ => None,
    };
    let val = |v: &mut Val| {
        if let Val::V(r) = *v
            && let Some(src) = source(r)
        {
            *v = src;
        }
    };
    // A constant can stand only where a `Val` does.
    let reg = |v: &mut VReg, role: Role| {
        if role == Role::Use
            && let Some(Val::V(src)) = source(*v)
        {
            *v = src;
        }
    };
    let mem = |m: &mut Mem| {
        if let Base::V(v) = m.base
            && let Some(Known::Addr(at)) = known.get(v)
            && (m.index.is_none() || at.index.is_none())
            && let Some(disp) = at.disp.checked_add(m.disp)
        {
            *m = Mem {
                base: at.base,
                index: m.index.or(at.index),
                disp,
            };
        }
        if let Some((v, scale)) = m.index
            && let Some(Val::Imm(i)) = source(v)
            && let Some(disp) = i.checked_mul(i32::from(scale))
            && let Some(disp) = m.disp.checked_add(disp)
        {
            m.index = None;
            m.disp = disp;
        }
    };
    inst.walk_mut(&mut |v, role| reg(v, role));
    match inst {
        Inst::Mov { src, .. } => val(src),
        Inst::Load { mem: m, .. } | Inst::LoadExt { mem: m, .. } | Inst::Lea { mem: m, .. } => {
            mem(m);
        }
        Inst::Store { mem: m, src, .. } => {
            mem(m);
            val(src);
        }
        Inst::Alu { a, b, .. }
        | Inst::Checked { a, b, .. }
        | Inst::Div { a, b, .. }
        | Inst::Set { a, b, .. }
        | Inst::Guard { a, b, .. }
        | Inst::Branch { a, b, .. }
        | Inst::Shift { a, count: b, .. } => {
            val(a);
            val(b);
        }
        Inst::Copy { dst, src, .. } => {
            mem(dst);
            mem(src);
        }
        Inst::Fill { dst, .. } => mem(dst),
        Inst::FillDyn { byte, .. } => val(byte),
        Inst::Atomic { mem: m, val: v, .. } => {
            mem(m);
            val(v);
        }
        Inst::Call { target, args, .. } => {
            if let Target::Mem(m) = target {
                mem(m);
            }
            for arg in args {
                if let Arg::Val(v) = arg {
                    val(v);
                }
            }
        }
        _ => {}
    }
    if let Some(site) = inst.site() {
        let site = &mut sites[site.index()];
        site.walk_mut(&mut |v, role| reg(v, role));
        for arg in &mut site.args {
            if let SiteArg::Int(v, ..) = arg {
                val(v);
            }
        }
    }
}

/// Puts the comparison that made a `bool` in place of a test of the `bool`.
fn fuse(inst: &mut Inst, known: &Facts<'_>) {
    let (cc, a, b, w) = match *inst {
        Inst::Set { cc, a, b, w, .. }
        | Inst::Guard { cc, a, b, w, .. }
        | Inst::Branch { cc, a, b, w, .. } => (cc, a, b, w),
        _ => return,
    };
    let (Val::V(v), Val::Imm(0), Width::B, Cond::E | Cond::Ne) = (a, b, w, cc) else {
        return;
    };
    let holds = cc == Cond::Ne;
    match known.get(v) {
        Some(&Known::Cmp(old, x, y, old_w)) => {
            let new = if holds { old } else { old.negated() };
            match inst {
                Inst::Set { cc, a, b, w, .. }
                | Inst::Guard { cc, a, b, w, .. }
                | Inst::Branch { cc, a, b, w, .. } => {
                    (*cc, *a, *b, *w) = (new, x, y, old_w);
                }
                _ => {}
            }
        }
        Some(&Known::FpCmp(cc, a, b, w)) => {
            if let Inst::Branch { then_, else_, .. } = *inst {
                let (then_, else_) = if holds {
                    (then_, else_)
                } else {
                    (else_, then_)
                };
                *inst = Inst::FpBranch {
                    cc,
                    a,
                    b,
                    w,
                    then_,
                    else_,
                };
            }
        }
        _ => {}
    }
}

/// Decides a comparison of two constants. Returns whether the instruction stays: a
/// check that cannot fail does not.
fn decide(inst: &mut Inst) -> bool {
    let (Inst::Set { cc, a, b, w, .. }
    | Inst::Guard { cc, a, b, w, .. }
    | Inst::Branch { cc, a, b, w, .. }) = *inst
    else {
        return true;
    };
    let (Val::Imm(a), Val::Imm(b)) = (a, b) else {
        return true;
    };
    let Some(holds) = holds(cc, a, b, w) else {
        return true;
    };
    match *inst {
        Inst::Set { dst, .. } => {
            let src = Val::Imm(holds.into());
            *inst = Inst::Mov { dst, src };
        }
        Inst::Branch { then_, else_, .. } => {
            *inst = Inst::Jmp(if holds { then_ } else { else_ });
        }
        _ => return holds,
    }
    true
}

/// Whether `a cc b` holds in the low `w` of the two, for a `cc` that compares.
fn holds(cc: Cond, a: i32, b: i32, w: Width) -> Option<bool> {
    // At the top, where the sign of the narrow value is that of the whole.
    let top = |v: i32| i64::from(v) << (64 - w.bits());
    let (a, b) = (top(a), top(b));
    let (ua, ub) = (a as u64, b as u64);
    Some(match cc {
        Cond::E => a == b,
        Cond::Ne => a != b,
        Cond::B => ua < ub,
        Cond::Ae => ua >= ub,
        Cond::Be => ua <= ub,
        Cond::A => ua > ub,
        Cond::L => a < b,
        Cond::Ge => a >= b,
        Cond::Le => a <= b,
        Cond::G => a > b,
        _ => return None,
    })
}

/// Drops the sites that no check goes to any more.
fn drop_sites(f: &mut LirFn) {
    let mut numbers = vec![None; f.sites.len()];
    let mut sites = Vec::new();
    for inst in f.blocks.iter_mut().flatten() {
        if let Some(site) = inst.site_mut() {
            let old = site.index();
            *site = *numbers[old].get_or_insert_with(|| {
                sites.push(f.sites[old].clone());
                SiteId(sites.len() as u32 - 1)
            });
        }
    }
    f.sites = sites;
}

/// Whether anything went.
fn remove_dead(f: &mut LirFn) -> bool {
    let live = liveness(f);
    let mut changed = false;
    for b in 0..f.blocks.len() {
        let mut live = live.leave[b].clone();
        let mut keep = vec![true; f.blocks[b].len()];
        for (i, inst) in f.blocks[b].iter().enumerate().rev() {
            let from_frame = matches!(
                inst,
                Inst::Load { mem, .. } | Inst::LoadExt { mem, .. }
                    if matches!(mem.base, Base::Slot(_)) && mem.index.is_none()
            );
            let mut wanted = !(inst.is_pure() || from_frame);
            inst.walk(&mut |v, role| wanted |= role == Role::Def && live.contains(*v));
            if let Inst::Mov { dst, src } = inst {
                wanted &= *src != Val::V(*dst);
            }
            if wanted {
                step(f, inst, &mut live);
            } else {
                keep[i] = false;
                changed = true;
            }
        }
        let mut keep = keep.into_iter();
        f.blocks[b].retain(|_| keep.next().unwrap());
    }
    changed
}
