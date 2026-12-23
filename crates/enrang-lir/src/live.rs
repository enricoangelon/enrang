//! Which registers hold a value that is still read.

use crate::inst::{Inst, LirFn, Role, VReg};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitSet(Vec<u64>);

impl BitSet {
    fn new(bits: usize) -> BitSet {
        BitSet(vec![0; bits.div_ceil(64)])
    }

    pub fn contains(&self, v: VReg) -> bool {
        self.0[v.index() / 64] >> (v.index() % 64) & 1 != 0
    }

    pub fn insert(&mut self, v: VReg) {
        self.0[v.index() / 64] |= 1 << (v.index() % 64);
    }

    pub fn remove(&mut self, v: VReg) {
        self.0[v.index() / 64] &= !(1 << (v.index() % 64));
    }

    /// Whether anything was added.
    fn union(&mut self, other: &BitSet) -> bool {
        let mut grew = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            grew |= *b & !*a != 0;
            *a |= *b;
        }
        grew
    }

    pub fn iter(&self) -> impl Iterator<Item = VReg> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &word)| {
            (0..64)
                .filter(move |b| word >> b & 1 != 0)
                .map(move |b| VReg((i * 64 + b) as u32))
        })
    }
}

pub struct Liveness {
    /// What is live where each block begins and ends.
    pub enter: Vec<BitSet>,
    pub leave: Vec<BitSet>,
}

/// Moves `live` from after `inst` to before it.
pub fn step(f: &LirFn, inst: &Inst, live: &mut BitSet) {
    inst.walk(&mut |v, role| {
        if role == Role::Def {
            live.remove(*v);
        }
    });
    inst.walk(&mut |v, role| {
        if role == Role::Use {
            live.insert(*v);
        }
    });
    if let Some(site) = inst.site() {
        f.sites[site.index()].walk(&mut |v, _| live.insert(*v));
    }
}

pub fn liveness(f: &LirFn) -> Liveness {
    let empty = BitSet::new(f.vregs.len());
    let mut out = Liveness {
        enter: vec![empty.clone(); f.blocks.len()],
        leave: vec![empty; f.blocks.len()],
    };
    let mut preds = vec![Vec::new(); f.blocks.len()];
    for (b, block) in f.blocks.iter().enumerate() {
        for succ in block.last().map(Inst::successors).unwrap_or_default() {
            preds[succ.index()].push(b);
        }
    }
    let mut queued = vec![true; f.blocks.len()];
    let mut work: Vec<usize> = (0..f.blocks.len()).collect();
    while let Some(b) = work.pop() {
        queued[b] = false;
        let mut live = out.leave[b].clone();
        for inst in f.blocks[b].iter().rev() {
            step(f, inst, &mut live);
        }
        out.enter[b] = live;
        for &p in &preds[b] {
            if out.leave[p].union(&out.enter[b]) && !queued[p] {
                queued[p] = true;
                work.push(p);
            }
        }
    }
    out
}
