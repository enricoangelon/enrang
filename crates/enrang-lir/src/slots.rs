//! Frame slots whose bytes nothing points at become registers, one for each piece that
//! is only ever read and written whole.

use std::collections::BTreeMap;

use enrang_target::Width;

use crate::inst::*;
use crate::live::liveness;

/// A piece of a slot: whose, from where, and how wide.
type Piece = (SlotId, i32, Width);

/// Whether any slot became a register.
pub fn promote(f: &mut LirFn) -> bool {
    let pieces = pieces(f);
    if pieces.is_empty() {
        return false;
    }
    let regs: BTreeMap<Piece, VReg> = (pieces.into_iter())
        .map(|(piece, class)| (piece, f.vreg(class)))
        .collect();
    for inst in f.blocks.iter_mut().flatten() {
        let new = match *inst {
            Inst::Load { dst, mem, w } => direct(&mem).and_then(|(slot, at)| {
                let src = Val::V(*regs.get(&(slot, at, w))?);
                Some(Inst::Mov { dst, src })
            }),
            Inst::LoadExt {
                dst,
                mem,
                from,
                signed,
            } => direct(&mem).and_then(|(slot, at)| {
                let src = *regs.get(&(slot, at, from))?;
                Some(Inst::Ext {
                    dst,
                    src,
                    from,
                    signed,
                })
            }),
            Inst::Store { mem, src, w } => direct(&mem).and_then(|(slot, at)| {
                let dst = *regs.get(&(slot, at, w))?;
                Some(Inst::Mov { dst, src })
            }),
            _ => None,
        };
        if let Some(new) = new {
            *inst = new;
        }
    }
    drop_unused(f);
    fill_unwritten(f);
    true
}

/// The slot and the offset of an address with no register in it.
fn direct(mem: &Mem) -> Option<(SlotId, i32)> {
    match (mem.base, mem.index) {
        (Base::Slot(slot), None) => Some((slot, mem.disp)),
        _ => None,
    }
}

/// The pieces that can be registers, each with its class.
fn pieces(f: &LirFn) -> Vec<(Piece, Class)> {
    let mut whole = vec![true; f.slots.len()];
    let mut found: BTreeMap<SlotId, BTreeMap<(i32, u32), Option<Class>>> = BTreeMap::new();
    let mut see = |mem: &Mem, w: Width, class: Class| {
        let Some((slot, at)) = direct(mem) else {
            return false;
        };
        let piece = found.entry(slot).or_default().entry((at, w.bytes()));
        // One read in the other class than it is written stays in memory.
        let known = *piece.or_insert(Some(class));
        if known != Some(class) {
            found.entry(slot).or_default().insert((at, w.bytes()), None);
        }
        true
    };
    for inst in f.blocks.iter().flatten() {
        let seen = match inst {
            Inst::Load { dst, mem, w } => see(mem, *w, f.class(*dst)),
            Inst::LoadExt { mem, from, .. } => see(mem, *from, Class::G),
            Inst::Store { mem, src, w } => {
                let class = match src {
                    Val::V(v) => f.class(*v),
                    Val::Imm(_) => Class::G,
                };
                see(mem, *w, class)
            }
            _ => false,
        };
        if !seen {
            inst.mems(&mut |mem| {
                if let Base::Slot(slot) = mem.base {
                    whole[slot.index()] = false;
                }
            });
        }
    }
    let mut out = Vec::new();
    for (slot, pieces) in found {
        if !whole[slot.index()] {
            continue;
        }
        let list: Vec<_> = pieces.into_iter().collect();
        for (i, &((at, size), class)) in list.iter().enumerate() {
            let meets = |&((other, bytes), _): &((i32, u32), _)| {
                other < at + size as i32 && at < other + bytes as i32
            };
            let alone = !(list.iter().enumerate()).any(|(j, other)| i != j && meets(other));
            if let (true, Some(class)) = (alone, class) {
                let w = Width::of(size).expect("a width");
                out.push(((slot, at, w), class));
            }
        }
    }
    out
}

/// Takes out the slots that nothing names.
fn drop_unused(f: &mut LirFn) {
    let mut used = vec![false; f.slots.len()];
    let mut see = |mem: &Mem| {
        if let Base::Slot(slot) = mem.base {
            used[slot.index()] = true;
        }
    };
    for inst in f.blocks.iter().flatten() {
        inst.mems(&mut see);
    }
    let mut next = 0;
    let numbers: Vec<SlotId> = (used.iter())
        .map(|&u| {
            next += u32::from(u);
            SlotId(next.saturating_sub(1))
        })
        .collect();
    for inst in f.blocks.iter_mut().flatten() {
        inst.mems_mut(&mut |mem| {
            if let Base::Slot(slot) = &mut mem.base {
                *slot = numbers[slot.index()];
            }
        });
    }
    let mut used = used.iter();
    f.slots.retain(|_| *used.next().unwrap());
}

/// Gives a value to what is read after a condition that says it was written, such as
/// the number of arguments a call supplied: no block shows that it was.
pub fn fill_unwritten(f: &mut LirFn) {
    let read = &liveness(f).enter[0];
    let read: Vec<VReg> = read.iter().filter(|v| !f.params.contains(v)).collect();
    let mut first = Vec::new();
    for dst in read {
        let src = Val::Imm(0);
        if f.class(dst) == Class::G {
            first.push(Inst::Mov { dst, src });
            continue;
        }
        let zero = f.vreg(Class::G);
        let w = FpWidth::D;
        first.push(Inst::Mov { dst: zero, src });
        first.push(Inst::MovBits { dst, src: zero, w });
    }
    f.blocks[0].splice(0..0, first);
}
