//! Where things are in a frame (ARCHITECTURE 7.5): below the saved frame pointer
//! the saved registers, the spilled values, the slots, and at the stack pointer the
//! arguments of calls.

use enrang_lir::{Allocation, Arg, Inst, LirFn, SlotId, arg_class, assign};
use enrang_target::CallConv;

/// A slot's place, from the frame pointer.
#[derive(Copy, Clone, Debug)]
pub enum SlotPlace {
    At(i32),
    /// Its address, which its alignment decides at run time, is in this word.
    Through(i32),
}

pub struct Frame {
    pub saved: i32,
    slots: Vec<SlotPlace>,
    /// For a slot aligned at run time: its word, its lowest address and alignment.
    pub aligned: Vec<(i32, i32, u32)>,
    /// The first of the words an `asm` moves the second byte of a register through.
    bytes: i32,
    /// What the prologue takes after pushing the saved registers.
    pub size: u32,
}

/// What `rbp` and `rsp` are aligned at.
const STACK_ALIGN: u32 = 16;

impl Frame {
    pub fn new(f: &LirFn, a: &Allocation, cc: &CallConv) -> Result<Frame, String> {
        let saved = 8 * a.saved.len() as u64;
        let mut depth = saved + 8 * u64::from(a.spills);
        let high = |i: &Inst| match i {
            Inst::Asm(asm) => asm.ins.len() + asm.outs.len(),
            _ => 0,
        };
        depth += 8 * f.blocks.iter().flatten().map(high).max().unwrap_or(0) as u64;
        let bytes = depth;
        // The small ones first, which a short displacement then reaches.
        let mut order: Vec<usize> = (0..f.slots.len()).collect();
        order.sort_by_key(|&i| (f.slots[i].size, i));
        let mut slots = vec![SlotPlace::At(0); f.slots.len()];
        let mut aligned = Vec::new();
        for i in order {
            let (size, align) = (f.slots[i].size, f.slots[i].align);
            if align <= STACK_ALIGN {
                depth = (depth + u64::from(size)).next_multiple_of(u64::from(align));
                slots[i] = SlotPlace::At(-(depth as i64) as i32);
                continue;
            }
            depth = depth.next_multiple_of(8) + 8;
            let word = -(depth as i64) as i32;
            depth += u64::from(size) + u64::from(align - STACK_ALIGN);
            depth = depth.next_multiple_of(u64::from(STACK_ALIGN));
            slots[i] = SlotPlace::Through(word);
            aligned.push((word, -(depth as i64) as i32, align));
        }
        let outgoing = f.blocks.iter().flatten().map(|inst| match inst {
            Inst::Call { args, .. } => {
                let classes = args.iter().map(|a: &Arg| arg_class(f, a));
                assign(cc, classes).1
            }
            _ => 0,
        });
        depth = depth.next_multiple_of(8) + 8 * u64::from(outgoing.max().unwrap_or(0));
        depth = depth.next_multiple_of(u64::from(STACK_ALIGN));
        if depth >= 1 << 31 {
            return Err(format!("the locals of `{}` do not fit a stack", f.name));
        }
        Ok(Frame {
            saved: saved as i32,
            slots,
            aligned,
            bytes: -(bytes as i64) as i32,
            size: (depth - saved) as u32,
        })
    }

    pub fn spill(&self, word: u32) -> i32 {
        -self.saved - 8 * (word as i32 + 1)
    }

    pub fn byte(&self, n: usize) -> i32 {
        self.bytes + 8 * n as i32
    }

    pub fn slot(&self, s: SlotId) -> SlotPlace {
        self.slots[s.index()]
    }
}
