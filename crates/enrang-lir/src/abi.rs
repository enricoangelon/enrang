//! Where the internal convention puts arguments (ARCHITECTURE 7.6): in order, each
//! in the next register of its class, then in 8-byte words of the stack.

use enrang_target::{CallConv, Reg, Xmm};

use crate::inst::Class;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ArgLoc {
    G(Reg),
    X(Xmm),
    /// The word of the stack's argument area.
    Stack(u32),
}

/// Where each argument goes, and how many words of the stack they take.
pub fn assign(cc: &CallConv, classes: impl Iterator<Item = Class>) -> (Vec<ArgLoc>, u32) {
    let (mut ints, mut floats) = (cc.int_args.iter(), cc.float_args.iter());
    let mut words = 0;
    let locs = classes
        .map(|class| {
            let reg = match class {
                Class::G => ints.next().map(|&r| ArgLoc::G(r)),
                Class::X => floats.next().map(|&x| ArgLoc::X(x)),
            };
            reg.unwrap_or_else(|| {
                words += 1;
                ArgLoc::Stack(words - 1)
            })
        })
        .collect();
    (locs, words)
}
