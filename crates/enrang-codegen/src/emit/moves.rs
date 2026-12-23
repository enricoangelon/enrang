//! Moves that happen at once: arguments into the registers and words of the
//! convention, parameters out of them, and the operands of an `asm`.

use enrang_target::{Reg, Width, Xmm};
use enrang_x86::{Mnemonic, Operand, SymbolRef};

use super::{Emitter, Res};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum To {
    G(Reg),
    X(Xmm),
    /// A word from the frame pointer.
    Frame(i32),
    /// A word from the stack pointer.
    Out(i32),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum From {
    G(Reg),
    X(Xmm),
    Frame(i32),
    Imm(i64),
    Addr(SymbolRef),
}

/// The register that two others are exchanged through. No value lives in it, but an
/// `asm` can ask for one there.
const SPARE: Xmm = Xmm::Xmm15;

impl Emitter<'_> {
    pub fn moves(&mut self, mut moves: Vec<(To, From)>) -> Res<()> {
        moves.retain(|&(to, from)| match (to, from) {
            (To::G(a), From::G(b)) => a != b,
            (To::X(a), From::X(b)) => a != b,
            _ => true,
        });
        // What goes to memory changes no register that is still read.
        for &(to, from) in &moves {
            if let To::Frame(_) | To::Out(_) = to {
                self.move_one(to, from)?;
            }
        }
        moves.retain(|(to, _)| matches!(to, To::G(_) | To::X(_)));
        let same = |to: To, from: From| match (to, from) {
            (To::G(a), From::G(b)) => a == b,
            (To::X(a), From::X(b)) => a == b,
            _ => false,
        };
        let (mut regs, rest): (Vec<_>, Vec<_>) =
            (moves.into_iter()).partition(|(_, from)| matches!(from, From::G(_) | From::X(_)));
        while !regs.is_empty() {
            let unread = |to: To| !regs.iter().any(|&(_, from)| same(to, from));
            // An exchange goes through `SPARE`, so what goes there for good waits.
            let free = |late: bool| {
                let to = |i: &usize| regs[*i].0;
                (0..regs.len()).find(|i| unread(to(i)) && (to(i) == To::X(SPARE)) == late)
            };
            // Whether what it reads is written by what in turn reads what it writes.
            let circular = |&i: &usize| {
                let mut at = i;
                for _ in 0..regs.len() {
                    match regs.iter().position(|&(to, _)| same(to, regs[at].1)) {
                        Some(before) if before == i => return true,
                        Some(before) => at = before,
                        None => return false,
                    }
                }
                false
            };
            if let Some(i) = free(false) {
                let (to, from) = regs.remove(i);
                self.move_one(to, from)?;
            } else if let Some(i) = (0..regs.len()).find(circular) {
                let (to, from) = regs.remove(i);
                let was = self.exchange(to, from)?;
                for (_, read) in &mut regs {
                    if same(to, *read) {
                        *read = from;
                    } else if *read == from {
                        *read = was;
                    }
                }
                regs.retain(|&(to, from)| !same(to, from));
            } else {
                let i = free(true).ok_or("moves that wait for each other")?;
                let (to, from) = regs.remove(i);
                self.move_one(to, from)?;
            }
        }
        for (to, from) in rest {
            self.move_one(to, from)?;
        }
        Ok(())
    }

    /// Exchanges two registers, and returns the first as what to read.
    fn exchange(&mut self, a: To, b: From) -> Res<From> {
        match (a, b) {
            (To::G(a), From::G(b)) => {
                let ops = [a, b].map(|r| Operand::Reg(r, Width::Q));
                self.put(Mnemonic::Xchg, &ops)?;
                Ok(From::G(a))
            }
            (To::X(a), From::X(b)) => {
                self.move_one(To::X(SPARE), From::X(a))?;
                self.move_one(To::X(a), From::X(b))?;
                self.move_one(To::X(b), From::X(SPARE))?;
                Ok(From::X(a))
            }
            _ => Err("an exchange between two kinds of register".to_owned()),
        }
    }

    fn move_one(&mut self, to: To, from: From) -> Res<()> {
        let q = |r| Operand::Reg(r, Width::Q);
        let from = match (to, from) {
            // No instruction has two memory operands, nor stores 64 bits of constant.
            (To::Frame(_) | To::Out(_), From::Frame(_) | From::Addr(_)) => {
                self.move_one(To::G(Reg::Ax), from)?;
                From::G(Reg::Ax)
            }
            (To::Frame(_) | To::Out(_), From::Imm(i)) if i32::try_from(i).is_err() => {
                self.move_one(To::G(Reg::Ax), from)?;
                From::G(Reg::Ax)
            }
            _ => from,
        };
        let dst = match to {
            To::G(r) => q(r),
            To::X(x) => Operand::Xmm(x),
            To::Frame(at) => self.frame_word(at, Width::Q),
            To::Out(at) => self.word(Reg::Sp, at, Width::Q),
        };
        match (to, from) {
            (To::G(r), From::Imm(i)) => self.load_imm(r, i),
            (To::G(_), From::Addr(sym)) => {
                let at = self.sym_mem(sym, 0);
                self.put(Mnemonic::Lea, &[dst, at])
            }
            (_, From::G(r)) => {
                let op = if let To::X(_) = to {
                    Mnemonic::Movq
                } else {
                    Mnemonic::Mov
                };
                self.put(op, &[dst, q(r)])
            }
            (_, From::X(x)) => self.put(Mnemonic::Movq, &[dst, Operand::Xmm(x)]),
            (_, From::Frame(at)) => {
                let op = if let To::X(_) = to {
                    Mnemonic::Movq
                } else {
                    Mnemonic::Mov
                };
                let src = self.frame_word(at, Width::Q);
                self.put(op, &[dst, src])
            }
            (_, From::Imm(i)) => self.put(Mnemonic::Mov, &[dst, Operand::Imm(i)]),
            _ => Err("an address in no general register".to_owned()),
        }
    }
}
