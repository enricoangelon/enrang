//! Probes, which tell the tests what of a program runs (TESTING 18). Every block of a
//! program that has them starts with a call that says its number, once, on the stream
//! where a native program reports.

use enrang_base::Idx;
use enrang_link::{Piece, Section};
use enrang_lir::Sym;
use enrang_mir::{BlockId, InstanceId};
use enrang_mono::{MonoProgram, frame};
use enrang_target::{Cond, Reg, Width};
use enrang_x86::{Assembler, Mem, Mnemonic, Mode, Operand, SymbolRef};

use crate::symbols::Named;
use crate::{Generator, Res};

/// The number of the first block of a function: they go on from function to function.
pub fn first(m: &MonoProgram, inst: InstanceId) -> u32 {
    let before = m.bodies.iter().take(inst.index());
    before.map(|b| b.body.blocks.len() as u32).sum()
}

/// The block with a number, and its function.
pub fn probe_at(m: &MonoProgram, number: u32) -> Option<(InstanceId, BlockId)> {
    let mut left = number as usize;
    for (inst, b) in m.bodies.iter_enumerated() {
        match left.checked_sub(b.body.blocks.len()) {
            Some(after) => left = after,
            None => return Some((inst, BlockId::new(left))),
        }
    }
    None
}

impl Generator<'_> {
    pub(crate) fn probed(&self) -> Piece {
        let blocks = self.m.bodies.iter().map(|b| b.body.blocks.len() as u64);
        Piece {
            section: Section::Bss,
            align: 1,
            bytes: Vec::new(),
            zeros: blocks.sum(),
            relocs: Vec::new(),
        }
    }

    /// `__probe(number)`: writes a frame the first time that it gets a number.
    pub(crate) fn probe(&mut self, sym: Sym) -> Res<Piece> {
        let mode = Mode::M64;
        let mut asm = Assembler::new(mode, self.m.target.allowed);
        let q = |r| Operand::Reg(r, Width::Q);
        let d = |r| Operand::Reg(r, Width::D);
        let sp = |at| Operand::Mem(Mem::base(mode, Reg::Sp, at).sized(Width::D));
        let probed = self.syms.sym(Named::Probed);
        let probed = Operand::Mem(Mem::sym(mode, SymbolRef(probed.0), 0));
        let seen = Operand::Mem(Mem::base(mode, Reg::Di, 0).sized(Width::B));
        let [a, b, c] = frame::MAGIC;
        let head = i32::from_le_bytes([a, b, c, frame::HIT]);
        let done = asm.label();
        let emit = |asm: &mut Assembler, code: &[(Mnemonic, &[Operand])]| {
            code.iter().try_for_each(|(m, ops)| {
                asm.emit(*m, ops)
                    .map(|_| ())
                    .map_err(|e| format!("{m:?} of a probe: {e:?}"))
            })
        };
        use Mnemonic::{Add, Cmp, Lea, Mov, Ret, Sub, Syscall, Xor};
        emit(
            &mut asm,
            &[
                (Mov, &[d(Reg::Dx), d(Reg::Di)]),
                (Lea, &[q(Reg::Ax), probed]),
                (Add, &[q(Reg::Di), q(Reg::Ax)]),
                (Cmp, &[seen, Operand::Imm(0)]),
            ],
        )?;
        asm.jcc(Cond::Ne, done);
        emit(
            &mut asm,
            &[
                (Mov, &[seen, Operand::Imm(1)]),
                (Sub, &[q(Reg::Sp), Operand::Imm(24)]),
                (Mov, &[sp(0), Operand::Imm(i64::from(head))]),
                (Mov, &[sp(4), Operand::Imm(4)]),
                (Mov, &[sp(8), d(Reg::Dx)]),
                // `write` to the socket, which is stream 0.
                (Mov, &[d(Reg::Ax), Operand::Imm(1)]),
                (Xor, &[d(Reg::Di), d(Reg::Di)]),
                (Mov, &[q(Reg::Si), q(Reg::Sp)]),
                (Mov, &[d(Reg::Dx), Operand::Imm(12)]),
                (Syscall, &[]),
                (Add, &[q(Reg::Sp), Operand::Imm(24)]),
            ],
        )?;
        asm.bind(done);
        emit(&mut asm, &[(Ret, &[])])?;
        self.code(sym, asm.finish())
    }
}
