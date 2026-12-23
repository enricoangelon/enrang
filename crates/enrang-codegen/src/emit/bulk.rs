//! Copies and fills of memory: short ones a word at a time, long ones with the string
//! instructions, which take `rdi`, `rsi` and `rcx`.

use enrang_lir::{INLINE_BYTES, Mem, VReg, Val};
use enrang_target::{Reg, Width};
use enrang_x86::{Cond, Mnemonic, Operand, Prefix};

use super::moves::To;
use super::{Emitter, Res};

fn q(r: Reg) -> Operand {
    Operand::Reg(r, Width::Q)
}

/// The offset and width of each piece of so many bytes, the widest first.
fn pieces(bytes: u32) -> Vec<(i32, Width)> {
    let mut out = Vec::new();
    let mut at = 0;
    for w in [Width::Q, Width::D, Width::W, Width::B] {
        while bytes - at >= w.bytes() {
            out.push((at as i32, w));
            at += w.bytes();
        }
    }
    out
}

impl Emitter<'_> {
    pub fn copy(&mut self, dst: &Mem, src: &Mem, bytes: u32) -> Res<()> {
        let to = self.mem_in(dst, Reg::R10, Reg::Ax)?;
        let from = self.mem_in(src, Reg::R11, Reg::Ax)?;
        if bytes <= INLINE_BYTES {
            for (at, w) in pieces(bytes) {
                let shifted = |m: enrang_x86::Mem| {
                    let disp = m.disp + at;
                    Operand::Mem(enrang_x86::Mem { disp, ..m }.sized(w))
                };
                let full = Operand::Reg(Reg::Ax, w.max(Width::D));
                match w < Width::D {
                    true => self.put(Mnemonic::Movzx, &[full, shifted(from)])?,
                    false => self.put(Mnemonic::Mov, &[full, shifted(from)])?,
                }
                self.put(Mnemonic::Mov, &[shifted(to), Operand::Reg(Reg::Ax, w)])?;
            }
            return Ok(());
        }
        self.put(Mnemonic::Lea, &[q(Reg::Ax), Operand::Mem(to)])?;
        self.put(Mnemonic::Lea, &[q(Reg::Si), Operand::Mem(from)])?;
        self.put(Mnemonic::Mov, &[q(Reg::Di), q(Reg::Ax)])?;
        self.load_imm(Reg::Cx, i64::from(bytes / 8))?;
        self.put_with(Prefix::Rep, Mnemonic::Movsq, &[])?;
        for (_, w) in pieces(bytes % 8) {
            let op = match w {
                Width::D => Mnemonic::Movsd,
                Width::W => Mnemonic::Movsw,
                _ => Mnemonic::Movsb,
            };
            self.put(op, &[])?;
        }
        Ok(())
    }

    /// Repeats a string instruction for the 8-byte words of `rcx` bytes and then its
    /// short form for the bytes left.
    fn repeat(&mut self, words: Mnemonic, bytes: Mnemonic) -> Res<()> {
        self.put(Mnemonic::Mov, &[q(Reg::Dx), q(Reg::Cx)])?;
        self.put(Mnemonic::Shr, &[q(Reg::Cx), Operand::Imm(3)])?;
        self.put_with(Prefix::Rep, words, &[])?;
        let half = |r| Operand::Reg(r, Width::D);
        self.put(Mnemonic::Mov, &[half(Reg::Cx), half(Reg::Dx)])?;
        self.put(Mnemonic::And, &[half(Reg::Cx), Operand::Imm(7)])?;
        self.put_with(Prefix::Rep, bytes, &[])
    }

    pub fn copy_dyn(&mut self, dst: VReg, src: VReg, bytes: VReg, overlap: bool) -> Res<()> {
        let mut moves = Vec::new();
        for (r, v) in [(Reg::Di, dst), (Reg::Si, src), (Reg::Cx, bytes)] {
            moves.push((To::G(r), self.from(Val::V(v))?));
        }
        self.moves(moves)?;
        if !overlap {
            return self.repeat(Mnemonic::Movsq, Mnemonic::Movsb);
        }
        // Backwards only when the destination starts inside the source, or the bytes
        // still to be read would be written over.
        let [back, done] = [self.asm.label(), self.asm.label()];
        self.put(Mnemonic::Mov, &[q(Reg::Ax), q(Reg::Di)])?;
        self.put(Mnemonic::Sub, &[q(Reg::Ax), q(Reg::Si)])?;
        self.put(Mnemonic::Cmp, &[q(Reg::Ax), q(Reg::Cx)])?;
        self.asm.jcc(Cond::B, back);
        self.repeat(Mnemonic::Movsq, Mnemonic::Movsb)?;
        self.asm.jmp(done);
        self.asm.bind(back);
        for r in [Reg::Di, Reg::Si] {
            let mut last = enrang_x86::Mem::base(super::MODE, r, -1);
            last.index = Some((Reg::Cx, 1));
            self.put(Mnemonic::Lea, &[q(r), Operand::Mem(last)])?;
        }
        self.put(Mnemonic::Std, &[])?;
        self.put_with(Prefix::Rep, Mnemonic::Movsb, &[])?;
        self.put(Mnemonic::Cld, &[])?;
        self.asm.bind(done);
        Ok(())
    }

    pub fn fill(&mut self, dst: &Mem, byte: u8, bytes: u32) -> Res<()> {
        let to = self.mem_in(dst, Reg::R10, Reg::Ax)?;
        self.load_imm(Reg::Ax, i64::from_le_bytes([byte; 8]))?;
        if bytes <= INLINE_BYTES {
            for (at, w) in pieces(bytes) {
                let disp = to.disp + at;
                let to = Operand::Mem(enrang_x86::Mem { disp, ..to }.sized(w));
                self.put(Mnemonic::Mov, &[to, Operand::Reg(Reg::Ax, w)])?;
            }
            return Ok(());
        }
        self.put(Mnemonic::Lea, &[q(Reg::Di), Operand::Mem(to)])?;
        self.load_imm(Reg::Cx, i64::from(bytes / 8))?;
        self.put_with(Prefix::Rep, Mnemonic::Stosq, &[])?;
        for (_, w) in pieces(bytes % 8) {
            let op = match w {
                Width::D => Mnemonic::Stosd,
                Width::W => Mnemonic::Stosw,
                _ => Mnemonic::Stosb,
            };
            self.put(op, &[])?;
        }
        Ok(())
    }

    pub fn fill_dyn(&mut self, dst: VReg, byte: Val, bytes: VReg) -> Res<()> {
        match byte {
            Val::Imm(i) => self.load_imm(Reg::Ax, i64::from_le_bytes([i as u8; 8]))?,
            Val::V(v) => {
                let byte = self.op(v, Width::B)?;
                self.extend(Reg::Ax, byte, Width::B, false)?;
                self.load_imm(Reg::Dx, i64::from_le_bytes([1; 8]))?;
                self.put(Mnemonic::Imul, &[q(Reg::Ax), q(Reg::Dx)])?;
            }
        }
        let (dst, bytes) = (self.from(dst.into())?, self.from(bytes.into())?);
        self.moves(vec![(To::G(Reg::Di), dst), (To::G(Reg::Cx), bytes)])?;
        self.repeat(Mnemonic::Stosq, Mnemonic::Stosb)
    }
}
