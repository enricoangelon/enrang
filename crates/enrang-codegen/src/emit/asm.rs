//! `asm` in a program: its operands go to the registers it names, and what they held
//! is the allocator's concern.

use enrang_lir::{Asm, Inst, LirFn, Phys, Val};
use enrang_target::{TargetSpec, Width};
use enrang_x86::{Assembler, CodeBlob, HighReg, Inline, Mnemonic, Operand};

use super::moves::{From, To};
use super::{Emitter, Res};
use crate::levels::AsmRules;

fn high(r: enrang_target::Reg) -> Operand {
    const ALL: [HighReg; 4] = [HighReg::Ah, HighReg::Ch, HighReg::Dh, HighReg::Bh];
    Operand::High(ALL[usize::from(r.number())])
}

fn read(rules: &AsmRules, text: &str) -> Res<Inline> {
    rules.read(text).map_err(|errors| {
        let of = |e: &enrang_x86::InlineError| format!("{:?}", e.kind);
        errors.iter().map(of).collect::<Vec<_>>().join(", ")
    })
}

/// The instructions of a `@naked` function, which are all of it, and the alignment they
/// ask for.
pub fn naked(f: &LirFn, spec: &TargetSpec) -> Res<(CodeBlob, u32)> {
    let asms = f.blocks.iter().flatten().filter_map(|inst| match inst {
        Inst::Asm(asm) => Some(asm),
        _ => None,
    });
    let [text] = asms.map(|asm| &asm.text).collect::<Vec<_>>()[..] else {
        return Err("a `@naked` function that is no single `asm`".to_owned());
    };
    let rules = AsmRules::new(spec, f.asm);
    let code = read(&rules, text)?;
    let mut asm = Assembler::new(rules.mode, rules.allowed);
    asm.inline(&code);
    let blob = asm.try_finish().map_err(|e| format!("{e:?}"))?;
    Ok((blob, code.align))
}

impl Emitter<'_> {
    pub fn user_asm(&mut self, asm: &Asm) -> Res<()> {
        let code = read(&AsmRules::new(self.spec, self.f.asm), &asm.text)?;
        // The second byte of a register is no place of its own for the moves, so what
        // goes there passes through a word of the frame.
        let mut before = Vec::new();
        let mut last = Vec::new();
        for (n, &(phys, v)) in asm.ins.iter().enumerate() {
            let from = self.from(Val::V(v))?;
            let to = match phys {
                Phys::G(r, _) => To::G(r),
                Phys::X(x) => To::X(x),
                Phys::High(r) => {
                    let word = self.frame.byte(n);
                    last.push((r, word));
                    To::Frame(word)
                }
            };
            before.push((to, from));
        }
        self.moves(before)?;
        for (r, word) in last {
            let from = self.frame_word(word, Width::B);
            self.put(Mnemonic::Mov, &[high(r), from])?;
        }
        self.asm.inline(&code);
        let mut after = Vec::new();
        for (n, &(phys, v)) in asm.outs.iter().enumerate() {
            let from = match phys {
                Phys::G(r, _) => From::G(r),
                Phys::X(x) => From::X(x),
                Phys::High(r) => {
                    let word = self.frame.byte(asm.ins.len() + n);
                    let to = self.frame_word(word, Width::B);
                    self.put(Mnemonic::Mov, &[to, high(r)])?;
                    From::Frame(word)
                }
            };
            after.push((self.to(self.loc(v)?), from));
        }
        self.moves(after)
    }
}
