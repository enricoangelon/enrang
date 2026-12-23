//! Finished code as text: a line for each instruction, in the Intel syntax that `as`
//! reads, and one for each place that a branch goes to.

use std::collections::BTreeMap;
use std::fmt::Write;

use enrang_target::Phys;

use crate::assembler::{CodeBlob, Prefix};
use crate::operand::{HighReg, Label, Mem, MemSize, Operand, SymbolRef};

/// How what a listing names is called.
pub struct Names<'a> {
    pub symbol: &'a dyn Fn(SymbolRef) -> String,
    /// What the names of the places start with, which one file has once.
    pub places: &'a str,
}

impl CodeBlob {
    /// The code as lines, and as bytes what an `asm` has of data.
    pub fn text(&self, names: &Names) -> String {
        let targets = self.records.iter().flat_map(|r| &r.ops);
        let targets = targets.filter_map(|op| match op {
            Operand::Label(l) => Some(self.offset(*l)),
            _ => None,
        });
        let mut places: BTreeMap<u32, usize> = targets.map(|at| (at, 0)).collect();
        for (n, place) in places.values_mut().enumerate() {
            *place = n;
        }
        let label = |l: Label| format!("{}{}", names.places, places[&self.offset(l)]);
        let mut out = String::new();
        let mut at = 0;
        let ends = self.records.iter().map(|r| (r.offset, Some(r)));
        for (to, record) in ends.chain([(self.bytes.len() as u32, None)]) {
            // A place in the middle of data starts another line of it.
            while at < to {
                let next = places.range(at + 1..to).next().map_or(to, |(&p, _)| p);
                bind(&mut out, names, &places, at);
                let bytes = &self.bytes[at as usize..next as usize];
                let bytes: Vec<String> = bytes.iter().map(|b| format!("{b:#04x}")).collect();
                let _ = writeln!(out, "  .byte {}", bytes.join(", "));
                at = next;
            }
            let Some(r) = record else { break };
            bind(&mut out, names, &places, at);
            out.push_str("  ");
            out.push_str(match r.prefix {
                Some(Prefix::Lock) => "lock ",
                Some(Prefix::Rep) => "rep ",
                Some(Prefix::Repne) => "repne ",
                None => "",
            });
            out.push_str(r.mnemonic.name());
            for (i, op) in r.ops.iter().enumerate() {
                out.push_str(if i == 0 { " " } else { ", " });
                operand(&mut out, op, names, &label);
            }
            out.push('\n');
            at = r.offset + r.len;
        }
        bind(&mut out, names, &places, at);
        out
    }
}

/// The line of the place `at`, if something goes there.
fn bind(out: &mut String, names: &Names, places: &BTreeMap<u32, usize>, at: u32) {
    if let Some(n) = places.get(&at) {
        let _ = writeln!(out, "{}{n}:", names.places);
    }
}

fn plus(out: &mut String, n: i64) {
    let _ = match n {
        0 => Ok(()),
        1.. => write!(out, " + {n}"),
        _ => write!(out, " - {}", n.unsigned_abs()),
    };
}

fn operand(out: &mut String, op: &Operand, names: &Names, label: &dyn Fn(Label) -> String) {
    let symbol = names.symbol;
    match op {
        Operand::Reg(r, w) => out.push_str(&Phys::G(*r, *w).name()),
        Operand::High(r) => out.push_str(match r {
            HighReg::Ah => "ah",
            HighReg::Ch => "ch",
            HighReg::Dh => "dh",
            HighReg::Bh => "bh",
        }),
        Operand::Xmm(x) => out.push_str(x.name()),
        Operand::Seg(s) => out.push_str(s.name()),
        Operand::Mem(m) => memory(out, m, names),
        Operand::Label(l) => out.push_str(&label(*l)),
        Operand::Sym(s) => out.push_str(&symbol(*s)),
        Operand::SymImm(s, more) => {
            out.push_str("offset ");
            out.push_str(&symbol(*s));
            plus(out, *more);
        }
        Operand::FarSym(selector, s, more) => {
            let _ = write!(out, "{selector:#x}:{}", symbol(*s));
            plus(out, *more);
        }
        Operand::Cr(n) => push(out, format_args!("cr{n}")),
        Operand::Dr(n) => push(out, format_args!("dr{n}")),
        Operand::St(n) => push(out, format_args!("st({n})")),
        Operand::Imm(n) => push(out, format_args!("{n}")),
        Operand::Far(selector, to) => push(out, format_args!("{selector:#x}:{to:#x}")),
    }
}

fn push(out: &mut String, text: std::fmt::Arguments) {
    let _ = out.write_fmt(text);
}

fn memory(out: &mut String, m: &Mem, names: &Names) {
    out.push_str(match m.size {
        None => "",
        Some(MemSize::Byte) => "byte ptr ",
        Some(MemSize::Word) => "word ptr ",
        Some(MemSize::Dword) => "dword ptr ",
        Some(MemSize::Qword) => "qword ptr ",
        Some(MemSize::Fword) => "fword ptr ",
        Some(MemSize::Tbyte) => "tbyte ptr ",
        Some(MemSize::Oword) => "oword ptr ",
    });
    if let Some(seg) = m.seg {
        push(out, format_args!("{}:", seg.name()));
    }
    let reg = |r| Phys::G(r, m.addr).name();
    let mut parts: Vec<String> = m.base.map(reg).into_iter().collect();
    if let Some((r, scale)) = m.index {
        // Two registers of 16 bits have no scale.
        parts.push(match m.addr {
            enrang_target::Width::W => reg(r),
            _ => format!("{} * {scale}", reg(r)),
        });
    }
    if let Some(s) = m.sym {
        if m.addr == enrang_target::Width::Q {
            parts.push("rip".to_owned());
        }
        parts.push((names.symbol)(s));
    }
    out.push('[');
    out.push_str(&parts.join(" + "));
    match parts.is_empty() {
        true => push(out, format_args!("{}", m.disp)),
        false => plus(out, m.disp.into()),
    }
    out.push(']');
}
