//! Instructions as text, in the Intel syntax that `as`, `objdump` and our own inline
//! assembler all read. It is written apart from the crate, so that the three check one
//! another.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::sync::LazyLock;

use enrang_x86::{
    HighReg, Mem, MemSize, Mnemonic, Mode, Operand, Prefix, SegReg, SymbolRef, Width,
};

const WORDS: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
const BYTES: [&str; 8] = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"];

/// One instruction to try.
#[derive(Clone, PartialEq, Debug)]
pub struct Instance {
    pub prefix: Option<Prefix>,
    pub m: Mnemonic,
    pub ops: Vec<Operand>,
}

pub fn register(number: u8, width: Width) -> String {
    let low = usize::from(number & 7);
    match (number < 8, width) {
        (true, Width::B) => BYTES[low].to_owned(),
        (true, Width::W) => WORDS[low].to_owned(),
        (true, Width::D) => format!("e{}", WORDS[low]),
        (true, Width::Q) => format!("r{}", WORDS[low]),
        (false, Width::B) => format!("r{number}b"),
        (false, Width::W) => format!("r{number}w"),
        (false, Width::D) => format!("r{number}d"),
        (false, Width::Q) => format!("r{number}"),
    }
}

/// The name symbol `n` goes by.
pub fn symbol(sym: SymbolRef) -> String {
    format!("sym{}", sym.0)
}

fn number(n: i64) -> String {
    if n < 0 {
        format!("-{:#x}", n.unsigned_abs())
    } else {
        format!("{n:#x}")
    }
}

fn plus(out: &mut String, n: i64) {
    if n != 0 {
        let sign = if n < 0 { "" } else { "+" };
        write!(out, "{sign}{}", number(n)).unwrap();
    }
}

fn memory(mem: &Mem, mode: Mode) -> String {
    let mut out = String::new();
    if let Some(size) = mem.size {
        out += match size {
            MemSize::Byte => "byte ptr ",
            MemSize::Word => "word ptr ",
            MemSize::Dword => "dword ptr ",
            MemSize::Fword => "fword ptr ",
            MemSize::Qword => "qword ptr ",
            MemSize::Tbyte => "tbyte ptr ",
            MemSize::Oword => "oword ptr ",
        };
    }
    if let Some(seg) = mem.seg {
        write!(out, "{}:", seg.name()).unwrap();
    }
    out.push('[');
    let mut parts = Vec::new();
    if let Some(base) = mem.base {
        parts.push(register(base.number(), mem.addr));
    }
    if let Some((index, scale)) = mem.index {
        let name = register(index.number(), mem.addr);
        // 16-bit addressing has no scale to write.
        parts.push(match mem.addr {
            Width::W => name,
            _ => format!("{name}*{scale}"),
        });
    }
    if let Some(sym) = mem.sym {
        if mode == Mode::M64 {
            parts.push("rip".to_owned());
        }
        parts.push(symbol(sym));
    }
    out += &parts.join("+");
    if parts.is_empty() {
        out += &number(mem.disp.into());
    } else {
        plus(&mut out, mem.disp.into());
    }
    out.push(']');
    out
}

pub fn operand(op: &Operand, mode: Mode) -> String {
    match op {
        Operand::Reg(reg, width) => register(reg.number(), *width),
        Operand::High(reg) => match reg {
            HighReg::Ah => "ah",
            HighReg::Ch => "ch",
            HighReg::Dh => "dh",
            HighReg::Bh => "bh",
        }
        .to_owned(),
        Operand::Xmm(x) => format!("xmm{}", x.number()),
        Operand::Seg(seg) => seg.name().to_owned(),
        Operand::Cr(n) => format!("cr{n}"),
        Operand::Dr(n) => format!("dr{n}"),
        Operand::St(0) => "st".to_owned(),
        Operand::St(n) => format!("st({n})"),
        Operand::Imm(n) => number(*n),
        Operand::SymImm(sym, addend) => {
            let mut out = format!("offset {}", symbol(*sym));
            plus(&mut out, *addend);
            out
        }
        Operand::Mem(mem) => memory(mem, mode),
        Operand::Label(label) => panic!("{label:?} has no name"),
        Operand::Sym(sym) => symbol(*sym),
        Operand::Far(selector, offset) => format!("{selector:#x}:{offset:#x}"),
        Operand::FarSym(selector, sym, addend) => {
            let mut out = format!("{selector:#x}:{}", symbol(*sym));
            plus(&mut out, *addend);
            out
        }
    }
}

impl Instance {
    pub fn new(m: Mnemonic, ops: &[Operand]) -> Instance {
        Instance {
            prefix: None,
            m,
            ops: ops.to_vec(),
        }
    }

    pub fn text(&self, mode: Mode) -> String {
        let mut out = String::new();
        if self.address_size_is_unwritten(mode) {
            out += if mode == Mode::M16 {
                "addr32 "
            } else {
                "addr16 "
            };
        }
        out += match self.prefix {
            Some(Prefix::Lock) => "lock ",
            Some(Prefix::Rep) => "rep ",
            Some(Prefix::Repne) => "repne ",
            None => "",
        };
        out += self.m.name();
        for (i, op) in self.ops.iter().enumerate() {
            out += if i == 0 { " " } else { ", " };
            out += &operand(op, mode);
        }
        out
    }

    /// Whether memory at a constant address has the other address size, which no register
    /// shows. `as` needs a prefix to say so, and inline assembly has no way to.
    pub fn address_size_is_unwritten(&self, mode: Mode) -> bool {
        self.ops.iter().any(|op| match op {
            Operand::Mem(mem) => {
                mem.base.is_none() && mem.index.is_none() && mem.addr != Mem::absolute(mode).addr
            }
            _ => false,
        })
    }
}

/// `text` with a `%` before each register. Without it a register that a chip or a mode lacks
/// would be read as a symbol, and accepted.
pub fn with_percent(text: &str) -> String {
    static REGISTERS: LazyLock<BTreeSet<String>> = LazyLock::new(|| {
        let general = [Width::B, Width::W, Width::D, Width::Q];
        (general.iter())
            .flat_map(|&width| (0..16).map(move |n| register(n, width)))
            .chain(["ah", "ch", "dh", "bh", "st"].map(str::to_owned))
            .chain(SegReg::ALL.map(|seg| seg.name().to_owned()))
            .chain((0..16).flat_map(|n| ["cr", "dr", "xmm"].map(|kind| format!("{kind}{n}"))))
            .collect()
    });
    let (name, operands) = text.split_once(' ').unwrap_or((text, ""));
    let mut out = format!("{name} ");
    for word in operands.split_inclusive(|c: char| !c.is_ascii_alphanumeric()) {
        let bare = word.trim_end_matches(|c: char| !c.is_ascii_alphanumeric());
        if REGISTERS.contains(bare) {
            out.push('%');
        }
        out += word;
    }
    out
}
