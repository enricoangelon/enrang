//! What every function must hold to (ARCHITECTURE 7.2).

use std::fmt::{self, Display, Formatter};

use enrang_target::Width;

use crate::inst::*;
use crate::live::liveness;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LirError {
    /// The block and the instruction in it, where one is at fault.
    pub at: Option<(u32, u32)>,
    pub message: String,
}

impl Display for LirError {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self.at {
            Some((b, i)) => write!(f, "b{b}[{i}]: {}", self.message),
            None => f.write_str(&self.message),
        }
    }
}

struct Verifier<'a> {
    f: &'a LirFn,
    at: Option<(u32, u32)>,
    errors: Vec<LirError>,
}

pub fn verify(f: &LirFn) -> Result<(), Vec<LirError>> {
    let mut v = Verifier {
        f,
        at: None,
        errors: Vec::new(),
    };
    v.function();
    if v.errors.is_empty() {
        Ok(())
    } else {
        Err(v.errors)
    }
}

impl Verifier<'_> {
    fn error(&mut self, message: impl Into<String>) {
        self.errors.push(LirError {
            at: self.at,
            message: message.into(),
        });
    }

    fn function(&mut self) {
        let f = self.f;
        if f.blocks.is_empty() {
            return self.error("the function has no block");
        }
        for (i, p) in f.params.iter().enumerate() {
            if p.index() >= f.vregs.len() {
                return self.error(format!("the parameter v{} does not exist", p.0));
            }
            if f.params[..i].contains(p) {
                self.error(format!("v{} is a parameter twice", p.0));
            }
        }
        for (i, slot) in f.slots.iter().enumerate() {
            if !slot.align.is_power_of_two() {
                self.error(format!("the alignment of s{i} is not a power of two"));
            }
        }
        for site in &f.sites {
            self.site(site);
        }
        for (b, block) in f.blocks.iter().enumerate() {
            for (i, inst) in block.iter().enumerate() {
                self.at = Some((b as u32, i as u32));
                if inst.ends_block() != (i + 1 == block.len()) {
                    self.error("a block ends with its one jump, return or trap");
                }
                self.inst(inst);
            }
            if block.iter().flat_map(Inst::successors).any(|to| to.0 == 0) {
                self.error("the first block is only where the function starts");
            }
            if block.is_empty() {
                self.at = Some((b as u32, 0));
                self.error("the block is empty");
            }
        }
        self.at = None;
        if self.errors.is_empty() {
            // Nothing is read before it is written on some path.
            for v in liveness(f).enter[0]
                .iter()
                .filter(|v| !f.params.contains(v))
            {
                self.error(format!("v{} may be read before it is written", v.0));
            }
        }
    }

    fn vreg(&mut self, v: VReg, class: Class) {
        match self.f.vregs.get(v.index()) {
            None => self.error(format!("v{} does not exist", v.0)),
            Some(&c) if c != class => self.error(format!("v{} is of the wrong class", v.0)),
            Some(_) => {}
        }
    }

    fn vregs(&mut self, list: &[&VReg], class: Class) {
        for v in list {
            self.vreg(**v, class);
        }
    }

    fn val(&mut self, v: Val) {
        if let Val::V(v) = v {
            self.vreg(v, Class::G);
        }
    }

    fn mem(&mut self, m: &Mem) {
        match m.base {
            Base::V(v) => self.vreg(v, Class::G),
            Base::Slot(s) if s.index() >= self.f.slots.len() => {
                self.error(format!("s{} does not exist", s.0));
            }
            Base::Slot(_) | Base::Sym(_) => {}
        }
        if let Some((v, scale)) = m.index {
            self.vreg(v, Class::G);
            if !matches!(scale, 1 | 2 | 4 | 8) {
                self.error(format!("the scale {scale} does not exist"));
            }
        }
    }

    fn site(&mut self, site: &Site) {
        for arg in &site.args {
            match arg {
                SiteArg::Int(v, ..) => self.val(*v),
                SiteArg::Fp(v) => self.vreg(*v, Class::X),
                SiteArg::Wide(_) | SiteArg::Addr(_) => {}
            }
        }
    }

    fn inst(&mut self, inst: &Inst) {
        use Class::{G, X};
        if inst.site().is_some_and(|s| s.index() >= self.f.sites.len()) {
            self.error("the site does not exist");
        }
        for b in inst.successors() {
            if b.index() >= self.f.blocks.len() {
                self.error(format!("b{} does not exist", b.0));
            }
        }
        match inst {
            Inst::Mov { dst, src } => {
                let class = self.f.vregs.get(dst.index()).copied().unwrap_or(G);
                self.vreg(*dst, class);
                match src {
                    Val::V(v) => self.vreg(*v, class),
                    Val::Imm(_) => self.vreg(*dst, G),
                }
            }
            // Either class goes to and from memory, a float whole.
            Inst::Load { dst: v, mem, w }
            | Inst::Store {
                mem,
                src: Val::V(v),
                w,
            } => {
                self.exists(*v);
                self.mem(mem);
                let sse = self.f.vregs.get(v.index()) == Some(&X);
                if sse && !matches!(w, Width::D | Width::Q) {
                    self.error("a float has 32 or 64 bits");
                }
            }
            Inst::MovBits { dst, src, .. } => {
                let class = self.f.vregs.get(dst.index()).copied().unwrap_or(G);
                self.vreg(*dst, class);
                self.vreg(*src, if class == G { X } else { G });
            }
            Inst::Fp { dst, a, b, .. } => self.vregs(&[dst, a, b], X),
            Inst::Sqrt { dst, a, .. } | Inst::FpConv { dst, src: a, .. } => {
                self.vregs(&[dst, a], X)
            }
            Inst::FpSet { dst, a, b, .. } => {
                self.vreg(*dst, G);
                self.vregs(&[a, b], X)
            }
            Inst::FpBranch { a, b, .. } => self.vregs(&[a, b], X),
            Inst::IntToFp { dst, src, .. } => {
                self.vreg(*dst, X);
                self.vreg(*src, G);
            }
            Inst::FpToInt { dst, src, .. } => {
                self.vreg(*dst, G);
                self.vreg(*src, X);
            }
            Inst::Call {
                target, args, ret, ..
            } => {
                match target {
                    Target::Sym(_) => {}
                    Target::Ptr(v) => self.vreg(*v, G),
                    Target::Mem(m) => self.mem(m),
                }
                for v in args.iter().filter_map(|a| match a {
                    Arg::Val(Val::V(v)) => Some(*v),
                    _ => None,
                }) {
                    self.exists(v);
                }
                if let Some(v) = ret {
                    self.exists(*v);
                }
            }
            Inst::Ret(v) => {
                if let Some(v) = v {
                    self.exists(*v);
                }
            }
            Inst::Asm(asm) => self.asm(asm),
            // The rest works on general registers.
            _ => {
                for (v, _) in inst.regs() {
                    self.vreg(v, G);
                }
                match inst {
                    Inst::LoadExt { mem, .. }
                    | Inst::Store { mem, .. }
                    | Inst::Lea { mem, .. }
                    | Inst::Fill { dst: mem, .. }
                    | Inst::Atomic { mem, .. } => self.mem(mem),
                    Inst::Copy { dst, src, .. } => {
                        self.mem(dst);
                        self.mem(src);
                    }
                    Inst::Checked { op, .. }
                        if !matches!(op, AluOp::Add | AluOp::Sub | AluOp::Mul) =>
                    {
                        self.error(format!("`{}` has no check", op.name()));
                    }
                    _ => {}
                }
                if let Inst::Atomic {
                    op, expected, w, ..
                } = inst
                {
                    if expected.is_some() != (*op == AtomicOp::CmpXchg) {
                        self.error("`cmpxchg` alone has an expected value");
                    }
                    if matches!(op, AtomicOp::SetBit | AtomicOp::ClearBit) && *w == Width::B {
                        self.error("a bit is set in 16 bits or more");
                    }
                }
            }
        }
    }

    fn exists(&mut self, v: VReg) {
        if let Some(&class) = self.f.vregs.get(v.index()) {
            self.vreg(v, class);
        } else {
            self.error(format!("v{} does not exist", v.0));
        }
    }

    fn asm(&mut self, asm: &Asm) {
        for list in [&asm.ins, &asm.outs] {
            for (i, (phys, v)) in list.iter().enumerate() {
                let sse = matches!(phys, Phys::X(_));
                self.vreg(*v, if sse { Class::X } else { Class::G });
                if list[..i].iter().any(|(p, _)| p == phys) {
                    self.error(format!("`{}` is bound twice", phys.name()));
                }
            }
        }
    }
}
