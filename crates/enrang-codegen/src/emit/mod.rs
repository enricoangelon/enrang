//! LIR and an allocation to x86-64 machine code (ARCHITECTURE 7.4-7.8).
//!
//! No value lives in `rax`, `rcx`, `rdx`, `r10`, `r11`, `xmm14` or `xmm15` between
//! two instructions. `r10` and `r11` are for addresses, the others for values. A
//! check leaves its operands as they were until it has passed, so that the panic it
//! goes to can show them.

mod asm;
mod bulk;
mod float;
mod frame;
mod int;
mod moves;

use enrang_lir::{
    Allocation, Arg, ArgLoc, Base, BlockId, Class, Inst, LirFn, Loc, Mem, Site, SiteArg, SrcLoc,
    Target, VReg, Val, arg_class, assign,
};
use enrang_target::{Reg, TargetSpec, Width, Xmm};
use enrang_x86::{
    Assembler, CodeBlob, Cond, EmitError, Label, Mnemonic, Mode, Operand, Prefix, SymbolRef,
};

use crate::trace::Return;
use frame::{Frame, SlotPlace};
use moves::{From, To};

type Res<T> = Result<T, String>;

const MODE: Mode = Mode::M64;

/// A function's code, with where each call a stack can show returns to.
pub struct Emitted {
    pub blob: CodeBlob,
    /// What an `align` in it needs of where it starts.
    pub align: u32,
    pub returns: Vec<Return>,
}

struct Emitter<'a> {
    f: &'a LirFn,
    a: &'a Allocation,
    spec: &'a TargetSpec,
    asm: Assembler,
    frame: Frame,
    blocks: Vec<Label>,
    /// The block that comes right after the one being written.
    next: BlockId,
    sites: Vec<Label>,
    returns: Vec<(Label, SrcLoc, bool)>,
    /// Where the saved registers are given back, for every return but the last.
    exit: Label,
    /// The block of the last return.
    last: usize,
}

pub fn emit(f: &LirFn, a: &Allocation, spec: &TargetSpec) -> Res<Emitted> {
    if f.asm.naked {
        let (blob, align) = asm::naked(f, spec)?;
        return Ok(Emitted {
            blob,
            align,
            returns: Vec::new(),
        });
    }
    let mut asm = Assembler::new(MODE, spec.allowed.union(f.asm.requires));
    let blocks = f.blocks.iter().map(|_| asm.label()).collect();
    let sites = f.sites.iter().map(|_| asm.label()).collect();
    let exit = asm.label();
    let ends = |b: &Vec<Inst>| matches!(b.last(), Some(Inst::Ret(_)));
    let mut e = Emitter {
        f,
        a,
        spec,
        asm,
        frame: Frame::new(f, a, &spec.cc)?,
        blocks,
        next: BlockId(0),
        sites,
        returns: Vec::new(),
        exit,
        last: f.blocks.iter().rposition(ends).unwrap_or(0),
    };
    e.prologue()?;
    for (b, block) in f.blocks.iter().enumerate() {
        e.next = BlockId(b as u32 + 1);
        e.asm.bind(e.blocks[b]);
        for inst in block {
            e.inst(inst).map_err(|why| format!("{why}, in {inst:?}"))?;
        }
    }
    for (label, site) in e.sites.clone().into_iter().zip(&f.sites) {
        e.asm.bind(label);
        e.stub(site)?;
    }
    let returns = std::mem::take(&mut e.returns);
    let blob = e.asm.try_finish().map_err(|e| format!("{e:?}"))?;
    let returns = returns.iter().map(|&(l, loc, panics)| Return {
        offset: blob.offset(l),
        loc,
        panics,
    });
    Ok(Emitted {
        returns: returns.collect(),
        align: 1,
        blob,
    })
}

fn mirrored(cc: Cond) -> Cond {
    match cc {
        Cond::B => Cond::A,
        Cond::A => Cond::B,
        Cond::Ae => Cond::Be,
        Cond::Be => Cond::Ae,
        Cond::L => Cond::G,
        Cond::G => Cond::L,
        Cond::Ge => Cond::Le,
        Cond::Le => Cond::Ge,
        same => same,
    }
}

impl Emitter<'_> {
    // -------------------------------------------------------------------------
    // Operands.

    fn put(&mut self, m: Mnemonic, ops: &[Operand]) -> Res<()> {
        self.asm.emit(m, ops).map_err(|e| refused(m, ops, e))
    }

    fn put_with(&mut self, prefix: Prefix, m: Mnemonic, ops: &[Operand]) -> Res<()> {
        let done = self.asm.emit_with(prefix, m, ops);
        done.map_err(|e| refused(m, ops, e))
    }

    fn word(&self, base: Reg, disp: i32, w: Width) -> Operand {
        Operand::Mem(enrang_x86::Mem::base(MODE, base, disp).sized(w))
    }

    fn frame_word(&self, at: i32, w: Width) -> Operand {
        self.word(Reg::Bp, at, w)
    }

    fn sym_mem(&self, sym: SymbolRef, disp: i32) -> Operand {
        Operand::Mem(enrang_x86::Mem::sym(MODE, sym, disp))
    }

    fn loc(&self, v: VReg) -> Res<Loc> {
        self.a.locs[v.index()].ok_or_else(|| format!("{v} has no place"))
    }

    /// The register a value is in, or its word.
    fn op(&self, v: VReg, w: Width) -> Res<Operand> {
        Ok(match self.loc(v)? {
            Loc::G(r) => Operand::Reg(r, w),
            Loc::X(x) => Operand::Xmm(x),
            Loc::Spill(n) => self.frame_word(self.frame.spill(n), w),
        })
    }

    /// A value as the second operand of an instruction; the bits of a constant above
    /// `w` mean nothing.
    fn val(&self, v: Val, w: Width) -> Res<Operand> {
        match v {
            Val::V(v) => self.op(v, w),
            Val::Imm(i) => {
                let cut = 32 - w.bits().min(32);
                Ok(Operand::Imm(i64::from(i << cut >> cut)))
            }
        }
    }

    fn load_imm(&mut self, r: Reg, i: i64) -> Res<()> {
        let half = Operand::Reg(r, Width::D);
        if i == 0 {
            return self.put(Mnemonic::Xor, &[half, half]);
        }
        // The 32-bit form clears the upper half.
        let dst = match u32::try_from(i) {
            Ok(_) => half,
            Err(_) => Operand::Reg(r, Width::Q),
        };
        self.put(Mnemonic::Mov, &[dst, Operand::Imm(i)])
    }

    /// Puts a general value in a register, with nothing meant by the bits above `w`.
    fn load(&mut self, r: Reg, v: Val, w: Width) -> Res<()> {
        match v {
            Val::Imm(i) if w == Width::Q => self.load_imm(r, i64::from(i)),
            Val::Imm(i) => self.load_imm(r, i64::from(i as u32)),
            Val::V(v) => {
                if self.loc(v)? == Loc::G(r) {
                    return Ok(());
                }
                let w = w.max(Width::D);
                let src = self.op(v, w)?;
                self.put(Mnemonic::Mov, &[Operand::Reg(r, w), src])
            }
        }
    }

    /// The register that holds a value, which is `spare` for one that none does.
    fn in_reg(&mut self, spare: Reg, v: Val, w: Width) -> Res<Reg> {
        if let Val::V(v) = v
            && let Loc::G(r) = self.loc(v)?
        {
            return Ok(r);
        }
        self.load(spare, v, w)?;
        Ok(spare)
    }

    fn store_result(&mut self, dst: VReg, r: Reg) -> Res<()> {
        if self.loc(dst)? == Loc::G(r) {
            return Ok(());
        }
        let to = self.op(dst, Width::Q)?;
        self.put(Mnemonic::Mov, &[to, Operand::Reg(r, Width::Q)])
    }

    /// The register to compute `dst` in: its own, unless one of `kept` is there.
    fn target(&self, dst: VReg, kept: &[Val]) -> Res<Reg> {
        let Loc::G(r) = self.loc(dst)? else {
            return Ok(Reg::Ax);
        };
        for v in kept {
            if let Val::V(v) = v
                && self.loc(*v)? == Loc::G(r)
            {
                return Ok(Reg::Ax);
            }
        }
        Ok(r)
    }

    /// A memory operand, its address through `a` and `b` where the parts of it are in
    /// no register.
    fn mem_with(&mut self, m: &Mem, w: Option<Width>, a: Reg, b: Reg) -> Res<Operand> {
        let mut out = enrang_x86::Mem::absolute(MODE);
        out.disp = m.disp;
        match m.base {
            Base::V(v) => out.base = Some(self.in_reg(a, Val::V(v), Width::Q)?),
            Base::Slot(s) => match self.frame.slot(s) {
                SlotPlace::At(at) => {
                    out.base = Some(Reg::Bp);
                    out.disp += at;
                }
                SlotPlace::Through(word) => {
                    let from = self.frame_word(word, Width::Q);
                    self.put(Mnemonic::Mov, &[Operand::Reg(a, Width::Q), from])?;
                    out.base = Some(a);
                }
            },
            Base::Sym(s) if m.index.is_none() => out.sym = Some(SymbolRef(s.0)),
            // An address relative to the instruction has no index.
            Base::Sym(s) => {
                let at = self.sym_mem(SymbolRef(s.0), 0);
                self.put(Mnemonic::Lea, &[Operand::Reg(a, Width::Q), at])?;
                out.base = Some(a);
            }
        }
        if let Some((v, scale)) = m.index {
            out.index = Some((self.in_reg(b, Val::V(v), Width::Q)?, scale));
        }
        out.size = w.map(Into::into);
        Ok(Operand::Mem(out))
    }

    fn mem(&mut self, m: &Mem, w: Width) -> Res<Operand> {
        self.mem_with(m, Some(w), Reg::R10, Reg::R11)
    }

    /// A memory operand whose address takes no scratch register but `r`.
    fn mem_in(&mut self, m: &Mem, r: Reg, spare: Reg) -> Res<enrang_x86::Mem> {
        let Operand::Mem(at) = self.mem_with(m, None, r, spare)? else {
            return Err("an address that is none".to_owned());
        };
        if at.index.is_none_or(|(i, _)| i != spare) {
            return Ok(at);
        }
        self.put(
            Mnemonic::Lea,
            &[Operand::Reg(r, Width::Q), Operand::Mem(at)],
        )?;
        Ok(enrang_x86::Mem::base(MODE, r, 0))
    }

    // -------------------------------------------------------------------------
    // The frame.

    fn prologue(&mut self) -> Res<()> {
        let q = |r| Operand::Reg(r, Width::Q);
        self.put(Mnemonic::Push, &[q(Reg::Bp)])?;
        self.put(Mnemonic::Mov, &[q(Reg::Bp), q(Reg::Sp)])?;
        for &r in &self.a.saved {
            self.put(Mnemonic::Push, &[q(r)])?;
        }
        let size = self.frame.size as i32;
        if size == 8 {
            // In one byte.
            self.put(Mnemonic::Push, &[q(Reg::Ax)])?;
        }
        if let Some(page) = self.spec.stack.probe_interval {
            self.probe(size, page as i32)?;
        }
        if size > 8 {
            let size = Operand::Imm(i64::from(size));
            self.put(Mnemonic::Sub, &[q(Reg::Sp), size])?;
        }
        for (word, lowest, align) in self.frame.aligned.clone() {
            // The first multiple of `align` from the lowest address on.
            let top = lowest + align as i32 - 16;
            let at = self.frame_word(top, Width::Q);
            self.put(Mnemonic::Lea, &[q(Reg::Ax), at])?;
            let mask = Operand::Imm(-i64::from(align));
            self.put(Mnemonic::And, &[q(Reg::Ax), mask])?;
            let word = self.frame_word(word, Width::Q);
            self.put(Mnemonic::Mov, &[word, q(Reg::Ax)])?;
        }
        let f = self.f;
        let (locs, _) = assign(&self.spec.cc, f.params.iter().map(|&p| f.class(p)));
        let mut moves = Vec::new();
        for (&p, loc) in f.params.iter().zip(locs) {
            let Some(to) = self.a.locs[p.index()] else {
                continue;
            };
            let from = match loc {
                ArgLoc::G(r) => From::G(r),
                ArgLoc::X(x) => From::X(x),
                ArgLoc::Stack(n) => From::Frame(16 + 8 * n as i32),
            };
            moves.push((self.to(to), from));
        }
        self.moves(moves)
    }

    /// Touches each page of a large frame from the top down, so that the first one
    /// past the stack's end is the guard page. A frame of whole pages is touched at its
    /// lowest word too: what a call pushes lies just under it.
    fn probe(&mut self, size: i32, page: i32) -> Res<()> {
        let pages = size / page;
        let eax = Operand::Reg(Reg::Ax, Width::D);
        if pages <= 8 {
            for n in 1..=pages {
                let at = self.word(Reg::Sp, -n * page, Width::D);
                self.put(Mnemonic::Test, &[at, eax])?;
            }
            return Ok(());
        }
        let (at, left) = (Reg::R11, Operand::Reg(Reg::R10, Width::D));
        let r11 = Operand::Reg(at, Width::Q);
        self.put(Mnemonic::Mov, &[r11, Operand::Reg(Reg::Sp, Width::Q)])?;
        self.load_imm(Reg::R10, i64::from(pages))?;
        let turn = self.asm.label();
        self.asm.bind(turn);
        self.put(Mnemonic::Sub, &[r11, Operand::Imm(i64::from(page))])?;
        let touched = self.word(at, 0, Width::D);
        self.put(Mnemonic::Test, &[touched, eax])?;
        self.put(Mnemonic::Dec, &[left])?;
        self.asm.jcc(Cond::Ne, turn);
        Ok(())
    }

    fn epilogue(&mut self) -> Res<()> {
        let q = |r| Operand::Reg(r, Width::Q);
        let saved = &self.a.saved;
        if saved.is_empty() {
            self.put(Mnemonic::Leave, &[])?;
            return self.put(Mnemonic::Ret, &[]);
        }
        if self.next.index() != self.last + 1 {
            self.asm.jmp(self.exit);
            return Ok(());
        }
        self.asm.bind(self.exit);
        // `lea` and a `pop` for each take fewer bytes than a `mov` for each from two on.
        if saved.len() == 1 && self.frame.size > 0 {
            let from = self.frame_word(-8, Width::Q);
            self.put(Mnemonic::Mov, &[q(saved[0]), from])?;
            self.put(Mnemonic::Leave, &[])?;
        } else {
            if self.frame.size > 0 {
                let last = self.frame_word(-self.frame.saved, Width::Q);
                self.put(Mnemonic::Lea, &[q(Reg::Sp), last])?;
            }
            for &r in saved.iter().rev().chain([&Reg::Bp]) {
                self.put(Mnemonic::Pop, &[q(r)])?;
            }
        }
        self.put(Mnemonic::Ret, &[])
    }

    fn to(&self, loc: Loc) -> To {
        match loc {
            Loc::G(r) => To::G(r),
            Loc::X(x) => To::X(x),
            Loc::Spill(n) => To::Frame(self.frame.spill(n)),
        }
    }

    fn from(&self, v: Val) -> Res<From> {
        Ok(match v {
            Val::Imm(i) => From::Imm(i64::from(i)),
            Val::V(v) => match self.loc(v)? {
                Loc::G(r) => From::G(r),
                Loc::X(x) => From::X(x),
                Loc::Spill(n) => From::Frame(self.frame.spill(n)),
            },
        })
    }

    // -------------------------------------------------------------------------
    // Calls.

    fn call(
        &mut self,
        target: &Target,
        args: &[Arg],
        ret: Option<VReg>,
        loc: Option<SrcLoc>,
    ) -> Res<()> {
        let f = self.f;
        let mut moves = Vec::new();
        if let Target::Mem(m) = target {
            // Read before the arguments take the registers of its address.
            let at = self.mem(m, Width::Q)?;
            self.put(Mnemonic::Mov, &[Operand::Reg(Reg::R10, Width::Q), at])?;
        }
        let (locs, _) = assign(&self.spec.cc, args.iter().map(|a| arg_class(f, a)));
        for (arg, loc) in args.iter().zip(locs) {
            let Arg::Val(v) = arg else { continue };
            let to = match loc {
                ArgLoc::G(r) => To::G(r),
                ArgLoc::X(x) => To::X(x),
                ArgLoc::Stack(n) => To::Out(8 * n as i32),
            };
            moves.push((to, self.from(*v)?));
        }
        if let Target::Ptr(v) = target {
            moves.push((To::G(Reg::R10), self.from(Val::V(*v))?));
        }
        self.moves(moves)?;
        match target {
            Target::Sym(s) => self.asm.call_sym(SymbolRef(s.0)),
            _ => self.put(Mnemonic::Call, &[Operand::Reg(Reg::R10, Width::Q)])?,
        }
        self.returned(loc, false);
        let Some(v) = ret else { return Ok(()) };
        let from = match f.class(v) {
            Class::G => From::G(Reg::Ax),
            Class::X => From::X(Xmm::Xmm0),
        };
        let to = self.to(self.loc(v)?);
        self.moves(vec![(to, from)])
    }

    /// Marks where the call just written returns to.
    fn returned(&mut self, loc: Option<SrcLoc>, panics: bool) {
        if let Some(loc) = loc {
            let here = self.asm.label();
            self.asm.bind(here);
            self.returns.push((here, loc, panics));
        }
    }

    /// What a failed check goes to: its values into the registers of the convention
    /// all at once, then each widened there, and the call that does not return.
    fn stub(&mut self, site: &Site) -> Res<()> {
        let classes = site.args.iter().map(|a| match a {
            SiteArg::Fp(_) => Class::X,
            _ => Class::G,
        });
        let (locs, _) = assign(&self.spec.cc, classes);
        let mut moves = Vec::new();
        let mut widened = Vec::new();
        for (arg, loc) in site.args.iter().zip(locs) {
            let to = match loc {
                ArgLoc::G(r) => To::G(r),
                ArgLoc::X(x) => To::X(x),
                ArgLoc::Stack(_) => return Err("a panic with too many arguments".to_owned()),
            };
            let from = match *arg {
                SiteArg::Int(Val::Imm(i), w, signed) => {
                    let cut = 64 - w.bits();
                    let bits = (i as u64) << cut;
                    From::Imm(match signed {
                        true => bits as i64 >> cut,
                        false => (bits >> cut) as i64,
                    })
                }
                SiteArg::Int(v, w, signed) => {
                    if let To::G(r) = to {
                        widened.push((r, w, signed));
                    }
                    self.from(v)?
                }
                SiteArg::Fp(v) => self.from(Val::V(v))?,
                SiteArg::Wide(bits) => From::Imm(bits as i64),
                SiteArg::Addr(s) => From::Addr(SymbolRef(s.0)),
            };
            moves.push((to, from));
        }
        self.moves(moves)?;
        for (r, w, signed) in widened {
            self.extend(r, Operand::Reg(r, w), w, signed)?;
        }
        self.asm.call_sym(SymbolRef(site.target.0));
        self.returned(site.loc, true);
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Instructions.

    fn inst(&mut self, inst: &Inst) -> Res<()> {
        match inst {
            Inst::Mov { dst, src } => {
                let (to, from) = (self.to(self.loc(*dst)?), self.from(*src)?);
                self.moves(vec![(to, from)])
            }
            Inst::MovImm64 { dst, imm } => {
                let to = self.to(self.loc(*dst)?);
                self.moves(vec![(to, From::Imm(*imm as i64))])
            }
            Inst::Load { dst, mem, w } => self.load_mem(*dst, mem, *w),
            Inst::LoadExt {
                dst,
                mem,
                from,
                signed,
            } => {
                let at = self.mem(mem, *from)?;
                let r = self.target(*dst, &[])?;
                self.extend(r, at, *from, *signed)?;
                self.store_result(*dst, r)
            }
            Inst::Store { mem, src, w } => self.store_mem(mem, *src, *w),
            Inst::Lea { dst, mem } => {
                let r = self.target(*dst, &[])?;
                let at = self.mem_with(mem, None, Reg::R10, Reg::R11)?;
                self.put(Mnemonic::Lea, &[Operand::Reg(r, Width::Q), at])?;
                self.store_result(*dst, r)
            }
            Inst::Call {
                target,
                args,
                ret,
                loc,
            } => self.call(target, args, *ret, *loc),
            Inst::Asm(asm) => self.user_asm(asm),
            Inst::Copy { dst, src, bytes } => self.copy(dst, src, *bytes),
            Inst::CopyDyn {
                dst,
                src,
                bytes,
                overlap,
            } => self.copy_dyn(*dst, *src, *bytes, *overlap),
            Inst::Fill { dst, byte, bytes } => self.fill(dst, *byte, *bytes),
            Inst::FillDyn { dst, byte, bytes } => self.fill_dyn(*dst, *byte, *bytes),
            Inst::Jmp(b) => {
                self.go(*b);
                Ok(())
            }
            Inst::Branch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => {
                let cc = self.compare(*cc, *a, *b, *w)?;
                self.branch(cc, *then_, *else_);
                Ok(())
            }
            Inst::Ret(v) => {
                if let Some(v) = v {
                    let from = self.from(Val::V(*v))?;
                    let to = match self.f.class(*v) {
                        Class::G => To::G(Reg::Ax),
                        Class::X => To::X(Xmm::Xmm0),
                    };
                    self.moves(vec![(to, from)])?;
                }
                self.epilogue()
            }
            Inst::Trap => self.put(Mnemonic::Int3, &[]),
            Inst::MovBits { .. }
            | Inst::Fp { .. }
            | Inst::Sqrt { .. }
            | Inst::FpSet { .. }
            | Inst::FpConv { .. }
            | Inst::IntToFp { .. }
            | Inst::FpToInt { .. }
            | Inst::FpBranch { .. } => self.float(inst),
            _ => self.int(inst),
        }
    }

    fn go(&mut self, to: BlockId) {
        if to != self.next {
            self.asm.jmp(self.blocks[to.index()]);
        }
    }

    fn branch(&mut self, cc: Cond, then_: BlockId, else_: BlockId) {
        if then_ == self.next {
            self.asm.jcc(cc.negated(), self.blocks[else_.index()]);
        } else {
            self.asm.jcc(cc, self.blocks[then_.index()]);
            self.go(else_);
        }
    }

    fn load_mem(&mut self, dst: VReg, mem: &Mem, w: Width) -> Res<()> {
        let at = self.mem(mem, w)?;
        if let Loc::X(x) = self.loc(dst)? {
            let op = if w == Width::D {
                Mnemonic::Movss
            } else {
                Mnemonic::MovsdX
            };
            return self.put(op, &[Operand::Xmm(x), at]);
        }
        let r = self.target(dst, &[])?;
        self.extend(r, at, w, false)?;
        self.store_result(dst, r)
    }

    fn store_mem(&mut self, mem: &Mem, src: Val, w: Width) -> Res<()> {
        let at = self.mem(mem, w)?;
        let src = match src {
            Val::Imm(_) => self.val(src, w)?,
            Val::V(v) => match self.loc(v)? {
                Loc::X(x) => {
                    let op = if w == Width::D {
                        Mnemonic::Movss
                    } else {
                        Mnemonic::MovsdX
                    };
                    return self.put(op, &[at, Operand::Xmm(x)]);
                }
                _ => Operand::Reg(self.in_reg(Reg::Ax, src, w)?, w),
            },
        };
        self.put(Mnemonic::Mov, &[at, src])
    }

    /// Widens `src`, a register or memory of width `w`, to 64 bits.
    fn extend(&mut self, r: Reg, src: Operand, w: Width, signed: bool) -> Res<()> {
        let (full, half) = (Operand::Reg(r, Width::Q), Operand::Reg(r, Width::D));
        match (w, signed) {
            (Width::Q, _) => match src == full {
                true => Ok(()),
                false => self.put(Mnemonic::Mov, &[full, src]),
            },
            (Width::D, false) => self.put(Mnemonic::Mov, &[half, src]),
            (Width::D, true) => self.put(Mnemonic::Movsxd, &[full, src]),
            (_, false) => self.put(Mnemonic::Movzx, &[half, src]),
            (_, true) => self.put(Mnemonic::Movsx, &[full, src]),
        }
    }
}

fn refused(m: Mnemonic, ops: &[Operand], e: EmitError) -> String {
    format!("`{}` {ops:?} is not encoded: {e:?}", m.name())
}
