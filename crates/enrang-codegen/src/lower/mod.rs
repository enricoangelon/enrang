//! Mono MIR to LIR, for 64-bit targets (ARCHITECTURE 7.2-7.8). Every type fact
//! comes from the program's shapes, as in the VM, whose reading of each statement
//! this follows.
//!
//! A scalar that nothing points into is a register. Everything else lies in the
//! frame, or where the caller put it.

mod borrowed;
mod calls;
mod checks;
mod intrinsics;
mod places;
mod values;

use enrang_base::{Idx, Span};
use enrang_lir::{
    Arg, Base, BlockId, Class, Cond, FpWidth, Inst, LirFn, Mem, Site, SiteArg, SiteId, SlotId,
    SrcLoc, Sym, Target, VReg, Val, fill_unwritten,
};
use enrang_mir::{InstanceId, Local, Place, Proj, Rvalue, StatementKind, TerminatorKind};
use enrang_mono::{MonoBody, MonoProgram, Shape, ShapeId, ShapeKind};
use enrang_target::Width;

use crate::symbols::{Named, Symbols, inst_name};
use borrowed::{Borrowed, constants};

type Res<T> = Result<T, String>;

/// The type of a value that a register holds.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Num {
    /// A `bool` and an address are unsigned.
    Int(Width, bool),
    Fp(FpWidth),
}

const PTR: Num = Num::Int(Width::Q, false);

impl Num {
    fn class(self) -> Class {
        match self {
            Num::Int(..) => Class::G,
            Num::Fp(_) => Class::X,
        }
    }

    fn width(self) -> Width {
        match self {
            Num::Int(w, _) => w,
            Num::Fp(FpWidth::S) => Width::D,
            Num::Fp(FpWidth::D) => Width::Q,
        }
    }
}

/// Where a local is.
#[derive(Copy, Clone, Debug)]
enum Home {
    Reg(VReg, Num),
    /// Its bytes start here.
    Mem(Base),
    /// It has no bytes and nothing asks for its address.
    Nowhere,
}

struct Cx<'m, 's> {
    m: &'m MonoProgram,
    b: &'m MonoBody,
    syms: &'s mut Symbols,
    f: LirFn,
    homes: Vec<Home>,
    /// Where the caller wants a result that is no scalar.
    result: Option<VReg>,
    /// The block that instructions go to, and the blocks in the order they began.
    cur: BlockId,
    order: Vec<BlockId>,
    borrowed: Borrowed,
    /// The locals that only hold constants.
    constants: Vec<bool>,
    /// The narrow indices this block has checked, at 64 bits.
    checked: Vec<(Local, VReg)>,
    /// Pieces of the frame that one statement uses, and how many it has in use.
    temps: Vec<SlotId>,
    in_use: Vec<bool>,
    /// The statement's place in the source, in a function that a stack shows.
    loc: Option<SrcLoc>,
    trap: Option<BlockId>,
    /// Whether the program tells which blocks run.
    probed: bool,
}

/// `probes` is the number of the first block, in a program that tells which ones run.
pub fn lower(
    m: &MonoProgram,
    syms: &mut Symbols,
    inst: InstanceId,
    probes: Option<u32>,
) -> Res<LirFn> {
    let b = &m.bodies[inst];
    let mut cx = Cx {
        m,
        b,
        syms,
        f: LirFn {
            name: inst_name(m, inst),
            asm: b.asm,
            ..LirFn::default()
        },
        homes: Vec::new(),
        result: None,
        cur: BlockId(0),
        order: Vec::new(),
        borrowed: Borrowed::new(&b.body),
        constants: constants(&b.body),
        checked: Vec::new(),
        temps: Vec::new(),
        in_use: Vec::new(),
        loc: None,
        trap: None,
        probed: probes.is_some(),
    };
    let shown = m.names[inst].is_some();
    cx.f.blocks = vec![Vec::new(); b.body.blocks.len()];
    // The parameters are taken once, also where the function jumps back to its start.
    let first = enrang_mir::BlockId::ENTRY;
    let mut ends = b.body.blocks.iter().map(|b| &b.term.kind);
    let again = ends.any(|end| end.successors().contains(&first));
    let entry = match again {
        true => cx.block(),
        false => BlockId(0),
    };
    cx.start(entry);
    cx.settle_locals()?;
    if again {
        cx.emit(Inst::Jmp(BlockId(0)));
        cx.start(BlockId(0));
    }
    for (i, block) in b.body.blocks.iter_enumerated() {
        if i.0 != 0 {
            cx.start(BlockId(i.0));
        }
        cx.borrowed.enter(i.index());
        if let Some(first) = probes.filter(|_| !b.asm.naked) {
            let target = Target::Sym(cx.syms.sym(Named::Probe));
            cx.emit(Inst::Call {
                target,
                args: vec![Arg::Val(Val::Imm((first + i.0) as i32))],
                ret: None,
                loc: None,
            });
        }
        for st in &block.stmts {
            cx.at(shown, st.panic_span());
            cx.statement(&st.kind)
                .map_err(|e| format!("{e}, in {:?}", st.kind))?;
            cx.borrowed.pass(&st.kind);
        }
        cx.at(shown, block.term.span);
        cx.terminator(&block.term.kind)?;
    }
    Ok(cx.finish())
}

impl<'m> Cx<'m, '_> {
    fn shape(&self, id: ShapeId) -> &'m Shape {
        &self.m.shapes[id]
    }

    /// The register type of a shape, if a register can hold one.
    fn num(&self, id: ShapeId) -> Option<Num> {
        Some(match self.shape(id).kind {
            ShapeKind::Int { bits, signed } => {
                let width = match bits {
                    8 => Width::B,
                    16 => Width::W,
                    32 => Width::D,
                    _ => Width::Q,
                };
                Num::Int(width, signed)
            }
            ShapeKind::Float { bits: 32 } => Num::Fp(FpWidth::S),
            ShapeKind::Float { .. } => Num::Fp(FpWidth::D),
            ShapeKind::Bool => Num::Int(Width::B, false),
            ShapeKind::Fn { .. } | ShapeKind::Ptr { words: 1, .. } => PTR,
            _ => return None,
        })
    }

    fn shape_of(&self, ty: enrang_hir::Ty) -> Res<ShapeId> {
        let found = self.b.tys.get(&ty).copied();
        found.ok_or_else(|| format!("no shape of {ty:?}"))
    }

    // -------------------------------------------------------------------------
    // Blocks and instructions.

    fn emit(&mut self, inst: Inst) {
        self.f.blocks[self.cur.index()].push(inst);
    }

    /// Makes a block for `start` to begin later.
    fn block(&mut self) -> BlockId {
        self.f.blocks.push(Vec::new());
        BlockId(self.f.blocks.len() as u32 - 1)
    }

    fn start(&mut self, b: BlockId) {
        self.cur = b;
        self.checked.clear();
        self.order.push(b);
    }

    fn at(&mut self, shown: bool, span: Span) {
        self.loc = shown.then(|| self.syms.loc(span));
        self.in_use.fill(false);
    }

    /// Goes on in a new block when the comparison holds, and to `else_` if not.
    fn continue_if(&mut self, cc: Cond, a: Val, b: Val, w: Width, else_: BlockId) {
        let then_ = self.block();
        self.emit(Inst::Branch {
            cc,
            a,
            b,
            w,
            then_,
            else_,
        });
        self.start(then_);
    }

    /// Where a program goes that is not what its types say.
    fn trap(&mut self) -> BlockId {
        if let Some(b) = self.trap {
            return b;
        }
        let b = self.block();
        self.f.blocks[b.index()].push(Inst::Trap);
        *self.trap.insert(b)
    }

    fn g(&mut self) -> VReg {
        self.f.vreg(Class::G)
    }

    fn site(&mut self, target: Sym, args: Vec<SiteArg>) -> SiteId {
        let loc = self.loc;
        self.f.sites.push(Site { target, args, loc });
        SiteId(self.f.sites.len() as u32 - 1)
    }

    /// Room in the frame until the statement ends.
    fn temp(&mut self, size: u64, align: u64) -> Mem {
        let (size, align) = (size as u32, align as u32);
        let fits = |cx: &Self, i: usize| {
            let slot = cx.f.slots[cx.temps[i].index()];
            !cx.in_use[i] && slot.size >= size && slot.align >= align
        };
        let i = match (0..self.temps.len()).find(|&i| fits(self, i)) {
            Some(i) => i,
            None => {
                self.temps.push(self.f.slot(size, align));
                self.in_use.push(false);
                self.temps.len() - 1
            }
        };
        self.in_use[i] = true;
        Mem::at(Base::Slot(self.temps[i]), 0)
    }

    /// Numbers the blocks in the order they began, so that a value lives over few
    /// others.
    fn finish(mut self) -> LirFn {
        self.order.extend(self.trap);
        let mut numbers = vec![BlockId(0); self.f.blocks.len()];
        for (n, b) in self.order.iter().enumerate() {
            numbers[b.index()] = BlockId(n as u32);
        }
        let mut old = std::mem::take(&mut self.f.blocks);
        for b in &self.order {
            let mut block = std::mem::take(&mut old[b.index()]);
            for to in block
                .last_mut()
                .map(Inst::successors_mut)
                .unwrap_or_default()
            {
                *to = numbers[to.index()];
            }
            self.f.blocks.push(block);
        }
        fill_unwritten(&mut self.f);
        self.f
    }

    // -------------------------------------------------------------------------
    // Locals.

    /// Chooses where each local is, and takes the parameters there.
    fn settle_locals(&mut self) -> Res<()> {
        let body = &self.b.body;
        let mut inside = vec![false; body.locals.len()];
        let mut into = |p: Place, itself: bool| match body.projs(p).first() {
            None if !itself => {}
            Some(Proj::Deref) => {}
            _ => inside[p.local.index()] = true,
        };
        for (_, p) in enrang_mir::places(body) {
            into(p, false);
        }
        for st in body.blocks.iter().flat_map(|b| &b.stmts) {
            match &st.kind {
                StatementKind::Assign {
                    value:
                        Rvalue::Ref { place, .. }
                        | Rvalue::AddrOf(place)
                        | Rvalue::ClosureValue { env: place, .. },
                    ..
                }
                | StatementKind::DropGlue(place)
                | StatementKind::SetTable { place, .. } => into(*place, true),
                _ => {}
            }
        }
        let ret = self.b.locals[Local(0)];
        if self.num(ret).is_none() && self.shape(ret).size > 0 {
            let to = self.g();
            self.f.params.push(to);
            self.result = Some(to);
        }
        for l in 0..body.locals.len() {
            let id = self.b.locals[Local::new(l)];
            let shape = self.shape(id);
            let param = (1..=body.arg_count as usize).contains(&l);
            let home = match self.num(id) {
                Some(num) => {
                    let v = self.f.vreg(num.class());
                    if param {
                        self.f.params.push(v);
                    }
                    if inside[l] {
                        let slot = self.f.slot(shape.size as u32, shape.align as u32);
                        if param {
                            self.store(Mem::at(Base::Slot(slot), 0), Val::V(v), num);
                        }
                        Home::Mem(Base::Slot(slot))
                    } else {
                        Home::Reg(v, num)
                    }
                }
                None if shape.size == 0 && !inside[l] => Home::Nowhere,
                None if l == 0 && self.result.is_some() => Home::Mem(Base::V(self.result.unwrap())),
                None if param && shape.size > 0 => {
                    let at = self.g();
                    self.f.params.push(at);
                    Home::Mem(Base::V(at))
                }
                None => {
                    let size = u32::try_from(shape.size)
                        .ok()
                        .filter(|&s| s < 1 << 31)
                        .ok_or_else(|| format!("`{}` does not fit a stack", shape.name))?;
                    Home::Mem(Base::Slot(self.f.slot(size, shape.align as u32)))
                }
            };
            self.homes.push(home);
        }
        Ok(())
    }

    // -------------------------------------------------------------------------
    // Terminators.

    fn terminator(&mut self, kind: &TerminatorKind) -> Res<()> {
        match kind {
            TerminatorKind::Goto(b) => self.emit(Inst::Jmp(BlockId(b.0))),
            TerminatorKind::Unreachable => self.emit(Inst::Trap),
            TerminatorKind::Return => {
                let value = match self.homes[0] {
                    Home::Reg(v, _) => Some(v),
                    Home::Mem(base) => (self.num(self.b.locals[Local(0)]))
                        .map(|num| self.load(Mem::at(base, 0), num)),
                    Home::Nowhere => None,
                };
                self.emit(Inst::Ret(value));
            }
            TerminatorKind::Switch {
                value,
                arms,
                otherwise,
            } => {
                let (value, num) = self.scalar(value)?;
                let Num::Int(w, _) = num else {
                    return Err("a switch on no integer".to_owned());
                };
                let mask = u64::MAX >> (64 - w.bits());
                let mut arms: Vec<(u64, BlockId)> = (arms.iter())
                    .map(|&(v, b)| (v as u64 & mask, BlockId(b.0)))
                    .collect();
                // Of a `bool`'s two values one test tells.
                let both = w == Width::B && matches!(arms[..], [(0, _), (1, _)] | [(1, _), (0, _)]);
                let rest = match otherwise {
                    Some(b) => BlockId(b.0),
                    None if both => arms.pop().expect("two arms").1,
                    None => self.trap(),
                };
                arms.sort_unstable_by_key(|a| a.0);
                self.switch(value, w, &arms, rest);
            }
            TerminatorKind::Call {
                callee,
                args,
                dest,
                next,
            } => {
                self.call(callee, args, *dest)?;
                self.emit(match next {
                    Some(b) => Inst::Jmp(BlockId(b.0)),
                    None => Inst::Trap,
                });
            }
        }
        Ok(())
    }

    /// Up to four tests in a row, and halves of more.
    fn switch(&mut self, value: Val, w: Width, arms: &[(u64, BlockId)], rest: BlockId) {
        if arms.len() > 4 {
            let (low, high) = arms.split_at(arms.len() / 2);
            let [below, above] = [self.block(), self.block()];
            let middle = self.imm(high[0].0, w);
            self.emit(Inst::Branch {
                cc: Cond::B,
                a: value,
                b: middle,
                w,
                then_: below,
                else_: above,
            });
            self.start(below);
            self.switch(value, w, low, rest);
            self.start(above);
            return self.switch(value, w, high, rest);
        }
        for (i, &(v, to)) in arms.iter().enumerate() {
            let v = self.imm(v, w);
            let last = i + 1 == arms.len();
            let else_ = if last { rest } else { self.block() };
            self.emit(Inst::Branch {
                cc: Cond::E,
                a: value,
                b: v,
                w,
                then_: to,
                else_,
            });
            if last {
                return;
            }
            self.start(else_);
        }
        self.emit(Inst::Jmp(rest));
    }

    /// The address of a function or a static.
    fn address_of(&mut self, named: Named) -> VReg {
        let dst = self.g();
        if let Named::Static(s) = named
            && let Some(imm) = self.m.statics[s].fixed
        {
            self.emit(Inst::MovImm64 { dst, imm });
            return dst;
        }
        let sym = self.syms.sym(named);
        self.emit(Inst::Lea {
            dst,
            mem: Mem::at(Base::Sym(sym), 0),
        });
        dst
    }
}
