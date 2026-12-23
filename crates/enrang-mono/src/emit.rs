//! A writer of MIR: the shims mono makes whole and the statements a compiler form
//! becomes inside a body (M4 plan b.5, b.6), at a cursor that a call moves on.

use enrang_base::Span;
use enrang_hir::{CastKind, ConstValue, FieldIdx, IntrinsicKind, Tcx, Ty, TyKind, VariantIdx};
use enrang_mir::{
    BinOp, Block, BlockId, Body, BodyOwner, BorrowOrigin, Callee, Local, LocalDecl, LocalKind,
    MirPhase, Operand, Place, Proj, RegionId, Rvalue, ShimKind, Statement, StatementKind,
    Terminator, TerminatorKind,
};

pub struct Emit<'t> {
    pub tcx: &'t Tcx,
    pub body: Body,
    pub at: BlockId,
    pub span: Span,
    pub region: Option<RegionId>,
}

impl<'t> Emit<'t> {
    /// A new shim's body, its parameters `_1..`, at its first block.
    pub fn shim(tcx: &'t Tcx, kind: ShimKind, params: &[Ty], ret: Ty) -> Emit<'t> {
        let mut body = Body::new(BodyOwner::Shim(kind), ret, Span::DUMMY);
        body.phase = MirPhase::Mono;
        for &t in params {
            let arg = LocalDecl::new(t, LocalKind::Arg, Span::DUMMY);
            body.locals.push(arg);
        }
        body.arg_count = params.len() as u32;
        let mut e = Emit {
            tcx,
            body,
            at: BlockId::ENTRY,
            span: Span::DUMMY,
            region: None,
        };
        e.block();
        e
    }

    /// Goes on at the end of block `at` of `body`, whose terminator the statements
    /// written here replace.
    pub fn within(tcx: &'t Tcx, body: Body, at: BlockId) -> Emit<'t> {
        let term = &body.blocks[at].term;
        Emit {
            span: term.span,
            region: term.region,
            tcx,
            body,
            at,
        }
    }

    pub fn block(&mut self) -> BlockId {
        self.body.blocks.push(Block {
            stmts: Vec::new(),
            term: Terminator::new(TerminatorKind::Unreachable, self.span),
        })
    }

    /// Writes from here on into `block`.
    pub fn go(&mut self, block: BlockId) {
        self.at = block;
    }

    pub fn temp(&mut self, ty: Ty) -> Local {
        let decl = LocalDecl::new(ty, LocalKind::Temp, self.span);
        self.body.locals.push(decl)
    }

    pub fn push(&mut self, kind: StatementKind) {
        let mut st = Statement::new(kind, self.span);
        st.region = self.region;
        self.body.blocks[self.at].stmts.push(st);
    }

    pub fn end(&mut self, kind: TerminatorKind) {
        let mut term = Terminator::new(kind, self.span);
        term.region = self.region;
        self.body.blocks[self.at].term = term;
    }

    /// Ends this block going to `block`, and goes on there.
    pub fn flow(&mut self, block: BlockId) {
        self.end(TerminatorKind::Goto(block));
        self.go(block);
    }

    pub fn set(&mut self, dest: impl Into<Place>, value: Rvalue) {
        let dest = dest.into();
        self.push(StatementKind::Assign { dest, value });
    }

    pub fn put(&mut self, dest: impl Into<Place>, value: Operand) {
        self.set(dest, Rvalue::Use(value));
    }

    /// A new temporary holding `value`.
    pub fn hold(&mut self, ty: Ty, value: Rvalue) -> Local {
        let t = self.temp(ty);
        self.set(t, value);
        t
    }

    pub fn ty(&self, p: impl Into<Place>) -> Ty {
        let found = self.body.place_ty(self.tcx, p.into());
        found.map_or(self.tcx.common().error, |t| t.ty)
    }

    pub fn proj(&mut self, p: impl Into<Place>, projs: &[Proj]) -> Place {
        (projs.iter()).fold(p.into(), |p, &proj| self.body.project(p, proj))
    }

    pub fn deref(&mut self, p: impl Into<Place>) -> Place {
        self.proj(p, &[Proj::Deref])
    }

    pub fn field(&mut self, p: impl Into<Place>, f: usize) -> Place {
        self.proj(p, &[Proj::Field(FieldIdx(f as u32))])
    }

    /// Field `f` of case `v`.
    pub fn payload(&mut self, p: impl Into<Place>, v: VariantIdx, f: usize) -> Place {
        self.proj(p, &[Proj::Variant(v), Proj::Field(FieldIdx(f as u32))])
    }

    /// `&p`, exclusive for a parameter that writes.
    pub fn borrow(&mut self, p: impl Into<Place>, excl: bool) -> Operand {
        let place = p.into();
        let ty = self.tcx.mk_ref(self.ty(place));
        let value = Rvalue::Ref {
            place,
            origin: BorrowOrigin::AutoBorrow,
            excl,
        };
        Operand::Move(self.hold(ty, value).into())
    }

    /// The address of `p` as a `*to`.
    pub fn address(&mut self, p: impl Into<Place>, to: Ty) -> Local {
        let place = p.into();
        let own = self.tcx.mk_raw(self.ty(place));
        let at = self.hold(own, Rvalue::AddrOf(place));
        self.cast(CastKind::RawToRaw, at, self.tcx.mk_raw(to))
    }

    pub fn cast(&mut self, kind: CastKind, from: impl Into<Place>, to: Ty) -> Local {
        self.hold(to, Rvalue::Cast(kind, Operand::Copy(from.into()), to))
    }

    pub fn int(&self, n: i128, ty: Ty) -> Operand {
        let bits = match self.tcx.kind(ty) {
            TyKind::Int(int) => int.bits(u32::from(self.tcx.target().layout.ptr_bytes) * 8),
            _ => 128,
        };
        let bits = (n as u128) << (128 - bits) >> (128 - bits);
        Operand::constant(ConstValue::Int(bits, ty), ty)
    }

    /// A fixed text as a `&string`.
    pub fn text(&self, text: &str) -> Operand {
        let id = self.tcx.intern_str(text);
        let ty = self.tcx.mk_ref(self.tcx.common().str);
        Operand::constant(ConstValue::Str(id), ty)
    }

    pub fn call_into(&mut self, callee: Callee, args: Vec<Operand>, dest: impl Into<Place>) {
        let next = self.block();
        self.end(TerminatorKind::Call {
            callee,
            args,
            dest: dest.into(),
            next: Some(next),
        });
        self.go(next);
    }

    pub fn call(&mut self, callee: Callee, args: Vec<Operand>, ret: Ty) -> Local {
        let dest = self.temp(ret);
        self.call_into(callee, args, dest);
        dest
    }

    /// A call that never returns.
    pub fn call_never(&mut self, callee: Callee, args: Vec<Operand>) {
        let dest = self.temp(self.tcx.common().never);
        self.end(TerminatorKind::Call {
            callee,
            args,
            dest: dest.into(),
            next: None,
        });
    }

    pub fn intrinsic(&mut self, kind: IntrinsicKind, args: Vec<Operand>, ret: Ty) -> Local {
        let dest = self.temp(ret);
        self.push(StatementKind::Intrinsic {
            kind,
            args,
            dest: Some(dest.into()),
        });
        dest
    }

    pub fn binary(&mut self, op: BinOp, a: Operand, b: Operand, ty: Ty) -> Local {
        self.hold(ty, Rvalue::Binary(op, a, b))
    }

    /// Goes to a new block where `cond` holds, and gives the one where it does not.
    pub fn when(&mut self, cond: Local) -> BlockId {
        let (yes, no) = (self.block(), self.block());
        self.end(TerminatorKind::Switch {
            value: Operand::Copy(cond.into()),
            arms: vec![(0, no)],
            otherwise: Some(yes),
        });
        self.go(yes);
        no
    }

    /// Switches on the case of `p`: `arm` writes each one's block, which goes on to
    /// the block after unless it ended itself (`false`).
    pub fn cases(&mut self, p: Place, n: usize, mut arm: impl FnMut(&mut Self, usize) -> bool) {
        let ty = self.ty(p);
        let tag = self.hold(self.tcx.common().u32, Rvalue::Discriminant(p));
        let after = self.block();
        let mut arms = Vec::new();
        let from = self.at;
        for i in 0..n {
            let b = self.block();
            let v = VariantIdx(i as u32);
            arms.push((enrang_mir::tag_value(self.tcx, ty, v), b));
            self.go(b);
            if arm(self, i) {
                self.end(TerminatorKind::Goto(after));
            }
        }
        self.go(from);
        self.end(TerminatorKind::Switch {
            value: Operand::Copy(tag.into()),
            arms,
            otherwise: None,
        });
        self.go(after);
    }

    /// Runs `each` with a local that counts from 0 below the length of `p`, or
    /// from the last element back to 0.
    pub fn elements(&mut self, p: Place, back: bool, each: impl FnOnce(&mut Self, Local)) {
        let isize = self.tcx.common().isize;
        let bool = self.tcx.common().bool;
        let len = self.hold(isize, Rvalue::Len(p));
        let i = self.temp(isize);
        let start = match back {
            true => Operand::Copy(len.into()),
            false => self.int(0, isize),
        };
        self.put(i, start);
        let head = self.block();
        self.flow(head);
        let limit = match back {
            true => self.int(0, isize),
            false => Operand::Copy(len.into()),
        };
        let op = if back { BinOp::Gt } else { BinOp::Lt };
        let more = self.binary(op, Operand::Copy(i.into()), limit, bool);
        let after = self.when(more);
        let step = |e: &mut Self, op| {
            let one = e.int(1, isize);
            e.set(i, Rvalue::Binary(op, Operand::Copy(i.into()), one));
        };
        if back {
            step(self, BinOp::Sub);
        }
        each(self, i);
        if !back {
            step(self, BinOp::Add);
        }
        self.end(TerminatorKind::Goto(head));
        self.go(after);
    }

    pub fn ret(mut self) -> Body {
        self.end(TerminatorKind::Return);
        self.body
    }
}
