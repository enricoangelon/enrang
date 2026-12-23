//! Mono MIR to VM code (M4 plan c.2; D:62-71): mechanical, one op per statement,
//! every type fact read from the shapes. A form the shapes cannot type becomes a
//! `Trap`, so a compiler bug stops at the statement that has it.

use enrang_base::{Idx, Span};
use enrang_hir::{CastKind, ConstValue, ConvKind, DefId, FieldIdx, IntrinsicKind};
use enrang_mir::{
    AggregateKind, BorrowOrigin, Callee, ClassHolder, ClassOp, ClosureFn, ConstKind, Constant,
    InstanceId, Local, Operand, Place, Proj, Rvalue, StatementKind, TerminatorKind,
};
use enrang_mono::{Case, MonoBody, MonoProgram, Shape, ShapeId, ShapeKind, TableRef, TagRepr};

use crate::code::*;
use crate::memory::{Ptr, Val};
use crate::oracle::Extent;

/// Where each static and each function is, which the image fixes.
pub struct Addresses {
    pub statics: Vec<Ptr>,
    pub functions: Vec<Ptr>,
}

type Res<T> = Result<T, String>;

struct Cx<'m> {
    m: &'m MonoProgram,
    at: &'m Addresses,
    b: &'m MonoBody,
    locals: Vec<LocalCode>,
    p: u64,
}

/// A place while its projections are walked: the shape here, the case a `Variant`
/// chose, and a two-word pointer not yet followed, since a field of its pointee is
/// a word of the pointer itself (b.1).
struct Walk {
    steps: Vec<Step>,
    shape: ShapeId,
    variant: Option<usize>,
    wide: bool,
    align: u64,
}

impl Walk {
    fn offset(&mut self, n: u64) {
        match self.steps.last_mut() {
            _ if n == 0 => {}
            Some(Step::Offset(o)) => *o += n,
            _ => self.steps.push(Step::Offset(n)),
        }
    }

    /// Follows a pending two-word pointer.
    fn follow(&mut self) {
        if std::mem::take(&mut self.wide) {
            self.steps.push(Step::LoadWide);
        }
    }
}

/// One instance's code; its blocks count from `block` in the run's counters.
pub fn predecode(m: &MonoProgram, at: &Addresses, inst: InstanceId, block: u32) -> Code {
    let b = &m.bodies[inst];
    let mut cx = Cx {
        m,
        at,
        b,
        locals: Vec::new(),
        p: m.ptr(),
    };
    cx.decide_locals();
    let mut ops = Vec::new();
    let mut spans = Vec::new();
    let mut used = Vec::new();
    let mut starts: Vec<u32> = Vec::new();
    for (i, mir) in b.body.blocks.iter_enumerated() {
        starts.push(ops.len() as u32);
        let first = mir.stmts.first().map_or(mir.term.span, |s| s.span);
        let units = mir.stmts.len() as u32 + 1;
        let block = block + i.0;
        ops.push(Op::Fuel { units, block });
        spans.push(first);
        used.push(0);
        for (n, st) in mir.stmts.iter().enumerate() {
            match cx.statement(&st.kind, st.span) {
                Ok(new) => ops.extend(new),
                Err(e) => ops.push(Op::Trap(e)),
            }
            spans.resize(ops.len(), st.panic_span());
            used.resize(ops.len(), n as u32 + 1);
        }
        match cx.terminator(&mir.term.kind) {
            Ok(op) => ops.push(op),
            Err(e) => ops.push(Op::Trap(e)),
        }
        spans.push(mir.term.span);
        used.push(units);
    }
    // Terminators name blocks until every block's start is known.
    for op in &mut ops {
        match op {
            Op::Jump(b) => *b = starts[*b as usize],
            Op::Switch {
                arms, otherwise, ..
            } => {
                arms.iter_mut().for_each(|a| a.1 = starts[a.1 as usize]);
                *otherwise = otherwise.map(|b| starts[b as usize]);
            }
            Op::Call {
                next: Next::At(b), ..
            } => *b = starts[*b as usize],
            _ => {}
        }
    }
    let retag = cx.result_borrows();
    let bytes = |l: &LocalCode| match l.mem {
        true => l.ty.size().next_multiple_of(8),
        false => 8,
    };
    Code {
        frame_bytes: 16 + cx.locals.iter().map(bytes).sum::<u64>(),
        locals: cx.locals,
        ops,
        spans,
        used,
        args: b.body.arg_count,
        sig_hash: b.sig_hash,
        retag,
        name: m.names[inst].clone(),
    }
}

impl<'m> Cx<'m> {
    fn shape(&self, id: ShapeId) -> &'m Shape {
        &self.m.shapes[id]
    }

    fn ty(&self, id: ShapeId) -> Ty {
        let s = self.shape(id);
        let bits = self.p as u8 * 8;
        match s.kind {
            ShapeKind::Int { bits, signed } => Ty::Scalar(Num::Int { bits, signed }),
            ShapeKind::Float { bits: 32 } => Ty::Scalar(Num::F32),
            ShapeKind::Float { .. } => Ty::Scalar(Num::F64),
            ShapeKind::Bool => Ty::Scalar(Num::Bool),
            ShapeKind::Fn { .. } | ShapeKind::Ptr { words: 1, .. } => Ty::Scalar(Num::Ptr { bits }),
            _ => Ty::Bytes {
                size: s.size,
                align: s.align,
            },
        }
    }

    fn word(&self) -> Num {
        Num::Ptr {
            bits: self.p as u8 * 8,
        }
    }

    /// Chooses slots and frame allocations (c.2): a scalar no reference, address
    /// or projection reaches into is a slot.
    fn decide_locals(&mut self) {
        let body = &self.b.body;
        let mut mem = vec![false; body.locals.len()];
        let mut lives = vec![false; body.locals.len()];
        let mut inside = |p: Place, itself: bool| match body.projs(p).first() {
            None if !itself => {}
            Some(Proj::Deref) => {}
            _ => mem[p.local.index()] = true,
        };
        for (_, p) in enrang_mir::places(body) {
            inside(p, false);
        }
        for block in body.blocks.iter() {
            for st in &block.stmts {
                match &st.kind {
                    StatementKind::Assign { value, .. } => match value {
                        Rvalue::Ref { place, .. }
                        | Rvalue::AddrOf(place)
                        | Rvalue::ClosureValue { env: place, .. } => inside(*place, true),
                        _ => {}
                    },
                    StatementKind::DropGlue(p) | StatementKind::SetTable { place: p, .. } => {
                        inside(*p, true)
                    }
                    StatementKind::StorageLive(l) => lives[l.index()] = true,
                    _ => {}
                }
            }
        }
        for (l, decl) in body.locals.iter_enumerated() {
            let ty = self.ty(self.b.locals[l]);
            self.locals.push(LocalCode {
                ty,
                // A value with no bytes needs a place only for its address.
                mem: mem[l.index()] || matches!(ty, Ty::Bytes { size, .. } if size > 0),
                whole_frame: !lives[l.index()],
                span: decl.span,
            });
        }
    }

    /// A local mono's MIR does not have: a descriptor, a block's address.
    fn hidden(&mut self, ty: Ty) -> u32 {
        self.locals.push(LocalCode {
            ty,
            mem: matches!(ty, Ty::Bytes { .. }),
            whole_frame: true,
            span: Span::DUMMY,
        });
        self.locals.len() as u32 - 1
    }

    fn walk(&self, p: Place) -> Res<Walk> {
        let shape = self.b.locals[p.local];
        let mut w = Walk {
            steps: Vec::new(),
            shape,
            variant: None,
            wide: false,
            align: self.shape(shape).align,
        };
        for &proj in self.b.body.projs(p) {
            self.project(&mut w, proj)?;
        }
        Ok(w)
    }

    fn project(&self, w: &mut Walk, proj: Proj) -> Res<()> {
        let s = self.shape(w.shape);
        let no = || Err(format!("`{}` has no {proj:?}", s.name));
        if let Proj::Variant(v) = proj {
            w.variant = Some(v.index());
            return Ok(());
        }
        if let (Proj::Field(f), true) = (proj, w.wide) {
            let Some(field) = s.fields.get(f.index()) else {
                return no();
            };
            if f.index() > 1 {
                return Err(format!("`{}` of a part of a string", field.name));
            }
            w.wide = false;
            w.offset(f.index() as u64 * self.p);
            w.shape = field.shape;
            w.align = self.p;
            return Ok(());
        }
        w.follow();
        match proj {
            Proj::Deref => match s.kind {
                ShapeKind::Ptr { to, words, .. } => {
                    w.wide = words == 2;
                    if words == 1 {
                        w.steps.push(Step::Load);
                    }
                    w.shape = to;
                }
                ShapeKind::StrPart { string } => {
                    w.wide = true;
                    w.shape = string;
                }
                _ => return no(),
            },
            Proj::Field(f) => {
                let field = match (&s.kind, w.variant.take()) {
                    (ShapeKind::Sum { cases, .. }, Some(v)) => {
                        cases.get(v).and_then(|c| c.fields.get(f.index()))
                    }
                    (_, None) => s.fields.get(f.index()),
                    _ => None,
                };
                let Some(field) = field else { return no() };
                w.offset(field.offset);
                w.shape = field.shape;
                let own = self.shape(w.shape).align;
                // Only a `@packed` class places a field off its alignment.
                let fits = field.offset.is_multiple_of(own) && s.align >= own && w.align >= s.align;
                w.align = if fits { own } else { 1 };
                return Ok(());
            }
            Proj::Index(l) => {
                let elem = self.elements(w)?;
                let size = self.shape(elem).size;
                w.steps.push(Step::Index { index: l.0, size });
                w.shape = elem;
            }
            Proj::ConstIndex(i) => {
                if let ShapeKind::Record { .. } = s.kind {
                    return self.project(w, Proj::Field(FieldIdx::new(i as usize)));
                }
                let elem = self.elements(w)?;
                w.offset(i * self.shape(elem).size);
                w.shape = elem;
            }
            Proj::Variant(_) => unreachable!("handled above"),
        }
        // The elements of a fixed array in a `@packed` class lie as it does.
        let packed = matches!(s.kind, ShapeKind::Fixed { .. }) && w.align < s.align;
        w.align = if packed { 1 } else { self.shape(w.shape).align };
        Ok(())
    }

    /// Goes to the first element of the array or view here; its element's shape.
    fn elements(&self, w: &mut Walk) -> Res<ShapeId> {
        match self.shape(w.shape).kind {
            ShapeKind::Array { elem } => {
                w.steps.push(Step::Load);
                Ok(elem)
            }
            ShapeKind::Fixed { elem, .. } | ShapeKind::Slice { elem } => Ok(elem),
            _ => Err(format!("`{}` has no elements", self.shape(w.shape).name)),
        }
    }

    fn finish(&self, local: Local, mut w: Walk) -> PlaceCode {
        w.follow();
        PlaceCode {
            local: local.0,
            mem: self.locals[local.index()].mem,
            steps: w.steps.into(),
            ty: self.ty(w.shape),
            align: w.align,
            shape: w.shape,
            raw: matches!(self.shape(w.shape).kind, ShapeKind::Ptr { raw: true, .. }),
        }
    }

    fn place(&self, p: Place) -> Res<PlaceCode> {
        Ok(self.finish(p.local, self.walk(p)?))
    }

    /// Word `n` of the two or three words at `p`, or of the two-word pointer that
    /// `p` is behind.
    fn word_of(&self, p: Place, n: u64) -> Res<PlaceCode> {
        let mut w = self.walk(p)?;
        w.wide = false;
        w.offset(n * self.p);
        let mut code = self.finish(p.local, w);
        code.ty = Ty::Scalar(self.word());
        code.align = self.p;
        Ok(code)
    }

    /// Where the value of a place with no bytes goes: nowhere.
    fn dest(&self, p: Place) -> Res<Option<PlaceCode>> {
        let code = self.place(p)?;
        Ok((code.ty.size() > 0).then_some(code))
    }

    fn operand_shape(&self, op: &Operand) -> Res<ShapeId> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => Ok(self.walk(*p)?.shape),
            Operand::Const(c) => self.shape_of(c.ty),
        }
    }

    fn shape_of(&self, ty: enrang_hir::Ty) -> Res<ShapeId> {
        let found = self.b.tys.get(&ty).copied();
        found.ok_or_else(|| format!("no shape of {ty:?}"))
    }

    /// An operand to be used at `want`'s shape.
    fn src(&self, op: &Operand, want: ShapeId) -> Res<Src> {
        match op {
            Operand::Const(c) => self.constant(c, want),
            Operand::Copy(p) | Operand::Move(p) => {
                let place = self.place(*p)?;
                if place.ty.size() == 0 {
                    return Ok(Src::Unit);
                }
                if place.ty.size() != self.ty(want).size() {
                    let (a, b) = (self.shape(place.shape), self.shape(want));
                    return Err(format!("`{}` where `{}` goes", a.name, b.name));
                }
                Ok(Src::Place {
                    place: Box::new(place),
                    moved: matches!(op, Operand::Move(_)),
                })
            }
        }
    }

    /// An operand at its own shape, with its type.
    fn own(&self, op: &Operand) -> Res<(Src, Ty)> {
        let shape = self.operand_shape(op)?;
        Ok((self.src(op, shape)?, self.ty(shape)))
    }

    /// A scalar operand.
    fn num(&self, op: &Operand) -> Res<(Src, Num)> {
        match self.own(op)? {
            (src, Ty::Scalar(num)) => Ok((src, num)),
            _ => Err("arithmetic on a value that is no scalar".to_owned()),
        }
    }

    fn constant(&self, c: &Constant, want: ShapeId) -> Res<Src> {
        let mask = match self.ty(want) {
            Ty::Scalar(n) if n.size() < 8 => (1u64 << (n.size() * 8)) - 1,
            _ => u64::MAX,
        };
        let value = match &c.kind {
            ConstKind::Value(v) => v,
            ConstKind::Inst(i) => return Ok(Src::Scalar(self.at.functions[i.index()].into())),
            ConstKind::Static(s) => return Ok(Src::Scalar(self.at.statics[s.index()].into())),
            ConstKind::LiteralAddr(_) => return Err("a literal mono left in place".to_owned()),
        };
        match *value {
            ConstValue::Int(bits, _) => Ok(Src::Scalar(Val::int(bits as u64 & mask))),
            ConstValue::Float(bits, _) => Ok(Src::Scalar(Val::int(bits & mask))),
            ConstValue::Bool(b) => Ok(Src::Scalar(Val::int(u64::from(b)))),
            ConstValue::Void => Ok(Src::Unit),
            ConstValue::Str(id) => {
                let bytes = self.m.strings.get(&id).ok_or("a text with no static")?;
                let len = self.m.statics[*bytes].bytes.len() as u64;
                let mut words = vec![self.at.statics[bytes.index()].into(), Val::int(len)];
                match self.shape(want).kind {
                    ShapeKind::Str => words.push(Val::int(0)),
                    ShapeKind::StrPart { .. } | ShapeKind::StrEither => {}
                    _ => return Err("a text where a whole `&string` goes".to_owned()),
                }
                Ok(Src::Words(words.into()))
            }
            ConstValue::FnAddr(_) | ConstValue::StaticAddr(_) | ConstValue::Overridden(_) => {
                Err("a constant mono did not resolve".to_owned())
            }
        }
    }

    fn pointee(&self, op: &Operand) -> Res<ShapeId> {
        let shape = self.operand_shape(op)?;
        match self.shape(shape).kind {
            ShapeKind::Ptr { to, .. } => Ok(to),
            _ => Err(format!("`{}` points at nothing", self.shape(shape).name)),
        }
    }

    // -----------------------------------------------------------------------------
    // Statements.

    fn statement(&mut self, kind: &StatementKind, span: Span) -> Res<Vec<Op>> {
        let one = |op| Ok(vec![op]);
        match kind {
            StatementKind::Nop => one(Op::Nop),
            StatementKind::StorageLive(l) => one(Op::Live(l.0)),
            // A temporary with no `StorageLive` lives for the whole frame. Where a
            // turn of a loop ends it, the next turn's begins.
            StatementKind::StorageDead(l) => one(match self.locals[l.index()].whole_frame {
                true => Op::Live(l.0),
                false => Op::Dead(l.0),
            }),
            StatementKind::Assign { dest, value } => {
                let mut ops = vec![self.assign(*dest, value)?];
                self.share_fields(*dest, matches!(value, Rvalue::Aggregate(..)), &mut ops)?;
                Ok(ops)
            }
            StatementKind::FieldInit { field, value } => {
                let mut ops = vec![self.set(*field, value)?];
                self.share_fields(*field, false, &mut ops)?;
                Ok(ops)
            }
            StatementKind::CheckBounds { index, len } => {
                let ((index, of), (len, _)) = (self.num(index)?, self.num(len)?);
                one(Op::CheckBounds { index, of, len })
            }
            StatementKind::CheckTag { place, variant } => {
                let code = self.place(*place)?;
                let ShapeKind::Sum { tag, cases } = &self.shape(code.shape).kind else {
                    return Err("a tag of no enum".to_owned());
                };
                one(Op::CheckTag {
                    tags: tags(tag, cases),
                    place: code,
                    tag: cases[variant.index()].tag,
                    null: cases[0].name == "null",
                })
            }
            StatementKind::CheckClass { place, op, via } => {
                let place = self.place(*place)?;
                let class = self.shape(place.shape).name.clone();
                let table = self.class_table(place.shape)?;
                one(Op::CheckClass(Box::new(ClassCheck {
                    place,
                    table,
                    op: class_op(*op),
                    class,
                    through_box: *via == ClassHolder::Box,
                })))
            }
            StatementKind::SetTable { place, class } => {
                let mut dest = self.place(*place)?;
                dest.ty = Ty::Scalar(self.word());
                dest.align = self.p;
                let table = self.class_table(self.shape_of(*class)?)?;
                one(Op::Set {
                    dest,
                    src: Src::Scalar(table),
                })
            }
            StatementKind::DropGlue(p) => {
                let place = self.place(*p)?;
                let shape = self.shape(place.shape);
                let none = || format!("`{}` has no drop glue", shape.name);
                let drop = shape.drop.ok_or_else(none)?;
                one(Op::Glue { place, drop })
            }
            StatementKind::Intrinsic { kind, args, dest } => {
                self.intrinsic(kind, args, *dest, span)
            }
            StatementKind::HostCall { id, args, dest } => {
                let args = args.iter().map(|a| self.own(a)).collect::<Res<_>>()?;
                let dest = dest.map(|d| self.dest(d)).transpose()?.flatten();
                one(Op::Host {
                    id: *id,
                    args,
                    dest,
                })
            }
            StatementKind::Drop(..) => Err("a `drop` before elaboration".to_owned()),
            StatementKind::Asm(_) => Err("`asm` has no meaning in the VM".to_owned()),
        }
    }

    /// How many bytes a borrow of `place` is of (c.7).
    fn extent(&self, place: &PlaceCode) -> Extent {
        // An object reached by its pointer alone may be of a class extending this one.
        let whole = matches!(place.steps.last(), Some(Step::Load));
        match self.shape(place.shape).kind {
            ShapeKind::Record { class: Some(_) } if whole => {
                Extent::Object(self.shape(place.shape).size)
            }
            _ => self.extent_behind(
                place.shape,
                matches!(place.steps.last(), Some(Step::LoadWide)),
            ),
        }
    }

    /// How many bytes a pointer to a `to` is of; `wide` when it has a second word.
    fn extent_behind(&self, to: ShapeId, wide: bool) -> Extent {
        let s = self.shape(to);
        match (&s.kind, wide) {
            (ShapeKind::Slice { elem }, _) => Extent::Each(self.shape(*elem).size),
            (ShapeKind::Iface { .. }, _) => Extent::Unknown,
            (_, true) => Extent::Each(1),
            (_, false) => Extent::Bytes(s.size),
        }
    }

    /// The references a value of `shape` has at `at` and after: itself, a nullable
    /// one's payload, a tuple's parts.
    fn references(&self, shape: ShapeId, at: u64, out: &mut Vec<PointerAt>) {
        let s = self.shape(shape);
        match &s.kind {
            ShapeKind::Ptr { to, words, .. } if s.name.starts_with('&') => {
                let extent = match self.shape(*to).kind {
                    ShapeKind::Record { class: Some(_) } => Extent::Object(self.shape(*to).size),
                    _ => self.extent_behind(*to, *words == 2),
                };
                out.push(PointerAt { at, extent });
            }
            ShapeKind::StrPart { .. } => out.push(PointerAt {
                at,
                extent: Extent::Each(1),
            }),
            ShapeKind::StrEither => out.push(PointerAt {
                at,
                extent: Extent::Text,
            }),
            ShapeKind::Sum { cases, .. } if cases[0].name == "null" => {
                for f in &cases[1].fields {
                    self.references(f.shape, at + f.offset, out);
                }
            }
            ShapeKind::Record { class: None } => {
                for f in &s.fields {
                    self.references(f.shape, at + f.offset, out);
                }
            }
            _ => {}
        }
    }

    /// The references of a writable result, with the arguments they come from (D:132).
    fn result_borrows(&self) -> Retag {
        let mut parts = Vec::new();
        if !self.b.retag.is_empty() {
            self.references(self.b.locals[Local(0)], 0, &mut parts);
        }
        Retag {
            parts,
            args: self.b.retag.iter().map(|k| k + 1).collect(),
        }
    }

    /// After a store into `dest`, makes what a `readonly &` field got a shared borrow:
    /// `dest` itself, or with `parts` each such field of it.
    fn share_fields(&self, dest: Place, parts: bool, ops: &mut Vec<Op>) -> Res<()> {
        let projs = self.b.body.projs(dest);
        let place = self.walk(dest)?;
        let mut found = Vec::new();
        if let Some((Proj::Field(f), base)) = projs.split_last() {
            let base = match base {
                [] => self.b.locals[dest.local],
                _ => {
                    let mut w = Walk {
                        steps: Vec::new(),
                        shape: self.b.locals[dest.local],
                        variant: None,
                        wide: false,
                        align: 1,
                    };
                    for &proj in base {
                        self.project(&mut w, proj)?;
                    }
                    w.shape
                }
            };
            let base = self.shape(base);
            if let ShapeKind::Record { .. } = base.kind
                && base.fields.get(f.index()).is_some_and(|f| f.shared_retag)
            {
                self.references(place.shape, 0, &mut found);
            }
        }
        if let (true, ShapeKind::Record { .. }) = (parts, &self.shape(place.shape).kind) {
            for f in self
                .shape(place.shape)
                .fields
                .iter()
                .filter(|f| f.shared_retag)
            {
                self.references(f.shape, f.offset, &mut found);
            }
        }
        for at in found {
            ops.push(Op::ShareField {
                place: self.place(dest)?,
                at,
            });
        }
        Ok(())
    }

    /// The address of the method table of the class `shape` is.
    fn class_table(&self, shape: ShapeId) -> Res<Val> {
        match &self.shape(shape).kind {
            ShapeKind::Record { class: Some(c) } => Ok(self.at.statics[c.table.index()].into()),
            _ => Err(format!("`{}` has no method table", self.shape(shape).name)),
        }
    }

    fn set(&self, dest: Place, value: &Operand) -> Res<Op> {
        let Some(place) = self.dest(dest)? else {
            return Ok(Op::Nop);
        };
        let src = self.src(value, place.shape)?;
        Ok(Op::Set { dest: place, src })
    }

    fn assign(&mut self, dest: Place, value: &Rvalue) -> Res<Op> {
        let expr = match value {
            Rvalue::Use(op) => return self.set(dest, op),
            Rvalue::ClosureReborrow(p) => return self.set(dest, &Operand::Copy(*p)),
            Rvalue::Convert(ConvKind::Upcast, op) => return self.set(dest, op),
            Rvalue::Convert(ConvKind::StringForm, op) => return self.string_form(dest, op),
            Rvalue::Aggregate(kind, ops) => return self.aggregate(dest, kind, ops),
            Rvalue::Len(p) => {
                let w = self.walk(*p)?;
                if let ShapeKind::Fixed { n, .. } = self.shape(w.shape).kind {
                    let src = Src::Scalar(Val::int(n));
                    let dest = self.place(dest)?;
                    return Ok(Op::Set { dest, src });
                }
                let src = Src::Place {
                    place: Box::new(self.word_of(*p, 1)?),
                    moved: false,
                };
                let dest = self.place(dest)?;
                return Ok(Op::Set { dest, src });
            }
            Rvalue::Ref {
                place,
                origin,
                excl,
            } => {
                let place = self.place(*place)?;
                Expr::Ref {
                    wide: matches!(place.steps.last(), Some(Step::LoadWide)),
                    extent: self.extent(&place),
                    place,
                    tag: match (excl, origin) {
                        (false, _) => Tag::Shared,
                        (true, BorrowOrigin::CompoundTarget) => Tag::Reserved,
                        (true, _) => Tag::Unique,
                    },
                }
            }
            Rvalue::AddrOf(place) => {
                let place = self.place(*place)?;
                Expr::Ref {
                    wide: matches!(place.steps.last(), Some(Step::LoadWide)),
                    place,
                    extent: Extent::Unknown,
                    tag: Tag::None,
                }
            }
            Rvalue::Binary(op, a, b) => {
                let ((a, num), (b, shift)) = (self.num(a)?, self.num(b)?);
                Expr::Binary {
                    op: *op,
                    num,
                    a,
                    b,
                    shift,
                }
            }
            Rvalue::Checked(op, a, b) => {
                let ((a, num), (b, shift)) = (self.num(a)?, self.num(b)?);
                Expr::Checked {
                    op: *op,
                    num,
                    a,
                    b,
                    shift,
                }
            }
            Rvalue::Unary(op, a) => {
                let (a, num) = self.num(a)?;
                Expr::Unary { op: *op, num, a }
            }
            Rvalue::CheckedNeg(a) => {
                let (a, num) = self.num(a)?;
                Expr::CheckedNeg { num, a }
            }
            Rvalue::Cast(kind, op, ty) => self.cast(*kind, op, *ty)?,
            Rvalue::Convert(kind, op) => self.convert(*kind, op, dest)?,
            Rvalue::Discriminant(p) => {
                let place = self.place(*p)?;
                let ShapeKind::Sum { tag, cases } = &self.shape(place.shape).kind else {
                    return Err("a tag of no enum".to_owned());
                };
                Expr::Discriminant {
                    tags: tags(tag, cases),
                    place,
                }
            }
            Rvalue::ClosureValue {
                func: ClosureFn::Inst(i),
                env,
            } => Expr::Closure {
                code: self.at.functions[i.index()].into(),
                env: self.place(*env)?,
            },
            Rvalue::ClosureValue { .. } | Rvalue::ArrowFn(_) => {
                return Err("a function mono did not resolve".to_owned());
            }
        };
        let dest = self.place(dest)?;
        Ok(Op::Eval {
            dest,
            expr: Box::new(expr),
        })
    }

    fn cast(&self, kind: CastKind, op: &Operand, to: enrang_hir::Ty) -> Res<Expr> {
        let target = self.shape_of(to)?;
        let name: Box<str> = self.shape(target).name.as_str().into();
        let Ty::Scalar(to) = self.ty(target) else {
            return Err("a cast to a type that is no scalar".to_owned());
        };
        if kind == CastKind::EnumToInt {
            let shape = self.operand_shape(op)?;
            let ShapeKind::Sum {
                tag: TagRepr::Direct { width },
                cases,
            } = &self.shape(shape).kind
            else {
                return Err("a discriminant of no enum".to_owned());
            };
            let cases = (cases.iter().map(|c| (c.tag, c.discr.unwrap_or(0)))).collect();
            let src = self.src(op, shape)?;
            let bits = Num::Int {
                bits: width * 8,
                signed: false,
            };
            return Ok(Expr::Cast {
                cast: Cast::Enum { cases, to },
                src,
                ty: Ty::Scalar(bits),
                name,
            });
        }
        if kind == CastKind::RefToRaw
            && let Operand::Copy(p) | Operand::Move(p) = op
        {
            // A two-word reference gives its address word.
            let place = Box::new(self.word_of(*p, 0)?);
            return Ok(Expr::Cast {
                cast: Cast::Bits,
                src: Src::Place {
                    place,
                    moved: false,
                },
                ty: Ty::Scalar(self.word()),
                name,
            });
        }
        let (src, from) = self.num(op)?;
        let cast = match kind {
            CastKind::IntToInt => Cast::Int { from, to },
            CastKind::IntToFloat => Cast::IntToFloat { from, to },
            CastKind::FloatToInt => Cast::FloatToInt { from, to },
            CastKind::FloatToFloat => Cast::FloatToFloat { from, to },
            CastKind::BoolToInt | CastKind::RawToRaw | CastKind::RefToRaw => Cast::Bits,
            CastKind::RawToUsize => Cast::RawToUsize,
            CastKind::UsizeToRaw => Cast::UsizeToRaw,
            CastKind::EnumToInt => unreachable!("handled above"),
        };
        Ok(Expr::Cast {
            cast,
            src,
            ty: Ty::Scalar(from),
            name,
        })
    }

    fn convert(&self, kind: ConvKind, op: &Operand, dest: Place) -> Res<Expr> {
        let (src, _) = self.own(op)?;
        let from = self.pointee(op)?;
        match kind {
            ConvKind::FixedToSlice => match self.shape(from).kind {
                ShapeKind::Fixed { n, .. } => Ok(Expr::Pair {
                    src,
                    second: Val::int(n),
                }),
                _ => Err("a view of no fixed array".to_owned()),
            },
            ConvKind::ArrayToSlice => match self.shape(from).kind {
                ShapeKind::Array { elem } => Ok(Expr::ArrayView {
                    src,
                    elem: self.shape(elem).size,
                }),
                _ => Err("a view of no array".to_owned()),
            },
            ConvKind::BoxToInterface | ConvKind::RefToInterface => {
                let to = self.walk(dest)?.shape;
                let ShapeKind::Ptr { to: iface, .. } = self.shape(to).kind else {
                    return Err("an interface value that is no reference".to_owned());
                };
                let table = match self.shape(from).ifaces.get(&iface) {
                    Some(TableRef::Static(t)) => TableSrc::Fixed(self.at.statics[t.index()].into()),
                    Some(TableRef::Indexed(n)) => TableSrc::Object(u64::from(*n) * self.p),
                    None => return Err(format!("`{}` has no table", self.shape(from).name)),
                };
                Ok(Expr::Iface { src, table })
            }
            ConvKind::Upcast | ConvKind::StringForm => unreachable!("handled by `assign`"),
        }
    }

    fn string_form(&self, dest: Place, op: &Operand) -> Res<Op> {
        let place = self.place(dest)?;
        let from = self.operand_shape(op)?;
        let src = self.src(op, from)?;
        let mut parts = Vec::new();
        self.form_parts(from, place.shape, 0, 0, &mut parts)?;
        Ok(Op::StringForm {
            dest: place,
            src,
            parts: parts.into(),
        })
    }

    fn form_parts(
        &self,
        a: ShapeId,
        b: ShapeId,
        from: u64,
        to: u64,
        out: &mut Vec<FormPart>,
    ) -> Res<()> {
        let (sa, sb) = (self.shape(a), self.shape(b));
        if a == b {
            let size = sa.size;
            out.push(FormPart::Copy { from, to, size });
            return Ok(());
        }
        match (&sa.kind, &sb.kind) {
            (ShapeKind::Ptr { words: 1, .. }, ShapeKind::StrPart { .. }) => {
                out.push(FormPart::Narrow { from, to });
            }
            (ShapeKind::Ptr { words: 1, .. }, ShapeKind::StrEither) => {
                out.push(FormPart::Mark { from, to });
            }
            (ShapeKind::StrEither, ShapeKind::Ptr { words: 1, .. }) => {
                out.push(FormPart::Unmark { from, to });
            }
            (ShapeKind::StrPart { .. }, ShapeKind::StrEither) => {
                let size = sa.size;
                out.push(FormPart::Copy { from, to, size });
            }
            (ShapeKind::StrEither, ShapeKind::StrPart { .. }) => {
                out.push(FormPart::Read { from, to });
            }
            (
                ShapeKind::Sum {
                    tag: TagRepr::Direct { width },
                    cases: ca,
                },
                ShapeKind::Sum { cases: cb, .. },
            ) => {
                let size = u64::from(*width);
                out.push(FormPart::Copy { from, to, size });
                for (x, y) in ca
                    .iter()
                    .zip(cb)
                    .flat_map(|(x, y)| x.fields.iter().zip(&y.fields))
                {
                    self.form_parts(x.shape, y.shape, from + x.offset, to + y.offset, out)?;
                }
            }
            (ShapeKind::Record { .. }, ShapeKind::Record { .. }) => {
                for (x, y) in sa.fields.iter().zip(&sb.fields) {
                    self.form_parts(x.shape, y.shape, from + x.offset, to + y.offset, out)?;
                }
            }
            _ => return Err(format!("`{}` and `{}` are no two forms", sa.name, sb.name)),
        }
        Ok(())
    }

    fn aggregate(&self, dest: Place, kind: &AggregateKind, ops: &[Operand]) -> Res<Op> {
        let Some(place) = self.dest(dest)? else {
            return Ok(Op::Nop);
        };
        let shape = self.shape(place.shape);
        let part = |at: u64, op: &Operand, want: ShapeId| -> Res<Part> {
            Ok(Part {
                at,
                src: self.src(op, want)?,
                ty: self.ty(want),
            })
        };
        let fields = |fields: &[enrang_mono::Field]| -> Res<Vec<Part>> {
            if fields.len() != ops.len() {
                return Err(format!("{} parts for {}", ops.len(), shape.name));
            }
            let each = fields.iter().zip(ops);
            each.map(|(f, op)| part(f.offset, op, f.shape)).collect()
        };
        let mut repeat = 1;
        let mut tag = None;
        let parts = match (kind, &shape.kind) {
            (AggregateKind::Fixed(_), ShapeKind::Fixed { elem, .. }) => {
                let size = self.shape(*elem).size;
                let each = ops.iter().enumerate();
                each.map(|(i, op)| part(i as u64 * size, op, *elem))
                    .collect::<Res<_>>()?
            }
            (AggregateKind::Repeat(n), ShapeKind::Fixed { elem, .. }) => {
                repeat = *n;
                vec![part(0, ops.first().ok_or("an empty repeat")?, *elem)?]
            }
            (_, ShapeKind::Record { class }) => {
                let mut parts = fields(&shape.fields)?;
                if class.is_some() {
                    let table = Part {
                        at: 0,
                        src: Src::Scalar(self.class_table(place.shape)?),
                        ty: Ty::Scalar(self.word()),
                    };
                    parts.insert(0, table);
                }
                parts
            }
            (_, ShapeKind::Sum { tag: repr, cases }) => {
                let case = match kind {
                    AggregateKind::Null => 0,
                    AggregateKind::Present => 1,
                    AggregateKind::Adt {
                        variant: Some(v), ..
                    } => v.index(),
                    _ => return Err(format!("no case of `{}`", shape.name)),
                };
                match repr {
                    TagRepr::Direct { width } => tag = Some((*width, cases[case].tag)),
                    TagRepr::Niche if case == 0 => {
                        let zero = [Val::default(), Val::default()];
                        let src = Src::Words(zero.into());
                        return Ok(Op::Set { dest: place, src });
                    }
                    TagRepr::Niche => {}
                }
                fields(&cases[case].fields)?
            }
            _ => return Err(format!("no aggregate makes `{}`", shape.name)),
        };
        Ok(Op::Build {
            dest: place,
            tag,
            parts: parts.into(),
            repeat,
        })
    }

    fn intrinsic(
        &mut self,
        kind: &IntrinsicKind,
        args: &[Operand],
        dest: Option<Place>,
        _span: Span,
    ) -> Res<Vec<Op>> {
        if let IntrinsicKind::AllocArray(elem) = kind {
            let dest = dest.ok_or("an array with nowhere to go")?;
            return self.alloc_array(self.shape_of(*elem)?, args, dest);
        }
        let to = dest.map(|d| self.dest(d)).transpose()?.flatten();
        let elem = || -> Res<(Ty, u64, ShapeId)> {
            let mut shape = self.pointee(args.first().ok_or("an intrinsic of nothing")?)?;
            // An atomic's cell is a class of one field.
            while let ShapeKind::Record { .. } = self.shape(shape).kind
                && let [only] = &self.shape(shape).fields[..]
                && only.offset == 0
            {
                shape = only.shape;
            }
            Ok((self.ty(shape), self.shape(shape).align, shape))
        };
        let cell = || match elem()?.0 {
            Ty::Scalar(num) => Ok(num),
            _ => Err("an atomic of no scalar".to_owned()),
        };
        let raw = |op: &Operand| -> Res<(Ty, u64)> {
            let shape = self.pointee(op)?;
            Ok((self.ty(shape), self.shape(shape).align))
        };
        let first = args.first();
        let op = match kind {
            IntrinsicKind::MemRead | IntrinsicKind::VolatileRead => {
                let (ty, align) = raw(first.ok_or("a read of nothing")?)?;
                Intr::Load { ty, align }
            }
            IntrinsicKind::PtrAdd => {
                let (ty, _) = raw(first.ok_or("a step from nothing")?)?;
                Intr::Step { size: ty.size() }
            }
            IntrinsicKind::ReadUnaligned => {
                let (ty, _) = raw(first.ok_or("a read of nothing")?)?;
                Intr::Load { ty, align: 1 }
            }
            IntrinsicKind::MemWrite | IntrinsicKind::VolatileWrite => {
                let (ty, align) = raw(first.ok_or("a write to nothing")?)?;
                Intr::Store {
                    ty,
                    align,
                    atomic: false,
                }
            }
            IntrinsicKind::WriteUnaligned => {
                let (ty, _) = raw(first.ok_or("a write to nothing")?)?;
                Intr::Store {
                    ty,
                    align: 1,
                    atomic: false,
                }
            }
            IntrinsicKind::AtomicLoad => {
                let (ty, align, _) = elem()?;
                Intr::Load { ty, align }
            }
            IntrinsicKind::AtomicStore => {
                let (ty, align, _) = elem()?;
                Intr::Store {
                    ty,
                    align,
                    atomic: true,
                }
            }
            IntrinsicKind::AtomicExchange => Intr::Exchange { ty: elem()?.0 },
            IntrinsicKind::AtomicAlu(op) => Intr::Alu {
                op: *op,
                num: cell()?,
            },
            IntrinsicKind::AtomicIncDecTest(inc) => Intr::IncDecTest {
                inc: *inc,
                num: cell()?,
            },
            IntrinsicKind::AtomicBitTest(set) => Intr::BitTest {
                set: *set,
                num: cell()?,
            },
            IntrinsicKind::AtomicCompareExchange => Intr::CompareExchange { num: cell()? },
            IntrinsicKind::AtomicFetchAdd => Intr::FetchAdd { num: cell()? },
            IntrinsicKind::AtomicFence => Intr::Fence,
            IntrinsicKind::MulWideU32 => Intr::MulWide,
            IntrinsicKind::DivWideU32 => Intr::DivWide,
            IntrinsicKind::MemCopy | IntrinsicKind::MemCopyOverlap => {
                let (ty, align) = raw(first.ok_or("a copy of nothing")?)?;
                Intr::Copy {
                    size: ty.size(),
                    align,
                    overlap: *kind == IntrinsicKind::MemCopyOverlap,
                }
            }
            IntrinsicKind::MemSet => Intr::Set,
            IntrinsicKind::ToBitsCanon => Intr::ToBits {
                num: self.num(first.ok_or("the bits of nothing")?)?.1,
            },
            IntrinsicKind::FromBits => Intr::FromBits,
            IntrinsicKind::IntWrap => {
                let (src, from) = self.num(first.ok_or("a wrap of nothing")?)?;
                let dest = to.ok_or("a wrap with nowhere to go")?;
                let Ty::Scalar(num) = dest.ty else {
                    return Err("a wrap to no integer".to_owned());
                };
                let expr = Expr::Cast {
                    cast: Cast::Wrap { from, to: num },
                    src,
                    ty: Ty::Scalar(from),
                    name: "".into(),
                };
                return Ok(vec![Op::Eval {
                    dest,
                    expr: Box::new(expr),
                }]);
            }
            IntrinsicKind::SliceFromRaw(t) => {
                let shape = self.shape(self.shape_of(*t)?);
                Intr::SliceFromRaw {
                    size: shape.size,
                    align: shape.align,
                }
            }
            IntrinsicKind::StrFromRaw => Intr::SliceFromRaw { size: 1, align: 1 },
            IntrinsicKind::IntAdd
            | IntrinsicKind::IntSub
            | IntrinsicKind::IntMul
            | IntrinsicKind::IntShl
            | IntrinsicKind::IntShr
            | IntrinsicKind::IntLess
            | IntrinsicKind::FloatCast
            | IntrinsicKind::CpuHas(_)
            | IntrinsicKind::SizeOf(_)
            | IntrinsicKind::AlignOf(_)
            | IntrinsicKind::OffsetOf(..)
            | IntrinsicKind::AllocArray(_) => {
                return Err(format!("`{}` left for the VM", kind.name()));
            }
        };
        let args = args.iter().map(|a| self.own(a)).collect::<Res<_>>()?;
        Ok(vec![Op::Intrinsic { op, args, dest: to }])
    }

    /// `[a, b, c]` at `T[]` (c.2): `__rt_alloc(size, align)`, then the elements and
    /// the descriptor; nothing is allocated for no element or a zero-sized one,
    /// whose capacity is then `usize.MAX` (A:1546).
    fn alloc_array(&mut self, elem: ShapeId, args: &[Operand], dest: Place) -> Res<Vec<Op>> {
        let (size, align) = (self.shape(elem).size, self.shape(elem).align);
        let word = Ty::Scalar(Num::Int {
            bits: self.p as u8 * 8,
            signed: false,
        });
        let mut ops = Vec::new();
        let mut block = None;
        if !args.is_empty() && size > 0 {
            let slot = self.hidden(Ty::Scalar(self.word()));
            let alloc = self.m.rt_alloc.ok_or("no `__rt_alloc`")?;
            let arg = |local: u32, bits: u64| Arg {
                local,
                src: Src::Scalar(Val::int(bits)),
                ty: word,
            };
            ops.push(Op::Call {
                target: Target::Direct(alloc),
                args: [arg(1, size * args.len() as u64), arg(2, align)].into(),
                dest: Some(PlaceCode {
                    local: slot,
                    mem: false,
                    steps: [].into(),
                    ty: Ty::Scalar(self.word()),
                    align: self.p,
                    shape: elem,
                    raw: true,
                }),
                next: Next::Follows,
            });
            block = Some(slot);
        }
        ops.push(Op::ArrayFill {
            dest: self.place(dest)?,
            block,
            elems: args.iter().map(|a| self.src(a, elem)).collect::<Res<_>>()?,
            elem: self.ty(elem),
            dangling: align,
        });
        Ok(ops)
    }

    // -----------------------------------------------------------------------------
    // Terminators.

    fn terminator(&mut self, kind: &TerminatorKind) -> Res<Op> {
        match kind {
            TerminatorKind::Goto(b) => Ok(Op::Jump(b.0)),
            TerminatorKind::Return => Ok(Op::Return),
            TerminatorKind::Unreachable => Err("reached what no path reaches".to_owned()),
            TerminatorKind::Switch {
                value,
                arms,
                otherwise,
            } => {
                let (value, num) = self.num(value)?;
                Ok(Op::Switch {
                    value,
                    ty: Ty::Scalar(num),
                    arms: arms.iter().map(|&(v, b)| (v as u64, b.0)).collect(),
                    otherwise: otherwise.map(|b| b.0),
                })
            }
            TerminatorKind::Call {
                callee,
                args,
                dest,
                next,
            } => {
                let mut given = args.iter().map(|a| self.own(a)).collect::<Res<Vec<_>>>()?;
                let target = match callee {
                    Callee::Inst(i) => Target::Direct(*i),
                    Callee::FnPtr(op) => {
                        let shape = self.operand_shape(op)?;
                        let ShapeKind::Fn { hash } = self.shape(shape).kind else {
                            return Err("a call of no function".to_owned());
                        };
                        Target::Fn {
                            value: self.src(op, shape)?,
                            hash,
                        }
                    }
                    Callee::ClosureLocal(l) => Target::Closure(self.place(Place::local(*l))?),
                    Callee::Virtual { method, table } => {
                        self.virtual_call(method.def, table, args, &mut given)?
                    }
                    _ => return Err("a callee mono did not resolve".to_owned()),
                };
                let locals = self.arg_locals(&target, args)?;
                let args = (locals.into_iter().zip(given))
                    .map(|(local, (src, ty))| Arg { local, src, ty })
                    .collect();
                Ok(Op::Call {
                    target,
                    args,
                    dest: self.dest(*dest)?,
                    next: next.map_or(Next::Never, |b| Next::At(b.0)),
                })
            }
        }
    }

    /// Which local of the callee each argument fills. A closure's environment takes
    /// the first; a call that leaves defaulted parameters out passes the supplied
    /// ones, the hidden ones, then the number supplied (A:937).
    fn arg_locals(&self, target: &Target, args: &[Operand]) -> Res<Vec<u32>> {
        let n = args.len() as u32;
        let first = 1 + u32::from(matches!(target, Target::Closure(_)));
        let plain = (first..first + n).collect();
        let Target::Direct(i) = target else {
            return Ok(plain);
        };
        let callee = &self.m.bodies[*i];
        let total = callee.body.arg_count;
        if n < total {
            let Some(Operand::Const(c)) = args.last() else {
                return Err("a call with too few arguments".to_owned());
            };
            let ConstKind::Value(ConstValue::Int(supplied, _)) = c.kind else {
                return Err("a call with too few arguments".to_owned());
            };
            let given = supplied as u32 + u32::from(callee.takes_this);
            let missing = total - n;
            return Ok((1..=n)
                .map(|k| if k <= given { k } else { k + missing })
                .collect());
        }
        if n > total {
            return Err("a call with too many arguments".to_owned());
        }
        for (k, op) in args.iter().enumerate() {
            let want = self.ty(callee.locals[Local::new(k + 1)]);
            let have = self.ty(self.operand_shape(op)?);
            if want.size() != have.size() {
                return Err(format!(
                    "argument {k} of `{}` has the wrong form",
                    self.name(*i)
                ));
            }
        }
        Ok(plain)
    }

    fn name(&self, i: InstanceId) -> String {
        self.m.names[i].clone().unwrap_or_else(|| i.to_string())
    }

    /// Where a dynamic call finds its code; an interface's receiver is passed as
    /// its object word alone.
    fn virtual_call(
        &self,
        method: DefId,
        table: &Operand,
        args: &[Operand],
        given: &mut [(Src, Ty)],
    ) -> Res<Target> {
        let shape = self.operand_shape(table)?;
        let ShapeKind::Ptr { to, words, .. } = self.shape(shape).kind else {
            return Err("a dynamic call on no reference".to_owned());
        };
        let word = Ty::Scalar(self.word());
        let read = |op: &Operand, n: u64| -> Res<Src> {
            let p = op.place().ok_or("a constant receiver")?;
            let place = Box::new(self.word_of(p, n)?);
            Ok(Src::Place {
                place,
                moved: false,
            })
        };
        let slot = match &self.shape(to).kind {
            ShapeKind::Record { class: Some(c) } => c.slots.get(&method),
            ShapeKind::Iface { slots } => slots.get(&method),
            _ => None,
        };
        let at = u64::from(*slot.ok_or("a method with no slot")?) * self.p;
        if words == 1 {
            return Ok(Target::Virtual {
                value: self.src(table, shape)?,
                at,
                object: true,
            });
        }
        if let (Some(op), Some(first)) = (args.first(), given.first_mut()) {
            *first = (read(op, 0)?, word);
        }
        Ok(Target::Virtual {
            value: read(table, 1)?,
            at,
            object: false,
        })
    }
}

/// The operation a failed `CheckClass` names (S:1503).
fn tags(tag: &TagRepr, cases: &[Case]) -> Tags {
    match tag {
        TagRepr::Direct { width } => {
            let mut cases: Box<[u64]> = cases.iter().map(|c| c.tag).collect();
            cases.sort_unstable();
            Tags::Stored {
                width: *width,
                cases,
            }
        }
        TagRepr::Niche => Tags::Niche,
    }
}

fn class_op(op: ClassOp) -> String {
    match op {
        ClassOp::Unbox => "`unbox`".to_owned(),
        ClassOp::Assign => "assignment".to_owned(),
        ClassOp::CopyOut => "copy".to_owned(),
        ClassOp::MoveThis(name) => format!("`{name}`"),
        ClassOp::Replace => "`mem.replace`".to_owned(),
        ClassOp::Swap => "`mem.swap`".to_owned(),
        ClassOp::Clone => "`clone`".to_owned(),
    }
}
