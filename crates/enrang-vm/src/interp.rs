//! The interpreter (M4 plan c.4, c.5; D:62-71, D:104): runs [`Code`] op by op.
//!
//! A frame's locals are cells: a slot holds a scalar, and any other local's cell
//! holds the address of its own allocation, live from its `StorageLive`. Values
//! wider than a scalar move as [`Blob`]s, so a copy keeps the init bits and
//! provenance it read.

use std::sync::Arc;

use enrang_base::{Idx, Span};
use enrang_mir::{InstanceId, UnOp};

use crate::arith;
use crate::code::*;
use crate::faults::{Fault, FaultKind, FrameLine};
use crate::memory::{Access, Blob, Kind, Memory, Prov, Ptr, Val};
use crate::oracle::Extent;
use crate::{PreparedProgram, VmConfig};

/// A value between a caller and its callee.
#[derive(Clone, Debug)]
pub enum Value {
    Unit,
    Scalar(Val),
    Blob(Blob),
}

/// Why the run stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    Exit(i32),
    Panic(String),
    Fault(Fault),
    OutOfFuel,
    /// `RunUntil::Fuel`'s units are used; the run goes on from here.
    Paused,
}

impl From<Fault> for Stop {
    fn from(f: Fault) -> Stop {
        Stop::Fault(f)
    }
}

type Run<T> = Result<T, Stop>;

#[derive(Copy, Clone, Debug, Default)]
struct Cell {
    val: Val,
    /// A slot's value is set, or a memory local is live.
    set: bool,
}

#[derive(Copy, Clone, Debug)]
pub struct Frame {
    pub inst: InstanceId,
    /// The op running, or the call this frame waits in.
    pub pc: u32,
    base: u32,
    /// A glue call's place, uninitialised once the glue returns.
    dropping: Option<(Ptr, u64)>,
}

pub struct Machine {
    pub prog: Arc<PreparedProgram>,
    pub cfg: VmConfig,
    pub mem: Memory,
    cells: Vec<Cell>,
    pub frames: Vec<Frame>,
    stack_bytes: u64,
    pub fuel: u64,
    /// The fuel this run may use, the config's limit or a pause before it.
    stop_at: u64,
    pub blocks: Vec<u64>,
    /// The arguments of the call being made, kept to reuse its buffer.
    args: Vec<(u32, Value)>,
    /// Under `--oracle`, the exclusive arguments the writable result of a frame may
    /// come from, by the frame's depth.
    sources: Vec<(usize, Vec<Ptr>)>,
    pub host: crate::host::Host,
}

fn uninit(what: &str) -> Stop {
    Stop::Fault(Fault::new(FaultKind::UninitialisedRead, what.to_owned()))
}

fn invalid(what: String) -> Stop {
    Stop::Fault(Fault::new(FaultKind::InvalidValue, what))
}

fn trap(what: &str) -> Stop {
    Stop::Fault(Fault::internal(what))
}

impl Machine {
    pub fn new(prog: Arc<PreparedProgram>, cfg: VmConfig) -> Machine {
        let mut mem = prog.image.clone();
        mem.borrows.on = cfg.oracle;
        Machine {
            mem,
            cells: Vec::new(),
            frames: Vec::new(),
            stack_bytes: 0,
            fuel: 0,
            stop_at: u64::MAX,
            blocks: vec![0; prog.block_count as usize],
            args: Vec::new(),
            sources: Vec::new(),
            host: crate::host::Host::new(&cfg),
            prog,
            cfg,
        }
    }

    fn p(&self) -> u64 {
        self.prog.ptr
    }

    /// The op's span in frame `f`.
    fn span_of(&self, f: &Frame) -> Span {
        self.prog.codes[f.inst.index()].spans[f.pc as usize]
    }

    /// The user's own frames, innermost first ([D36]).
    pub fn user_stack(&self) -> Vec<FrameLine> {
        let mut out = Vec::new();
        for f in self.frames.iter().rev() {
            if let Some(name) = &self.prog.codes[f.inst.index()].name {
                out.push(FrameLine {
                    function: name.clone(),
                    at: self.span_of(f),
                });
            }
        }
        out
    }

    /// Where in the user's code the run is: the innermost user frame's place, or,
    /// with none, the running op's.
    pub fn user_span(&self) -> Span {
        let user = |f: &&Frame| self.prog.codes[f.inst.index()].name.is_some();
        match self.frames.iter().rev().find(user) {
            Some(f) => self.span_of(f),
            None => self.frames.last().map_or(Span::DUMMY, |f| self.span_of(f)),
        }
    }

    // -----------------------------------------------------------------------------
    // Frames.

    /// Starts `inst` with its arguments in cells or blobs, by callee local.
    pub fn enter(
        &mut self,
        prog: &PreparedProgram,
        inst: InstanceId,
        args: &mut Vec<(u32, Value)>,
    ) -> Run<()> {
        let code = &prog.codes[inst.index()];
        self.stack_bytes += code.frame_bytes;
        if self.stack_bytes > self.cfg.limits.max_stack {
            self.stack_bytes -= code.frame_bytes;
            return Err(Stop::Panic("stack overflow".to_owned()));
        }
        let base = self.cells.len();
        self.cells.resize(base + code.locals.len(), Cell::default());
        for (i, l) in code.locals.iter().enumerate() {
            if l.mem && l.whole_frame {
                self.make_live(base + i, l)?;
            }
        }
        self.frames.push(Frame {
            inst,
            pc: 0,
            base: base as u32,
            dropping: None,
        });
        if self.mem.borrows.on && !code.retag.args.is_empty() {
            let mut from = Vec::new();
            for (local, value) in args.iter() {
                match value {
                    _ if !code.retag.args.contains(local) => {}
                    Value::Scalar(v) => from.push(v.ptr()),
                    Value::Blob(b) => from.extend(self.mem.pointers(b)),
                    Value::Unit => {}
                }
            }
            if from.iter().any(|p| p.is_exclusive()) {
                self.sources.push((self.frames.len() - 1, from));
            }
        }
        for (local, value) in args.drain(..) {
            let l = &code.locals[local as usize];
            let cell = base + local as usize;
            match (value, l.mem) {
                (Value::Scalar(val), false) => self.cells[cell] = Cell { val, set: true },
                (Value::Scalar(val), true) => {
                    let at = self.cells[cell].val.ptr();
                    self.mem.store(at, l.ty.size(), 1, val)?;
                }
                (Value::Blob(b), true) => {
                    let at = self.cells[cell].val.ptr();
                    self.mem.write_blob(at, &b, 1)?;
                    self.mem.recycle(b);
                }
                (Value::Blob(b), false) => {
                    let size = l.ty.size();
                    let val = self.mem.pick(&b, 0, size);
                    let val = val.ok_or_else(|| uninit("an argument that was never set"))?;
                    self.cells[cell] = Cell { val, set: true };
                }
                (Value::Unit, _) => {}
            }
        }
        Ok(())
    }

    fn make_live(&mut self, cell: usize, l: &LocalCode) -> Run<()> {
        let (size, align) = match l.ty {
            Ty::Scalar(n) => (n.size(), n.size()),
            Ty::Bytes { size, align } => (size, align),
        };
        let at = self.mem.alloc(Kind::Frame, size, align, l.span);
        let at = at.ok_or_else(|| Stop::Panic("stack overflow".to_owned()))?;
        self.cells[cell] = Cell {
            val: at.into(),
            set: true,
        };
        Ok(())
    }

    fn end_live(&mut self, cell: usize, site: Span) {
        if self.cells[cell].set {
            self.mem.drop_frame(self.cells[cell].val.prov.alloc, site);
            self.cells[cell].set = false;
        }
    }

    /// Leaves the running frame with its result, freeing its locals, and finishes
    /// the drop it was the glue of.
    fn leave(&mut self, prog: &PreparedProgram) -> Run<Value> {
        let frame = *self.frames.last().expect("a running frame");
        let code = &prog.codes[frame.inst.index()];
        let site = code.spans[frame.pc as usize];
        let base = frame.base as usize;
        let (ret, l) = (self.cells[base], &code.locals[0]);
        let value = match (l.mem, l.ty.size()) {
            (_, 0) => Value::Unit,
            // The caller may keep it in a slot.
            (true, size) if matches!(l.ty, Ty::Scalar(_)) => {
                Value::Scalar(self.mem.load(ret.val.ptr(), size, 1)?)
            }
            (true, _) => {
                self.cells[base].set = false;
                Value::Blob(self.mem.end(ret.val.prov.alloc, site))
            }
            (false, _) if ret.set => Value::Scalar(ret.val),
            (false, _) => return Err(uninit("a result that was never set")),
        };
        for (i, l) in code.locals.iter().enumerate() {
            if l.mem {
                self.end_live(base + i, site);
            }
        }
        self.cells.truncate(base);
        self.stack_bytes -= code.frame_bytes;
        self.frames.pop();
        let depth = self.frames.len();
        let value = match self.sources.pop_if(|s| s.0 == depth) {
            Some((_, from)) => self.retag(value, &code.retag.parts, &from)?,
            None => value,
        };
        if let Some((at, size)) = frame.dropping {
            self.mem.deinit(at, size)?;
        }
        Ok(value)
    }

    /// A writable result, each of its references borrowed from the argument of `from`
    /// it came from.
    fn retag(&mut self, value: Value, parts: &[PointerAt], from: &[Ptr]) -> Run<Value> {
        let w = self.p();
        let mut value = value;
        for part in parts {
            let (at, count) = match &value {
                Value::Scalar(v) => (Some(*v), None),
                Value::Blob(b) => (
                    self.mem.pick(b, part.at, w),
                    self.mem.pick_within(b, part.at + w, w),
                ),
                Value::Unit => (None, None),
            };
            // A `null` has no pointer.
            let Some(at) = at.filter(|v| v.prov != Prov::NONE) else {
                continue;
            };
            let count = count.map_or(0, |v| v.bits);
            let new = self
                .mem
                .reborrow_result(at.ptr(), part.extent, count, from)?;
            match &mut value {
                Value::Blob(b) => b.put(part.at, w, new.into(), w),
                v => *v = Value::Scalar(new.into()),
            }
        }
        Ok(value)
    }

    // -----------------------------------------------------------------------------
    // Places and operands.

    /// The address of a place, and the second word of the pointer it ends with.
    #[inline]
    fn locate(&mut self, base: usize, p: &PlaceCode) -> Run<(Ptr, Val)> {
        let cell = self.cells[base + p.local as usize];
        if !cell.set {
            return Err(match p.mem {
                true => Stop::Fault(Fault::new(
                    FaultKind::UseAfterFree,
                    "a local used outside its scope".to_owned(),
                )),
                false => uninit("a local read before it is set"),
            });
        }
        let mut here = cell.val.ptr();
        let mut second = Val::default();
        // A slot's value is the word its first step would load.
        let steps = match (p.mem, p.steps.first()) {
            (true, _) => &p.steps[..],
            (false, Some(Step::Load)) => &p.steps[1..],
            _ => return Err(trap("a place inside a slot")),
        };
        for step in steps {
            match *step {
                Step::Offset(n) => here = here.add(n),
                Step::Load => here = self.mem.load(here, self.prog.ptr, self.prog.ptr)?.ptr(),
                Step::LoadWide => {
                    let w = self.prog.ptr;
                    second = self.mem.load(here.add(w), w, w)?;
                    here = self.mem.load(here, w, w)?.ptr();
                }
                Step::Index { index, size } => {
                    let i = self.index(base, index)?;
                    here = here.add(i.wrapping_mul(size));
                }
            }
        }
        Ok((here, second))
    }

    fn index(&mut self, base: usize, local: u32) -> Run<u64> {
        let cell = self.cells[base + local as usize];
        let f = self.frames.last().expect("a running frame");
        let l = self.prog.codes[f.inst.index()].locals[local as usize];
        let num = match l.ty {
            Ty::Scalar(n) => n,
            Ty::Bytes { .. } => return Err(trap("an index that is no integer")),
        };
        let bits = match (l.mem, cell.set) {
            (_, false) => return Err(uninit("an index read before it is set")),
            (true, _) => self.mem.load(cell.val.ptr(), num.size(), 1)?.bits,
            (false, _) => cell.val.bits,
        };
        Ok(arith::wide(bits, num) as u64)
    }

    #[inline]
    fn scalar(&mut self, base: usize, src: &Src, num: Num) -> Run<Val> {
        let (place, moved) = match src {
            Src::Scalar(v) => return Ok(*v),
            Src::Place { place, moved } => (place, *moved),
            Src::Words(_) | Src::Unit => return Err(trap("a scalar that is none")),
        };
        if let Some(slot) = place.slot() {
            let cell = &mut self.cells[base + slot];
            if !cell.set {
                return Err(uninit("a local read before it is set"));
            }
            let val = cell.val;
            cell.set = !moved;
            return Ok(val);
        }
        let (at, _) = self.locate(base, place)?;
        let mut val = self.mem.load(at, num.size(), place.align)?;
        if place.raw {
            val = val.ptr().untagged().into();
        }
        if num == Num::Bool && val.bits > 1 {
            return Err(invalid(format!("a `bool` of {}", val.bits)));
        }
        if moved {
            self.mem.deinit(at, num.size())?;
        }
        Ok(val)
    }

    fn blob(&mut self, base: usize, src: &Src, size: u64) -> Run<Blob> {
        match src {
            Src::Place { place, moved } => {
                let (at, _) = self.locate(base, place)?;
                let blob = self.mem.read_blob(at, size, place.align)?;
                if *moved {
                    self.mem.deinit(at, size)?;
                }
                Ok(blob)
            }
            Src::Words(words) => {
                let w = self.p();
                let mut blob = self.mem.blob(size);
                for (i, &v) in words.iter().enumerate() {
                    self.mem.put(&mut blob, i as u64 * w, w, v);
                }
                Ok(blob)
            }
            Src::Unit => Ok(self.mem.blob(0)),
            Src::Scalar(_) => Err(trap("an aggregate that is a scalar")),
        }
    }

    fn value(&mut self, base: usize, src: &Src, ty: Ty) -> Run<Value> {
        match (src, ty) {
            (Src::Unit, _) => Ok(Value::Unit),
            (_, Ty::Scalar(num)) => Ok(Value::Scalar(self.scalar(base, src, num)?)),
            (_, Ty::Bytes { size, .. }) => Ok(Value::Blob(self.blob(base, src, size)?)),
        }
    }

    #[inline]
    fn put(&mut self, base: usize, dest: &PlaceCode, val: Val) -> Run<()> {
        if let Some(slot) = dest.slot() {
            self.cells[base + slot] = Cell { val, set: true };
            return Ok(());
        }
        let (at, _) = self.locate(base, dest)?;
        Ok(self.mem.store(at, dest.ty.size(), dest.align, val)?)
    }

    fn put_blob(&mut self, base: usize, dest: &PlaceCode, blob: Blob) -> Run<()> {
        let (at, _) = self.locate(base, dest)?;
        self.mem.write_blob(at, &blob, dest.align)?;
        self.mem.recycle(blob);
        Ok(())
    }

    pub fn put_value(&mut self, base: usize, dest: &PlaceCode, value: Value) -> Run<()> {
        match value {
            Value::Scalar(v) => self.put(base, dest, v),
            Value::Blob(b) => self.put_blob(base, dest, b),
            Value::Unit => Ok(()),
        }
    }

    fn put_pair(&mut self, base: usize, dest: &PlaceCode, a: Val, b: Val) -> Run<()> {
        let w = self.p();
        let mut blob = self.mem.blob(2 * w);
        self.mem.put(&mut blob, 0, w, a);
        self.mem.put(&mut blob, w, w, b);
        self.put_blob(base, dest, blob)
    }

    // -----------------------------------------------------------------------------
    // The loop.

    /// Runs until the program ends, or has used `budget` more units of fuel.
    pub fn run(&mut self, budget: Option<u64>) -> Stop {
        let limit = self.cfg.limits.fuel.unwrap_or(u64::MAX);
        let pause = budget.map_or(u64::MAX, |n| self.fuel.saturating_add(n));
        self.stop_at = limit.min(pause);
        let prog = Arc::clone(&self.prog);
        loop {
            match self.steps(&prog) {
                Ok(()) => {}
                Err(Stop::OutOfFuel) if pause < limit => return Stop::Paused,
                Err(stop) => {
                    if matches!(stop, Stop::Panic(_) | Stop::Fault(_)) {
                        self.refund();
                    }
                    return stop;
                }
            }
        }
    }

    /// Gives back the fuel of the statements after the one the run stopped in.
    fn refund(&mut self) {
        let Some(f) = self.frames.last() else { return };
        let code = &self.prog.codes[f.inst.index()];
        let pc = f.pc as usize;
        let entry = code.ops[..=pc]
            .iter()
            .rposition(|op| matches!(op, Op::Fuel { .. }));
        if let Some(Op::Fuel { units, .. }) = entry.map(|i| &code.ops[i]) {
            self.fuel -= u64::from(units - code.used[pc]);
        }
    }

    /// Runs the top frame until it calls or returns.
    fn steps(&mut self, prog: &PreparedProgram) -> Run<()> {
        let top = self.frames.len() - 1;
        let Frame { inst, pc, base, .. } = self.frames[top];
        let code = &prog.codes[inst.index()];
        let base = base as usize;
        let mut pc = pc as usize;
        loop {
            let op = &code.ops[pc];
            // A panic, a fault and an allocation read where the run is.
            self.frames[top].pc = pc as u32;
            if self.mem.borrows.on {
                self.mem.borrows.now = self.span_of(&self.frames[top]);
            }
            match op {
                Op::Fuel { units, block } => {
                    let used = self.fuel + u64::from(*units);
                    if used > self.stop_at {
                        return Err(Stop::OutOfFuel);
                    }
                    self.fuel = used;
                    self.blocks[*block as usize] += 1;
                }
                Op::Set { dest, src } => match dest.ty {
                    Ty::Scalar(num) => {
                        let v = self.scalar(base, src, num)?;
                        self.put(base, dest, v)?;
                    }
                    Ty::Bytes { size, .. } => {
                        let blob = self.blob(base, src, size)?;
                        self.put_blob(base, dest, blob)?;
                    }
                },
                Op::Eval { dest, expr } => self.eval(base, dest, expr)?,
                Op::Jump(to) => {
                    pc = *to as usize;
                    continue;
                }
                Op::Switch {
                    value,
                    ty,
                    arms,
                    otherwise,
                } => {
                    let Ty::Scalar(num) = ty else {
                        return Err(trap("a switch on no scalar"));
                    };
                    let v = self.scalar(base, value, *num)?.bits;
                    let arm = arms.iter().find(|a| a.0 == v).map(|a| a.1).or(*otherwise);
                    pc = arm.ok_or_else(|| trap("a switch with no arm"))? as usize;
                    continue;
                }
                Op::Call { target, args, .. } => return self.call(prog, base, target, args),
                Op::Return => {
                    let value = self.leave(prog)?;
                    return self.back(prog, value);
                }
                Op::Glue { place, drop } => {
                    let (at, _) = self.locate(base, place)?;
                    let size = place.ty.size();
                    if size > 0 {
                        self.mem.writes(at, size)?;
                    }
                    if size > 0 && self.mem.is_dead(at, size)? {
                        return Err(uninit("a drop of a value already moved or dropped"));
                    }
                    let mut args = vec![(1, Value::Scalar(at.into()))];
                    self.enter(prog, *drop, &mut args)?;
                    self.frames[top + 1].dropping = Some((at, size));
                    return Ok(());
                }
                Op::Live(l) => {
                    let l = *l as usize;
                    match code.locals[l].mem {
                        true => {
                            self.end_live(base + l, code.spans[pc]);
                            self.make_live(base + l, &code.locals[l])?;
                        }
                        false => self.cells[base + l].set = false,
                    }
                }
                Op::Dead(l) => {
                    let l = *l as usize;
                    match code.locals[l].mem {
                        true => self.end_live(base + l, code.spans[pc]),
                        false => self.cells[base + l].set = false,
                    }
                }
                Op::CheckBounds { index, of, len } => {
                    let num = Num::Int {
                        bits: self.p() as u8 * 8,
                        signed: true,
                    };
                    let i = arith::wide(self.scalar(base, index, *of)?.bits, *of);
                    let n = arith::wide(self.scalar(base, len, num)?.bits, num);
                    if !(0..n).contains(&i) {
                        let text = format!("index {i} is out of bounds for length {n}");
                        return Err(Stop::Panic(text));
                    }
                }
                Op::CheckTag {
                    place,
                    tag,
                    tags,
                    null,
                } => {
                    let got = self.tag(base, place, tags)?;
                    if got != *tag {
                        return Err(match null {
                            true => Stop::Panic("unexpected null".to_owned()),
                            false => trap("a value in another case than its type says"),
                        });
                    }
                }
                Op::CheckClass(c) => self.check_class(base, c)?,
                Op::Build {
                    dest,
                    tag,
                    parts,
                    repeat,
                } => self.build(base, dest, *tag, parts, *repeat)?,
                Op::StringForm { dest, src, parts } => {
                    self.string_form(base, dest, src, parts)?;
                }
                Op::Intrinsic { op, args, dest } => {
                    self.intrinsic(base, op, args, dest.as_ref())?;
                }
                Op::ArrayFill { .. } => self.array_fill(base, op)?,
                Op::Host { id, args, dest } => {
                    let mut values = Vec::with_capacity(args.len());
                    for (src, ty) in args {
                        let Ty::Scalar(num) = ty else {
                            return Err(trap("a host call with an aggregate"));
                        };
                        values.push(self.scalar(base, src, *num)?);
                    }
                    let out = self.host_call(id.index(), &values)?;
                    if let Some(dest) = dest {
                        self.put(base, dest, out)?;
                    }
                }
                Op::ShareField { place, at } => {
                    if self.mem.borrows.on {
                        let (field, _) = self.locate(base, place)?;
                        self.share(field.add(at.at), at.extent)?;
                    }
                }
                Op::Nop => {}
                Op::Trap(why) => return Err(trap(why)),
            }
            pc += 1;
        }
    }

    /// Makes the pointer stored in a `readonly &` field a shared borrow (D:132).
    fn share(&mut self, field: Ptr, extent: Extent) -> Run<()> {
        let w = self.p();
        let word = |mem: &Memory, p: Ptr| {
            let (i, at) = mem.check(p, w, 1, Access::Read).ok()?;
            mem.peek(i, at)
        };
        let Some(v) = word(&self.mem, field).filter(|v| v.prov != Prov::NONE) else {
            return Ok(());
        };
        let count = match extent {
            Extent::Each(_) | Extent::Text => word(&self.mem, field.add(w)).map_or(0, |v| v.bits),
            _ => 0,
        };
        let new = self.mem.borrow(v.ptr(), extent, count, Tag::Shared)?;
        Ok(self.mem.poke(field, new.into())?)
    }

    /// The caller takes a result and goes on after its call.
    fn back(&mut self, prog: &PreparedProgram, value: Value) -> Run<()> {
        let Some(&frame) = self.frames.last() else {
            let Value::Scalar(v) = value else {
                return Err(Stop::Exit(0));
            };
            return Err(Stop::Exit(v.bits as u32 as i32));
        };
        let code = &prog.codes[frame.inst.index()];
        let top = self.frames.len() - 1;
        match &code.ops[frame.pc as usize] {
            Op::Call { dest, next, .. } => {
                if let Some(dest) = dest {
                    self.put_value(frame.base as usize, dest, value)?;
                }
                self.frames[top].pc = match next {
                    Next::At(pc) => *pc,
                    Next::Follows => frame.pc + 1,
                    Next::Never => return Err(trap("a call that never returns did")),
                };
            }
            Op::Glue { .. } => self.frames[top].pc = frame.pc + 1,
            _ => return Err(trap("a return to no call")),
        }
        Ok(())
    }

    fn call(
        &mut self,
        prog: &PreparedProgram,
        base: usize,
        target: &Target,
        args: &[Arg],
    ) -> Run<()> {
        let bad = |what: &str| {
            let kind = FaultKind::BadFunctionPointer;
            Stop::Fault(Fault::new(kind, what.to_owned()))
        };
        let mut given = std::mem::take(&mut self.args);
        given.clear();
        let code = match target {
            Target::Direct(i) => *i,
            Target::Fn { value, hash } => {
                let at = self.scalar(base, value, prog.pointer())?;
                let i = self.function(at)?;
                if prog.codes[i.index()].sig_hash != *hash {
                    return Err(bad("a function of another type"));
                }
                i
            }
            Target::Closure(place) => {
                let w = self.p();
                let (at, _) = self.locate(base, place)?;
                let code = self.mem.load(at, w, w)?;
                let env = self.mem.load(at.add(w), w, w)?;
                given.push((1, Value::Scalar(env)));
                self.function(code)?
            }
            Target::Virtual { value, at, object } => {
                let w = self.p();
                let mut table = self.scalar(base, value, prog.pointer())?.ptr();
                if *object {
                    table = self.mem.load(table, w, w)?.ptr();
                }
                let slot = self.mem.load(table.add(*at), w, w)?;
                self.function(slot)?
            }
        };
        for arg in args {
            let value = self.value(base, &arg.src, arg.ty)?;
            given.push((arg.local, value));
        }
        let callee = &prog.codes[code.index()];
        // Defaulted parameters left out of a method's call: the number supplied is
        // the last argument (A:937).
        if let (Target::Virtual { .. }, Some(count)) = (target, given.last_mut())
            && args.len() < callee.args as usize
        {
            count.0 = callee.args;
        } else if !matches!(target, Target::Direct(_)) && given.len() as u32 != callee.args {
            return Err(bad("a function of another number of arguments"));
        }
        self.enter(prog, code, &mut given)?;
        self.args = given;
        Ok(())
    }

    /// The function an address is of.
    fn function(&self, v: Val) -> Run<InstanceId> {
        match self.mem.allocation(v.prov) {
            Some(a) if a.addr == v.bits => match a.kind {
                Kind::Fn(i) => return Ok(i),
                _ => {}
            },
            _ => {}
        }
        let text = format!("a call to {:#x}, where no function starts", v.bits);
        let kind = FaultKind::BadFunctionPointer;
        Err(Stop::Fault(Fault::new(kind, text)))
    }

    fn tag(&mut self, base: usize, place: &PlaceCode, tags: &Tags) -> Run<u64> {
        let (at, _) = self.locate(base, place)?;
        let Tags::Stored { width, cases } = tags else {
            let w = self.p();
            return Ok(u64::from(self.mem.load(at, w, w)?.bits != 0));
        };
        let width = u64::from(*width);
        let tag = self.mem.load(at, width, width)?.bits;
        match cases.binary_search(&tag) {
            Ok(_) => Ok(tag),
            Err(_) => Err(invalid(format!(
                "an enum with the tag {tag}, which no case has"
            ))),
        }
    }

    fn eval(&mut self, base: usize, dest: &PlaceCode, expr: &Expr) -> Run<()> {
        let panics = |r: Result<u64, String>| r.map_err(Stop::Panic);
        let bits = match expr {
            Expr::Binary {
                op,
                num,
                a,
                b,
                shift,
            } => {
                let x = self.scalar(base, a, *num)?.bits;
                let y = self.scalar(base, b, *shift)?.bits;
                let v = arith::binary(*op, *num, x, y, *shift);
                v.ok_or_else(|| trap("an operation its type does not have"))?
            }
            Expr::Checked {
                op,
                num,
                a,
                b,
                shift,
            } => {
                let x = self.scalar(base, a, *num)?.bits;
                let y = self.scalar(base, b, *shift)?.bits;
                panics(arith::checked(*op, *num, x, y, *shift))?
            }
            Expr::Unary { op, num, a } => {
                let x = self.scalar(base, a, *num)?.bits;
                match (op, num) {
                    (UnOp::Not, Num::Int { .. }) => return Err(trap("`!` on an integer")),
                    _ => arith::unary(*op, *num, x)
                        .ok_or_else(|| trap("an operation its type does not have"))?,
                }
            }
            Expr::CheckedNeg { num, a } => {
                let x = self.scalar(base, a, *num)?.bits;
                panics(arith::checked_neg(*num, x))?
            }
            Expr::Cast {
                cast,
                src,
                ty,
                name,
            } => {
                let Ty::Scalar(num) = ty else {
                    return Err(trap("a cast of no scalar"));
                };
                let v = self.scalar(base, src, *num)?;
                match cast {
                    // A raw pointer is under no borrow.
                    Cast::Bits => return self.put(base, dest, v.ptr().untagged().into()),
                    Cast::RawToUsize => self.mem.expose(v.prov.alloc),
                    Cast::UsizeToRaw => {
                        let p = self.mem.from_exposed(v.bits);
                        return self.put(base, dest, p.into());
                    }
                    _ => {}
                }
                panics(arith::cast(cast, v.bits, name))?
            }
            Expr::Ref {
                place,
                wide,
                tag,
                extent,
            } => {
                let (mut at, second) = self.locate(base, place)?;
                if self.mem.borrows.on {
                    at = self.mem.borrow(at, *extent, second.bits, *tag)?;
                }
                return match wide {
                    true => self.put_pair(base, dest, at.into(), second),
                    false => self.put(base, dest, at.into()),
                };
            }
            Expr::Discriminant { place, tags } => self.tag(base, place, tags)?,
            Expr::Closure { code, env } => {
                let (env, _) = self.locate(base, env)?;
                return self.put_pair(base, dest, *code, env.into());
            }
            Expr::Pair { src, second } => {
                let first = self.scalar(base, src, self.prog.pointer())?;
                return self.put_pair(base, dest, first, *second);
            }
            Expr::ArrayView { src, elem } => {
                let w = self.p();
                let at = self.scalar(base, src, self.prog.pointer())?.ptr();
                let mut data = self.mem.load(at, w, w)?;
                let len = self.mem.load(at.add(w), w, w)?;
                if self.mem.borrows.on
                    && let Some(kind) = at.borrow_kind()
                {
                    // The borrow of the array is one of its elements too.
                    let extent = Extent::Each(*elem);
                    data = (self.mem.borrow(data.ptr(), extent, len.bits, kind)?).into();
                }
                return self.put_pair(base, dest, data, len);
            }
            Expr::Iface { src, table } => {
                let object = self.scalar(base, src, self.prog.pointer())?;
                let table = match *table {
                    TableSrc::Fixed(t) => t,
                    TableSrc::Object(at) => {
                        let w = self.p();
                        let own = self.mem.load(object.ptr(), w, w)?.ptr();
                        self.mem.load(own.add(at), w, w)?
                    }
                };
                return self.put_pair(base, dest, object, table);
            }
        };
        self.put(base, dest, Val::int(bits))
    }

    fn check_class(&mut self, base: usize, c: &ClassCheck) -> Run<()> {
        let w = self.p();
        let (at, _) = self.locate(base, &c.place)?;
        let table = self.mem.load(at, w, w)?.ptr();
        if table.addr == c.table.bits {
            return Ok(());
        }
        let name = table.add(u64::from(enrang_mono::table::NAME) * w);
        let name = self.mem.load(name, w, w)?.ptr();
        let text = self.mem.load(name, w, w)?.ptr();
        let len = self.mem.load(name.add(w), w, w)?.bits;
        let held = String::from_utf8_lossy(&self.mem.bytes(text, len)?).into_owned();
        let holder = match c.through_box {
            true => "box holds",
            false => "reference points at",
        };
        Err(Stop::Panic(format!(
            "{} expected {} `{}`, but the {holder} {} `{held}`",
            c.op,
            article(&c.class),
            c.class,
            article(&held),
        )))
    }

    fn build(
        &mut self,
        base: usize,
        dest: &PlaceCode,
        tag: Option<(u8, u64)>,
        parts: &[Part],
        repeat: u64,
    ) -> Run<()> {
        let mut out = self.mem.blob(dest.ty.size());
        if let Some((width, tag)) = tag {
            self.mem.put(&mut out, 0, u64::from(width), Val::int(tag));
        }
        for part in parts {
            let size = part.ty.size();
            let value = self.value(base, &part.src, part.ty)?;
            for i in 0..repeat {
                let at = part.at + i * size;
                match &value {
                    Value::Scalar(v) => self.mem.put(&mut out, at, size, *v),
                    Value::Blob(b) => self.mem.paste(&mut out, at, b),
                    Value::Unit => {}
                }
            }
            if let Value::Blob(b) = value {
                self.mem.recycle(b);
            }
        }
        self.put_blob(base, dest, out)
    }

    /// The pointer and length at `at` of `blob`, when it has them.
    fn words(&self, blob: &Blob, at: u64) -> Option<(Val, Val)> {
        let w = self.p();
        let ptr = self.mem.pick(blob, at, w);
        ptr.zip(self.mem.pick(blob, at + w, w))
    }

    /// The pointer and length of the whole string at `whole`, into `to` of `out`.
    fn narrow(&mut self, out: &mut Blob, to: u64, whole: Val) -> Run<()> {
        let w = self.p();
        let ptr = self.mem.load(whole.ptr(), w, w)?;
        let len = self.mem.load(whole.ptr().add(w), w, w)?;
        self.mem.put(out, to, w, ptr);
        self.mem.put(out, to + w, w, len);
        Ok(())
    }

    /// A value with each `&string` in its other form; an unset part, as `null`'s
    /// payload is, stays so.
    fn string_form(
        &mut self,
        base: usize,
        dest: &PlaceCode,
        src: &Src,
        parts: &[FormPart],
    ) -> Run<()> {
        let w = self.p();
        let size = match src {
            Src::Place { place, .. } => place.ty.size(),
            Src::Words(words) => words.len() as u64 * w,
            Src::Scalar(_) | Src::Unit => return Err(trap("a `&string` that is a constant")),
        };
        let from = match (src, size == w) {
            // One word: a whole `&string`, in a slot or not.
            (Src::Place { .. }, true) => {
                let v = self.scalar(base, src, self.prog.pointer())?;
                let mut blob = self.mem.blob(w);
                self.mem.put(&mut blob, 0, w, v);
                blob
            }
            _ => self.blob(base, src, size)?,
        };
        let mut out = self.mem.blob(dest.ty.size());
        // The length of what is whole, in a `&string` that may be a part.
        let whole = Val::int(u64::MAX >> (64 - 8 * w));
        for part in parts {
            match *part {
                FormPart::Copy { from: a, to, size } => {
                    self.mem.copy_part(&mut out, to, &from, a, size);
                }
                FormPart::Narrow { from: a, to } => {
                    if let Some(ptr) = self.mem.pick(&from, a, w) {
                        self.narrow(&mut out, to, ptr)?;
                    }
                }
                FormPart::Read { from: a, to } => match self.words(&from, a) {
                    Some((ptr, len)) if len.bits == whole.bits => self.narrow(&mut out, to, ptr)?,
                    Some(_) => self.mem.copy_part(&mut out, to, &from, a, 2 * w),
                    None => {}
                },
                FormPart::Mark { from: a, to } => {
                    if let Some(ptr) = self.mem.pick(&from, a, w) {
                        self.mem.put(&mut out, to, w, ptr);
                        self.mem.put(&mut out, to + w, w, whole);
                    }
                }
                FormPart::Unmark { from: a, to } => {
                    if let Some((ptr, len)) = self.words(&from, a) {
                        if len.bits != whole.bits {
                            return Err(trap("a part of a string where a whole one goes"));
                        }
                        self.mem.put(&mut out, to, w, ptr);
                    }
                }
            }
        }
        self.mem.recycle(from);
        match dest.ty {
            Ty::Scalar(num) => {
                let v = self.mem.pick(&out, 0, num.size());
                let v = v.ok_or_else(|| uninit("a `&string` that was never set"))?;
                self.mem.recycle(out);
                self.put(base, dest, v)
            }
            Ty::Bytes { .. } => self.put_blob(base, dest, out),
        }
    }

    fn array_fill(&mut self, base: usize, op: &Op) -> Run<()> {
        let Op::ArrayFill {
            dest,
            block,
            elems,
            elem,
            dangling,
        } = op
        else {
            return Err(trap("no array to fill"));
        };
        let w = self.p();
        let (size, n) = (elem.size(), elems.len() as u64);
        let max = arith::low(-1, self.prog.pointer());
        let data = match block {
            Some(slot) => self.cells[base + *slot as usize].val.ptr(),
            // Nothing is allocated for no element, nor for one with no size, whose
            // buffer is any place that is not null.
            None if size != 0 => Ptr::default(),
            None => Ptr {
                addr: *dangling,
                prov: Prov::NONE,
            },
        };
        for (i, src) in elems.iter().enumerate() {
            let at = data.add(i as u64 * size);
            match self.value(base, src, *elem)? {
                Value::Scalar(v) => self.mem.store(at, size, 1, v)?,
                Value::Blob(b) => {
                    self.mem.write_blob(at, &b, 1)?;
                    self.mem.recycle(b);
                }
                Value::Unit => {}
            }
        }
        let cap = if size == 0 { max } else { n };
        let mut out = self.mem.blob(3 * w);
        self.mem.put(&mut out, 0, w, data.into());
        self.mem.put(&mut out, w, w, Val::int(n));
        self.mem.put(&mut out, 2 * w, w, Val::int(cap));
        self.put_blob(base, dest, out)
    }

    fn intrinsic(
        &mut self,
        base: usize,
        op: &Intr,
        args: &[(Src, Ty)],
        dest: Option<&PlaceCode>,
    ) -> Run<()> {
        let mut values = Vec::with_capacity(args.len());
        for (src, ty) in args {
            values.push(self.value(base, src, *ty)?);
        }
        let out = self.run_intrinsic(op, values)?;
        match dest {
            Some(dest) => self.put_value(base, dest, out),
            None => Ok(()),
        }
    }

    pub(crate) fn check_range(&self, p: Ptr, n: u64, align: u64, how: Access) -> Run<()> {
        if n > 0 {
            self.mem.check(p, n, align, how)?;
        }
        Ok(())
    }
}

/// `an` before a vowel, as SPEC's texts write class names.
fn article(name: &str) -> &'static str {
    match name.starts_with(['A', 'E', 'I', 'O', 'U', 'a', 'e', 'i', 'o', 'u']) {
        true => "an",
        false => "a",
    }
}
