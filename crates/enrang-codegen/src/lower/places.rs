//! Places: from a local through its projections to a register or an address.

use enrang_base::Idx;
use enrang_hir::FieldIdx;
use enrang_lir::{AluOp, Base, Inst, Mem, VReg, Val};
use enrang_mir::{Local, Operand, Place, Proj};
use enrang_mono::{ShapeId, ShapeKind};
use enrang_target::Width;

use super::{Cx, Home, Num, PTR, Res};

#[derive(Copy, Clone, Debug)]
pub(super) enum At {
    Reg(VReg, Num),
    Mem(Mem),
    Nowhere,
}

/// Where a place is.
#[derive(Copy, Clone, Debug)]
pub(super) struct Spot {
    pub at: At,
    pub shape: ShapeId,
    /// The second word of the two-word pointer it is right behind.
    pub second: Option<Mem>,
}

impl Spot {
    pub fn mem(&self) -> Res<Mem> {
        match self.at {
            At::Mem(m) => Ok(m),
            At::Reg(..) | At::Nowhere => Err("the address of a value in a register".to_owned()),
        }
    }
}

/// What a projection does to an address.
#[derive(Copy, Clone, Debug)]
enum Step {
    Offset(u64),
    /// Goes where the pointer here points; one of two words has another after it.
    Load {
        wide: bool,
    },
    /// Goes on by a local's number of these bytes.
    Index(Local, u64),
}

/// A place while its projections are read: the case a `Variant` chose, and a
/// two-word pointer not yet followed, since a field of its pointee is a word of the
/// pointer itself.
struct Path {
    steps: Vec<Step>,
    shape: ShapeId,
    variant: Option<usize>,
    wide: bool,
}

impl Path {
    /// Follows a pending two-word pointer.
    fn follow(&mut self) {
        if std::mem::take(&mut self.wide) {
            self.steps.push(Step::Load { wide: true });
        }
    }
}

impl Cx<'_, '_> {
    fn path(&self, p: Place) -> Res<Path> {
        let mut path = Path {
            steps: Vec::new(),
            shape: self.b.locals[p.local],
            variant: None,
            wide: false,
        };
        for &proj in self.b.body.projs(p) {
            self.project(&mut path, proj)?;
        }
        Ok(path)
    }

    fn project(&self, p: &mut Path, proj: Proj) -> Res<()> {
        let s = self.shape(p.shape);
        let no = || Err(format!("`{}` has no {proj:?}", s.name));
        if let Proj::Variant(v) = proj {
            p.variant = Some(v.index());
            return Ok(());
        }
        if let (Proj::Field(f), true) = (proj, p.wide) {
            let Some(field) = s.fields.get(f.index()).filter(|_| f.index() < 2) else {
                return no();
            };
            p.wide = false;
            p.steps.push(Step::Offset(f.index() as u64 * 8));
            p.shape = field.shape;
            return Ok(());
        }
        p.follow();
        match proj {
            Proj::Deref => match s.kind {
                ShapeKind::Ptr { to, words, .. } => {
                    match words {
                        2 => p.wide = true,
                        _ => p.steps.push(Step::Load { wide: false }),
                    }
                    p.shape = to;
                }
                ShapeKind::StrPart { string } => {
                    p.wide = true;
                    p.shape = string;
                }
                _ => return no(),
            },
            Proj::Field(f) => {
                let field = match (&s.kind, p.variant.take()) {
                    (ShapeKind::Sum { cases, .. }, Some(v)) => {
                        cases.get(v).and_then(|c| c.fields.get(f.index()))
                    }
                    (_, None) => s.fields.get(f.index()),
                    _ => None,
                };
                let Some(field) = field else { return no() };
                p.steps.push(Step::Offset(field.offset));
                p.shape = field.shape;
            }
            Proj::Index(l) => {
                let elem = self.elements(p)?;
                p.steps.push(Step::Index(l, self.shape(elem).size));
                p.shape = elem;
            }
            Proj::ConstIndex(i) => {
                if let ShapeKind::Record { .. } = s.kind {
                    return self.project(p, Proj::Field(FieldIdx::new(i as usize)));
                }
                let elem = self.elements(p)?;
                p.steps.push(Step::Offset(i * self.shape(elem).size));
                p.shape = elem;
            }
            Proj::Variant(_) => unreachable!("handled above"),
        }
        Ok(())
    }

    /// Goes to the first element of the array or view here; its element's shape.
    fn elements(&self, p: &mut Path) -> Res<ShapeId> {
        match self.shape(p.shape).kind {
            ShapeKind::Array { elem } => {
                p.steps.push(Step::Load { wide: false });
                Ok(elem)
            }
            ShapeKind::Fixed { elem, .. } | ShapeKind::Slice { elem } => Ok(elem),
            _ => Err(format!("`{}` has no elements", self.shape(p.shape).name)),
        }
    }

    pub(super) fn shape_at(&self, p: Place) -> Res<ShapeId> {
        Ok(self.path(p)?.shape)
    }

    /// Whether a place lies in its own local, with no pointer on the way.
    pub(super) fn in_local(&self, p: Place) -> Res<bool> {
        let mut path = self.path(p)?;
        path.follow();
        Ok(!path.steps.iter().any(|s| matches!(s, Step::Load { .. })))
    }

    /// Whether nothing that is read while `dest` is written can lie in it: it is in a
    /// local that nothing points into and that no operand is of.
    pub(super) fn is_apart(&self, dest: Place, ops: &[Operand]) -> Res<bool> {
        let names = |op: &Operand| op.place().is_some_and(|p| p.local == dest.local);
        let alone = !self.borrowed.contains(dest.local) && !ops.iter().any(names);
        Ok(alone && self.in_local(dest)?)
    }

    /// Reads the pointers and indices on the way to a place.
    fn locate(&mut self, l: Local, path: &Path) -> Res<Spot> {
        let mut spot = Spot {
            at: match self.homes[l.index()] {
                Home::Reg(v, num) => At::Reg(v, num),
                Home::Mem(base) => At::Mem(Mem::at(base, 0)),
                Home::Nowhere => At::Nowhere,
            },
            shape: path.shape,
            second: None,
        };
        for &step in &path.steps {
            spot.second = None;
            match step {
                Step::Offset(0) | Step::Index(_, 0) => {}
                Step::Offset(n) => spot.at = At::Mem(self.further(spot.mem()?, n)),
                Step::Index(l, size) => {
                    spot.at = At::Mem(self.element(spot.mem()?, l, size)?);
                }
                Step::Load { wide } => {
                    if wide {
                        spot.second = Some(spot.mem()?.plus(8));
                    }
                    let pointer = match spot.at {
                        At::Reg(v, _) => v,
                        _ => self.load(spot.mem()?, PTR),
                    };
                    spot.at = At::Mem(Mem::at(Base::V(pointer), 0));
                }
            }
        }
        Ok(spot)
    }

    fn further(&mut self, mem: Mem, bytes: u64) -> Mem {
        let sum = i64::from(mem.disp).checked_add_unsigned(bytes);
        if let Some(Ok(disp)) = sum.map(i32::try_from) {
            return Mem { disp, ..mem };
        }
        let (base, far) = (self.address(mem), self.g());
        self.emit(Inst::MovImm64 {
            dst: far,
            imm: bytes,
        });
        Mem {
            index: Some((far, 1)),
            ..Mem::at(Base::V(base), 0)
        }
    }

    /// The value of an index, at 64 bits.
    fn index(&mut self, l: Local) -> Res<VReg> {
        if let Some(&(_, v)) = self.checked.iter().find(|(of, _)| *of == l) {
            return Ok(v);
        }
        let (v, num) = match self.homes[l.index()] {
            Home::Reg(v, num) => (v, num),
            Home::Mem(base) => {
                let num = self.num(self.b.locals[l]).ok_or("an index of no integer")?;
                (self.load(Mem::at(base, 0), num), num)
            }
            Home::Nowhere => return Err("an index with no bytes".to_owned()),
        };
        Ok(self.widen(v, num))
    }

    fn element(&mut self, mut mem: Mem, l: Local, size: u64) -> Res<Mem> {
        let index = self.index(l)?;
        if mem.index.is_some() {
            mem = Mem::at(Base::V(self.address(mem)), 0);
        }
        mem.index = Some(match size {
            1 | 2 | 4 | 8 => (index, size as u8),
            _ => (self.times(index, size), 1),
        });
        Ok(mem)
    }

    /// `n * size`, wrapping.
    pub(super) fn times(&mut self, n: VReg, size: u64) -> VReg {
        if size == 1 {
            return n;
        }
        let b = self.imm(size, Width::Q);
        let dst = self.g();
        self.emit(Inst::Alu {
            op: AluOp::Mul,
            dst,
            a: n.into(),
            b,
            w: Width::Q,
        });
        dst
    }

    pub(super) fn place(&mut self, p: Place) -> Res<Spot> {
        let mut path = self.path(p)?;
        path.follow();
        self.locate(p.local, &path)
    }

    /// Word `n` of the two or three words at `p`, or of the two-word pointer that
    /// `p` is behind.
    pub(super) fn word_of(&mut self, p: Place, n: u64) -> Res<VReg> {
        let path = self.path(p)?;
        let spot = self.locate(p.local, &path)?;
        Ok(match spot.at {
            At::Reg(v, _) if n == 0 => v,
            _ => {
                let mem = self.further(spot.mem()?, n * 8);
                self.load(mem, PTR)
            }
        })
    }

    pub(super) fn address(&mut self, mem: Mem) -> VReg {
        if let Mem {
            base: Base::V(v),
            index: None,
            disp: 0,
        } = mem
        {
            return v;
        }
        let dst = self.g();
        self.emit(Inst::Lea { dst, mem });
        dst
    }

    pub(super) fn load(&mut self, mem: Mem, num: Num) -> VReg {
        let dst = self.f.vreg(num.class());
        let w = num.width();
        self.emit(Inst::Load { dst, mem, w });
        dst
    }

    pub(super) fn store(&mut self, mem: Mem, src: Val, num: Num) {
        let w = num.width();
        self.emit(Inst::Store { mem, src, w });
    }

    /// Copies a value of any size.
    pub(super) fn copy(&mut self, dst: Mem, src: Mem, size: u64) {
        if size == 0 || dst == src {
            return;
        }
        if let Ok(bytes) = i32::try_from(size) {
            let bytes = bytes as u32;
            return self.emit(Inst::Copy { dst, src, bytes });
        }
        let (dst, src, bytes) = (self.address(dst), self.address(src), self.g());
        self.emit(Inst::MovImm64 {
            dst: bytes,
            imm: size,
        });
        self.emit(Inst::CopyDyn {
            dst,
            src,
            bytes,
            overlap: false,
        });
    }
}
