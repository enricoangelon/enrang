//! Statics and constants (M4 plan b.8): each top-level `const` read by address,
//! each text and each literal view one read-only static, each `unsafe let` a
//! writable one, encoded from its value at the shapes' offsets.

use std::collections::BTreeMap;

use enrang_base::Idx;
use enrang_hir::{
    ConstTree, ConstValue, ConvKind, DefId, DefKind, Entry, FieldIdx, StringId, Ty, TyKind,
};
use enrang_mir::{ConstKind, Constant, Operand, Rvalue, StaticId};

use crate::emit::Emit;
use crate::program::{Reloc, ShapeKind, StaticDef, TagRepr};
use crate::worklist::{Mono, Res, internal};

#[derive(Default)]
pub struct Statics {
    /// What the `Start` shim runs.
    pub entry: Entry,
    by_def: BTreeMap<DefId, StaticId>,
}

impl Mono<'_> {
    /// `ops` with each constant that names a definition or a literal view given
    /// its address, a view through a conversion of its own.
    pub fn constants(&mut self, e: &mut Emit, ops: Vec<Operand>) -> Res<Vec<Operand>> {
        let mut out = Vec::new();
        for op in ops {
            out.push(match op {
                Operand::Const(c) => self.constant(e, *c)?,
                op => op,
            });
        }
        Ok(out)
    }

    fn constant(&mut self, e: &mut Emit, mut c: Constant) -> Res<Operand> {
        c.kind = match c.kind {
            ConstKind::Value(ConstValue::FnAddr(f)) => ConstKind::Inst(self.fn_value(f, c.ty)?),
            ConstKind::Value(ConstValue::StaticAddr(def)) => {
                let own = self.tcx.item_ty(def) == Some(c.ty);
                match self.tcx.const_value(def) {
                    // The constant's own value, a reference.
                    Some(tree) if own => return self.value(e, tree.clone(), c.ty),
                    _ => ConstKind::Static(self.static_of(def)?),
                }
            }
            ConstKind::LiteralAddr(k) => {
                let lit = e.body.literals[k as usize].clone();
                return self.address_of(e, lit.value, lit.ty, c.ty);
            }
            kind => kind,
        };
        Ok(Operand::Const(Box::new(c)))
    }

    /// The value of a constant of the reference type `ty`: a text, or a view.
    fn value(&mut self, e: &mut Emit, tree: ConstTree, ty: Ty) -> Res<Operand> {
        match tree {
            ConstTree::Scalar(ConstValue::StaticAddr(d)) if self.tcx.item_ty(d) == Some(ty) => {
                match self.tcx.const_value(d) {
                    Some(tree) => self.value(e, tree.clone(), ty),
                    None => internal("a constant with no value"),
                }
            }
            ConstTree::Scalar(ConstValue::StaticAddr(d)) => {
                let kind = ConstKind::Static(self.static_of(d)?);
                Ok(Operand::Const(Box::new(Constant { kind, ty })))
            }
            ConstTree::Scalar(v) => Ok(Operand::constant(v, ty)),
            ConstTree::View { elem, items } => {
                let of = self.tcx.mk_fixed(elem, items.len() as u64);
                self.address_of(e, ConstTree::Array(items), of, ty)
            }
            _ => internal(format!("a constant `{}`", self.tcx.ty_string(ty))),
        }
    }

    /// The address of a static of `value`, as the reference `want`.
    fn address_of(&mut self, e: &mut Emit, value: ConstTree, of: Ty, want: Ty) -> Res<Operand> {
        let id = self.new_static("literal", of, Some(&value))?;
        let ty = self.tcx.mk_ref(of);
        let at = Operand::Const(Box::new(Constant {
            kind: ConstKind::Static(id),
            ty,
        }));
        if ty == want {
            return Ok(at);
        }
        let t = e.hold(want, Rvalue::Convert(ConvKind::FixedToSlice, at));
        Ok(Operand::Move(t.into()))
    }

    /// A static of `value`, or of zeros.
    pub fn new_static(&mut self, name: &str, ty: Ty, value: Option<&ConstTree>) -> Res<StaticId> {
        let shape = self.plain_shape(ty)?;
        let (size, align) = {
            let s = &self.shapes.shapes[shape];
            (s.size, s.align)
        };
        let mut def = StaticDef {
            name: name.to_owned(),
            bytes: vec![0; size as usize],
            relocs: Vec::new(),
            rodata: true,
            align,
            fixed: None,
        };
        if let Some(value) = value {
            self.encode(&mut def, 0, ty, value)?;
        }
        def.relocs.sort_by_key(|r| r.0);
        Ok(self.out.statics.push(def))
    }

    /// The static of a top-level `const` or `unsafe let`.
    pub fn static_of(&mut self, def: DefId) -> Res<StaticId> {
        if let Some(&id) = self.statics.by_def.get(&def) {
            return Ok(id);
        }
        let name = self.def_name(def);
        let constant = self.tcx.def(def).kind == DefKind::Const;
        let value = self.tcx.const_value(def).cloned();
        let Some(ty) = self
            .tcx
            .item_ty(def)
            .filter(|_| value.is_some() || !constant)
        else {
            return internal(format!("`{name}` has no value"));
        };
        let id = self.new_static(&name, ty, value.as_ref())?;
        let fixed = self.tcx.def(def).attrs.at;
        let made = &mut self.out.statics[id];
        made.rodata = constant;
        made.fixed = fixed;
        self.statics.by_def.insert(def, id);
        Ok(id)
    }

    /// The bytes of a text.
    pub fn text(&mut self, id: StringId) -> StaticId {
        if let Some(&s) = self.out.strings.get(&id) {
            return s;
        }
        let s = self.out.statics.push(StaticDef {
            name: "text".to_owned(),
            bytes: self.tcx.str(id).as_bytes().to_vec(),
            relocs: Vec::new(),
            rodata: true,
            align: 1,
            fixed: None,
        });
        self.out.strings.insert(id, s);
        s
    }

    fn word(&self, def: &mut StaticDef, at: usize, n: u64) {
        let p = self.out.ptr() as usize;
        def.bytes[at..at + p].copy_from_slice(&n.to_le_bytes()[..p]);
    }

    fn encode(&mut self, def: &mut StaticDef, at: usize, ty: Ty, tree: &ConstTree) -> Res<()> {
        let tcx = self.tcx;
        let p = self.out.ptr() as usize;
        let shape = self.plain_shape(ty)?;
        let (size, kind) = {
            let s = &self.shapes.shapes[shape];
            (s.size as usize, s.kind.clone())
        };
        let offsets = |fields: &[crate::Field]| -> Vec<usize> {
            fields.iter().map(|f| at + f.offset as usize).collect()
        };
        match tree {
            ConstTree::Scalar(v) => match *v {
                ConstValue::Int(bits, _) => {
                    def.bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
                }
                ConstValue::Float(bits, _) => {
                    def.bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
                }
                ConstValue::Bool(b) => def.bytes[at] = u8::from(b),
                ConstValue::Void => {}
                ConstValue::Str(id) => {
                    let text = self.text(id);
                    def.relocs.push((at as u32, Reloc::Static(text)));
                    self.word(def, at + p, self.tcx.str(id).len() as u64);
                }
                // An array of functions behind a reference, as in `&[twice, thrice]`.
                ConstValue::FnAddr(f) => {
                    let inst = self.fn_value(f, ty)?;
                    def.relocs.push((at as u32, Reloc::Inst(inst)));
                }
                ConstValue::StaticAddr(d) => match tcx.const_value(d) {
                    Some(tree) if tcx.item_ty(d) == Some(ty) => {
                        return self.encode(def, at, ty, &tree.clone());
                    }
                    _ => {
                        let id = self.static_of(d)?;
                        def.relocs.push((at as u32, Reloc::Static(id)));
                    }
                },
                ConstValue::Overridden(_) => return internal("an override in a constant"),
            },
            ConstTree::View { elem, items } => {
                let of = tcx.mk_fixed(*elem, items.len() as u64);
                let id = self.new_static("literal", of, Some(&ConstTree::Array(items.clone())))?;
                def.relocs.push((at as u32, Reloc::Static(id)));
                self.word(def, at + p, items.len() as u64);
            }
            ConstTree::Array(items) => {
                let (TyKind::Fixed(elem, _), ShapeKind::Fixed { elem: shape, .. }) =
                    (tcx.kind(ty), kind)
                else {
                    return internal("an array constant of no array type");
                };
                let step = self.shapes.shapes[shape].size as usize;
                for (i, item) in items.iter().enumerate() {
                    self.encode(def, at + i * step, elem, item)?;
                }
            }
            ConstTree::Tuple(parts) | ConstTree::Object(parts) => {
                let tys: Vec<Ty> = match tcx.kind(ty) {
                    TyKind::Tuple(l) => tcx.list(l).to_vec(),
                    TyKind::Object(s) => tcx.shape(s).fields.iter().map(|f| f.1).collect(),
                    _ => return internal("a constant of no tuple or object type"),
                };
                let to = offsets(&self.shapes.shapes[shape].fields);
                for ((part, t), at) in parts.iter().zip(tys).zip(to) {
                    self.encode(def, at, t, part)?;
                }
            }
            ConstTree::Adt {
                adt,
                variant,
                fields,
            } => {
                let TyKind::Adt(_, args) = tcx.kind(ty) else {
                    return internal("a class constant of no class type");
                };
                let to = match (variant, &kind) {
                    (Some(v), ShapeKind::Sum { tag, cases }) => {
                        let case = &cases[v.index()];
                        if let TagRepr::Direct { width } = tag {
                            let n = usize::from(*width);
                            def.bytes[at..at + n].copy_from_slice(&case.tag.to_le_bytes()[..n]);
                        }
                        offsets(&case.fields)
                    }
                    _ => {
                        if tcx.adt(*adt).as_class().is_some_and(|c| c.hidden_table) {
                            let table = self.made(ty)?;
                            def.relocs.push((at as u32, Reloc::Static(table)));
                        }
                        offsets(&self.shapes.shapes[shape].fields)
                    }
                };
                for (i, (field, at)) in fields.iter().zip(to).enumerate() {
                    let t = tcx.field_ty(*adt, *variant, FieldIdx::new(i), args);
                    self.encode(def, at, t, field)?;
                }
            }
            ConstTree::Null | ConstTree::Present(_) => {
                let ShapeKind::Sum { tag, cases } = &kind else {
                    return internal("a nullable constant of no nullable type");
                };
                let (case, payload) = match tree {
                    ConstTree::Present(t) => (&cases[1], Some(t)),
                    _ => (&cases[0], None),
                };
                if let TagRepr::Direct { width } = tag {
                    let n = usize::from(*width);
                    def.bytes[at..at + n].copy_from_slice(&case.tag.to_le_bytes()[..n]);
                }
                if let (Some(t), TyKind::Nullable(inner)) = (payload, tcx.kind(ty)) {
                    self.encode(def, at + case.fields[0].offset as usize, inner, t)?;
                }
            }
        }
        Ok(())
    }
}
