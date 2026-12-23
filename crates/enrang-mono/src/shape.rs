//! The shape table (D39; M4 plan b.1): one [`Shape`] per concrete type and form,
//! its sizes and offsets from `enrang-layout`, so a layout fact has one source.
//!
//! A shape's id is reserved before its parts are built, so a class that holds a
//! `Box` of itself ends.

use std::collections::BTreeMap;

use enrang_base::{IdVec, Idx};
use enrang_hir::{AdtId, AdtKind, FieldIdx, FloatTy, FnPtrSig, Mark, Tcx, Ty, TyKind, VariantIdx};
use enrang_layout::{
    Layout, LayoutError, StrForm, TagLayout, field_form, layout_of_with, str_forms, str_slots,
};

use crate::program::{Case, Field, Forms, Shape, ShapeId, ShapeKind, SigForms, TagRepr};

#[derive(Default)]
pub struct ShapeTable {
    ids: BTreeMap<(Ty, Forms), ShapeId>,
    pub shapes: IdVec<ShapeId, Shape>,
    /// What each shape is of, in `shapes` order.
    pub of: IdVec<ShapeId, (Ty, Forms)>,
}

/// The forms an `fn` or closure value of `sig` is called with, from its marks
/// alone, as the row phase 3 checks its callers against is (N10): a `let`
/// parameter's reference is whole, and a result a part where it is `readonly` or may be
/// a part of a string given.
pub fn row_forms(tcx: &Tcx, sig: &FnPtrSig) -> SigForms {
    let slots = |t: Ty| str_slots(tcx, t);
    let from_part = sig
        .params
        .iter()
        .any(|&(t, m)| slots(t) > 0 && m != Mark::Let);
    let form = |whole: bool| match whole {
        true => StrForm::Whole,
        false => StrForm::Part,
    };
    // Only a reference itself is marked, not the parts of a tuple.
    let marked = |t: Ty, m: Mark| m == Mark::Let && !holds_tuple(tcx, t);
    SigForms {
        params: (sig.params.iter())
            .map(|&(t, m)| str_forms(tcx, t, form(marked(t, m))))
            .collect(),
        ret: str_forms(
            tcx,
            sig.ret,
            match sig.ret_readonly || from_part {
                true => StrForm::Part,
                false => StrForm::Either,
            },
        ),
    }
}

pub fn holds_tuple(tcx: &Tcx, ty: Ty) -> bool {
    match tcx.kind(ty) {
        TyKind::Nullable(t) => holds_tuple(tcx, t),
        k => matches!(k, TyKind::Tuple(_)),
    }
}

/// The pointer hash of a signature (D:96): FNV-1a 64 of its parameter and result
/// types with their forms, so two agree exactly when their shapes do.
pub fn sig_hash(tcx: &Tcx, params: &[Ty], ret: Ty, forms: &SigForms) -> u64 {
    let part = |t: Ty, forms: &Forms| {
        let form = |f: &StrForm| match f {
            StrForm::Whole => '!',
            StrForm::Part => '.',
            StrForm::Either => '?',
        };
        let forms: String = forms.iter().map(form).collect();
        format!("{}{forms},", tcx.ty_path_string(t))
    };
    let mut text = String::new();
    for (&t, f) in params.iter().zip(&forms.params) {
        text += &part(t, f);
    }
    text += "=>";
    text += &part(ret, &forms.ret);
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

impl ShapeTable {
    /// The shape of `ty` with every `&string` a part.
    pub fn plain(&mut self, tcx: &Tcx, ty: Ty) -> Result<ShapeId, LayoutError> {
        self.shape(tcx, ty, &str_forms(tcx, ty, StrForm::Part))
    }

    /// The shape of `ty` with its `&string`s in `forms`.
    pub fn shape(&mut self, tcx: &Tcx, ty: Ty, forms: &Forms) -> Result<ShapeId, LayoutError> {
        let key = (ty, forms.clone());
        if let Some(&id) = self.ids.get(&key) {
            return Ok(id);
        }
        let layout = match tcx.kind(ty) {
            // Only ever pointees, so they have no layout of their own.
            TyKind::Slice(_) => Layout::scalar(0, 1),
            TyKind::Adt(adt, _) if tcx.adt(adt).is_interface() => Layout::scalar(0, 1),
            _ => (*layout_of_with(tcx, ty, forms)?).clone(),
        };
        let id = self.shapes.push(Shape {
            name: tcx.ty_string(ty),
            size: layout.size,
            align: u64::from(layout.align),
            kind: ShapeKind::Unit,
            fields: Vec::new(),
            drop: None,
            ifaces: BTreeMap::new(),
        });
        self.of.push(key.clone());
        self.ids.insert(key, id);
        let (kind, fields) = self.parts(tcx, ty, forms, &layout)?;
        self.shapes[id].kind = kind;
        self.shapes[id].fields = fields;
        Ok(id)
    }

    fn parts(
        &mut self,
        tcx: &Tcx,
        ty: Ty,
        forms: &Forms,
        layout: &Layout,
    ) -> Result<(ShapeKind, Vec<Field>), LayoutError> {
        let p = u64::from(tcx.target().layout.ptr_bytes);
        let plain = |kind| Ok((kind, Vec::new()));
        match tcx.kind(ty) {
            TyKind::Bool => plain(ShapeKind::Bool),
            TyKind::Int(int) => plain(ShapeKind::Int {
                bits: int.bits(p as u32 * 8) as u8,
                signed: int.is_signed(),
            }),
            TyKind::Float(f) => plain(ShapeKind::Float {
                bits: if f == FloatTy::F32 { 32 } else { 64 },
            }),
            TyKind::Void | TyKind::Never => plain(ShapeKind::Unit),
            TyKind::Closure(_) => plain(ShapeKind::Closure),
            TyKind::FnPtr(_, sig) => {
                let sig = tcx.fn_sig(sig);
                let params: Vec<Ty> = sig.params.iter().map(|s| s.0).collect();
                let hash = sig_hash(tcx, &params, sig.ret, &row_forms(tcx, &sig));
                plain(ShapeKind::Fn { hash })
            }
            TyKind::Ref(t) if tcx.kind(t) == TyKind::Str && forms[0] == StrForm::Part => {
                let string = self.plain(tcx, t)?;
                plain(ShapeKind::StrPart { string })
            }
            TyKind::Ref(t) if tcx.kind(t) == TyKind::Str && forms[0] == StrForm::Either => {
                plain(ShapeKind::StrEither)
            }
            TyKind::Ref(t) | TyKind::Raw(t) => {
                let kind = ShapeKind::Ptr {
                    to: self.shape(tcx, t, &pointee(tcx, t, forms))?,
                    words: (layout.size / p) as u8,
                    raw: matches!(tcx.kind(ty), TyKind::Raw(_)),
                };
                plain(kind)
            }
            TyKind::Boxed(t) => {
                let kind = ShapeKind::Ptr {
                    to: self.plain(tcx, t)?,
                    words: (layout.size / p) as u8,
                    raw: false,
                };
                Ok((kind, self.lang_fields(tcx, ty, 0)?))
            }
            TyKind::Str => Ok((ShapeKind::Str, self.lang_fields(tcx, ty, p)?)),
            TyKind::Array(t) => {
                let elem = self.plain(tcx, t)?;
                Ok((ShapeKind::Array { elem }, self.lang_fields(tcx, ty, p)?))
            }
            TyKind::Slice(t) => {
                let elem = self.plain(tcx, t)?;
                Ok((ShapeKind::Slice { elem }, self.lang_fields(tcx, ty, p)?))
            }
            TyKind::Fixed(t, n) => {
                let elem = self.plain(tcx, t)?;
                plain(ShapeKind::Fixed { elem, n })
            }
            TyKind::Nullable(t) => {
                let payload = self.shape(tcx, t, forms)?;
                let cases = layout.variants.as_ref().expect("a nullable has cases");
                let field = |offset| Field {
                    name: String::new(),
                    offset,
                    shape: payload,
                    shared_retag: false,
                };
                let case = |name: &str, i: usize| Case {
                    name: name.to_owned(),
                    tag: cases.variants[i].tag,
                    discr: None,
                    fields: cases.variants[i].fields.iter().map(|&o| field(o)).collect(),
                };
                plain(ShapeKind::Sum {
                    tag: tag_repr(cases.tag),
                    cases: vec![case("null", 0), case("present", 1)],
                })
            }
            TyKind::Tuple(parts) => {
                let parts = tcx.list(parts);
                let mut fields = Vec::new();
                let mut from = 0;
                for (i, &t) in parts.iter().enumerate() {
                    let to = from + str_slots(tcx, t);
                    let own = forms[from..to].to_vec();
                    from = to;
                    fields.push(Field {
                        name: i.to_string(),
                        offset: layout.fields[i],
                        shape: self.shape(tcx, t, &own)?,
                        shared_retag: false,
                    });
                }
                Ok((ShapeKind::Record { class: None }, fields))
            }
            TyKind::Object(shape) => {
                let mut fields = Vec::new();
                for (i, &(name, t)) in tcx.shape(shape).fields.iter().enumerate() {
                    fields.push(Field {
                        name: name.to_string(),
                        offset: layout.fields[i],
                        shape: self.plain(tcx, t)?,
                        shared_retag: false,
                    });
                }
                Ok((ShapeKind::Record { class: None }, fields))
            }
            TyKind::Adt(adt, args) => self.adt(tcx, adt, args, layout),
            TyKind::Param(_) | TyKind::Infer(_) => Err(LayoutError::Generic { ty }),
            TyKind::Error => Err(LayoutError::ErrorType { ty }),
        }
    }

    /// The declared fields of the `@lang` class behind `ty`, field `i` at `i * p`.
    fn lang_fields(&mut self, tcx: &Tcx, ty: Ty, p: u64) -> Result<Vec<Field>, LayoutError> {
        let Some((adt, args)) = tcx.lang_class_of(ty) else {
            return Ok(Vec::new());
        };
        let class = tcx.adt(adt).as_class().expect("a lang class is a class");
        let mut fields = Vec::new();
        for (i, f) in class.fields.iter().enumerate() {
            let t = tcx.field_ty(adt, None, FieldIdx::new(i), args);
            fields.push(Field {
                name: f.name.to_string(),
                offset: i as u64 * p,
                shape: self.plain(tcx, t)?,
                shared_retag: false,
            });
        }
        Ok(fields)
    }

    fn adt(
        &mut self,
        tcx: &Tcx,
        adt: AdtId,
        args: enrang_hir::TyList,
        layout: &Layout,
    ) -> Result<(ShapeKind, Vec<Field>), LayoutError> {
        match &tcx.adt(adt).kind {
            AdtKind::Interface(_) => {
                let slots = BTreeMap::new();
                Ok((ShapeKind::Iface { slots }, Vec::new()))
            }
            AdtKind::Class(class) => {
                let mut fields = Vec::new();
                for (i, f) in class.fields.iter().enumerate() {
                    let t = tcx.field_ty(adt, None, FieldIdx::new(i), args);
                    let form = str_forms(tcx, t, field_form(tcx, f.declared_in, f));
                    fields.push(Field {
                        name: f.name.to_string(),
                        offset: layout.fields[i],
                        shape: self.shape(tcx, t, &form)?,
                        shared_retag: !f.readonly_refs.is_empty(),
                    });
                }
                Ok((ShapeKind::Record { class: None }, fields))
            }
            AdtKind::Enum(e) => {
                let variants = layout.variants.as_ref().expect("an enum has cases");
                let mut cases = Vec::new();
                for (v, variant) in e.variants.iter().enumerate() {
                    let at = &variants.variants[v];
                    let mut fields = Vec::new();
                    for (i, f) in variant.fields.iter().enumerate() {
                        let t = tcx.field_ty(adt, Some(VariantIdx::new(v)), FieldIdx::new(i), args);
                        fields.push(Field {
                            name: f.name.to_string(),
                            offset: at.fields[i],
                            shape: self.plain(tcx, t)?,
                            shared_retag: false,
                        });
                    }
                    cases.push(Case {
                        name: variant.name.to_string(),
                        tag: at.tag,
                        discr: e.discriminant(VariantIdx::new(v)),
                        fields,
                    });
                }
                let tag = tag_repr(variants.tag);
                Ok((ShapeKind::Sum { tag, cases }, Vec::new()))
            }
        }
    }
}

/// The forms of a reference's pointee: none for `string` itself, whose reference
/// has the one slot.
fn pointee(tcx: &Tcx, t: Ty, forms: &Forms) -> Forms {
    forms[..str_slots(tcx, t)].to_vec()
}

fn tag_repr(tag: TagLayout) -> TagRepr {
    match tag {
        TagLayout::Direct { size } => TagRepr::Direct { width: size as u8 },
        TagLayout::NullWord => TagRepr::Niche,
    }
}
