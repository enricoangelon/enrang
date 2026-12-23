//! Printing (S:648; A:640, A:977; M4 plan b.6): what each type writes to a
//! `Formatter`. A reference, a box and a nullable print what they hold, in place;
//! a class or an enum through its written `fmt`, else its parts by name, in glue of
//! its own; numbers and texts through the library. A text inside another value is
//! quoted.

use enrang_base::Idx;
use enrang_hir::{CastKind, FieldIdx, LangItem, Ty, TyKind, VariantIdx, VariantValue};
use enrang_layout::str_slots;
use enrang_mir::{BinOp, Body, Callee, Operand, Place, Proj, Rvalue, ShimKind};

use crate::emit::Emit;
use crate::worklist::{Mono, Res, internal};

impl Mono<'_> {
    pub fn formatter_ref(&self) -> Res<Ty> {
        match self.tcx.lang_adt(LangItem::Formatter) {
            Some(adt) => Ok(self.tcx.mk_ref(self.tcx.mk_adt(adt, &[]))),
            None => internal("the library has no `Formatter`"),
        }
    }

    /// Writes a fixed text.
    pub fn write(&mut self, e: &mut Emit, f: &Operand, text: &str) -> Res<()> {
        if text.is_empty() {
            return Ok(());
        }
        let args = vec![e.again(f), e.text(text)];
        self.call_lang(e, LangItem::Formatter, Some("write"), &[], args)?;
        Ok(())
    }

    /// Prints the value at `place`, `nested` when it is inside another.
    pub fn print(
        &mut self,
        e: &mut Emit,
        ty: Ty,
        place: Place,
        f: &Operand,
        nested: bool,
    ) -> Res<()> {
        let tcx = self.tcx;
        let kind = tcx.kind(ty);
        match kind {
            TyKind::Void | TyKind::Never => return Ok(()),
            TyKind::Ref(t) | TyKind::Boxed(t) => {
                let to = e.deref(place);
                return self.print(e, t, to, f, nested);
            }
            TyKind::Nullable(t) => {
                let mut done = Ok(());
                e.cases(place, 2, |e, v| {
                    done = std::mem::replace(&mut done, Ok(())).and_then(|()| {
                        if v != VariantIdx::PRESENT.index() {
                            return self.write(e, f, "null");
                        }
                        let p = e.payload(place, VariantIdx::PRESENT, 0);
                        self.print(e, t, p, f, nested)
                    });
                    true
                });
                return done;
            }
            // A tuple whose parts are texts has them in its own forms (b.7).
            TyKind::Tuple(_) if str_slots(tcx, ty) > 0 => {
                return self.print_parts(e, ty, place, f, nested);
            }
            TyKind::Raw(_) | TyKind::FnPtr(..) | TyKind::Closure(_) => {
                return self.print_address(e, place, f);
            }
            _ => {}
        }
        let quotes = nested && self.quotes(ty);
        let this = e.shared(place);
        let args = vec![this, e.again(f)];
        if tcx.is_interface_ty(ty) || self.is_open(ty) {
            let method = match quotes {
                true => self.lang(LangItem::FmtNested)?,
                false => self.fmt_method()?,
            };
            let callee = self.own_glue(method, ty, &args[0])?;
            e.call(callee, args, tcx.common().void);
            return Ok(());
        }
        let id = match kind {
            TyKind::Str if nested => {
                self.call_lang(e, LangItem::FmtQuoted, None, &[], args)?;
                return Ok(());
            }
            _ if quotes => {
                let def = self.lang(LangItem::FmtNested)?;
                self.func(def, tcx.intern_list(&[ty]))?
            }
            TyKind::Array(t) | TyKind::Fixed(t, _) | TyKind::Slice(t) => {
                let view = tcx.mk_slice(t);
                let [this, f] = <[Operand; 2]>::try_from(args).expect("two");
                let this = self.coerce(e, this, tcx.mk_ref(view))?;
                let id = self.shim(ShimKind::DisplayGlue(view))?;
                e.call(Callee::Inst(id), vec![this, f], tcx.common().void);
                return Ok(());
            }
            _ => match self.any_method(ty, "fmt") {
                Some(own) => {
                    self.call(e, own, args)?;
                    return Ok(());
                }
                None => self.shim(ShimKind::DisplayGlue(ty))?,
            },
        };
        e.call(Callee::Inst(id), args, tcx.common().void);
        Ok(())
    }

    /// `Display.fmt`.
    pub fn fmt_method(&self) -> Res<enrang_hir::DefId> {
        let iface = self.tcx.lang_adt(LangItem::Display);
        match iface.and_then(|a| self.tcx.adt(a).own_methods().first()) {
            Some(&m) => Ok(m),
            None => internal("the library has no `Display.fmt`"),
        }
    }

    /// Whether a value of `ty` inside another prints otherwise than on its own.
    fn quotes(&self, ty: Ty) -> bool {
        let tcx = self.tcx;
        match tcx.kind(ty) {
            TyKind::Str => true,
            TyKind::Adt(adt, _) if tcx.is_lang_adt(adt, LangItem::Failure) => true,
            TyKind::Adt(adt, _) => match tcx.adt(adt).as_enum() {
                Some(def) => {
                    let text =
                        |v: &enrang_hir::VariantDef| matches!(v.value, Some(VariantValue::Text(_)));
                    def.variants.iter().any(text) && self.any_method(ty, "fmt").is_none()
                }
                None => tcx.is_interface_ty(ty),
            },
            _ => false,
        }
    }

    /// The body of `fmtNested<T>`.
    pub fn nested_printer(&mut self, inst: enrang_mir::BodyOwner, ty: Ty) -> Res<Body> {
        let params = [self.tcx.mk_ref(ty), self.formatter_ref()?];
        let void = self.tcx.common().void;
        // A function's body, so named after it.
        let mut e = Emit::shim(self.tcx, ShimKind::DisplayGlue(ty), &params, void);
        e.body.owner = inst;
        let place = e.deref(enrang_mir::Local(1));
        let f = Operand::Copy(enrang_mir::Local(2).into());
        match self.quotes(ty) && !self.tcx.is_interface_ty(ty) && self.tcx.kind(ty) != TyKind::Str {
            true => self.print_parts(&mut e, ty, place, &f, true)?,
            false => self.print(&mut e, ty, place, &f, true)?,
        }
        Ok(e.ret())
    }

    fn print_address(&mut self, e: &mut Emit, place: Place, f: &Operand) -> Res<()> {
        let (u8, usize) = (self.tcx.common().u8, self.tcx.common().usize);
        // Its first word, whatever the value is.
        let at = e.address(place, self.tcx.mk_raw(u8));
        let word = e.deref(at);
        let n = e.cast(CastKind::RawToUsize, word, usize);
        let args = vec![Operand::Copy(n.into()), e.again(f)];
        self.call_lang(e, LangItem::FmtAddress, None, &[], args)?;
        Ok(())
    }

    /// Prints a value by its parts, or through the `fmt` its class writes.
    pub fn print_parts(
        &mut self,
        e: &mut Emit,
        ty: Ty,
        place: Place,
        f: &Operand,
        nested: bool,
    ) -> Res<()> {
        let tcx = self.tcx;
        let kind = tcx.kind(ty);
        if let TyKind::Adt(adt, _) = kind
            && nested
            && tcx.is_lang_adt(adt, LangItem::Failure)
        {
            let text = e.field(place, self.lang_field(LangItem::Failure, "text")?);
            return self.print(e, tcx.common().str, text, f, true);
        }
        if let TyKind::Adt(..) = kind
            && let Some(own) = self.any_method(ty, "fmt")
        {
            let args = vec![e.shared(place), e.again(f)];
            self.call(e, own, args)?;
            return Ok(());
        }
        match kind {
            TyKind::Tuple(parts) => {
                let n = tcx.list(parts).len();
                self.write(e, f, "[")?;
                for i in 0..n {
                    self.write(e, f, if i > 0 { ", " } else { "" })?;
                    let p = e.field(place, i);
                    self.print_part(e, p, f)?;
                }
                self.write(e, f, "]")
            }
            TyKind::Object(shape) => {
                let names: Vec<String> = (tcx.shape(shape).fields.iter())
                    .map(|(name, _)| name.to_string())
                    .collect();
                let fields = (names.into_iter().enumerate())
                    .map(|(i, name)| (name, e.field(place, i)))
                    .collect();
                self.print_fields(e, "", fields, f)
            }
            TyKind::Slice(_) | TyKind::Array(_) | TyKind::Fixed(..) => {
                self.write(e, f, "[")?;
                let (isize, bool) = (tcx.common().isize, tcx.common().bool);
                let mut done = Ok(());
                e.elements(place, false, |e, i| {
                    let zero = e.int(0, isize);
                    let later = e.binary(BinOp::Gt, Operand::Copy(i.into()), zero, bool);
                    let first = e.when(later);
                    done = self.write(e, f, ", ");
                    e.flow(first);
                    let p = e.proj(place, &[Proj::Index(i)]);
                    if done.is_ok() {
                        done = self.print_part(e, p, f);
                    }
                });
                done?;
                self.write(e, f, "]")
            }
            TyKind::Adt(adt, _) => {
                let def = tcx.adt(adt);
                let name = def.name.to_string();
                if let Some(class) = def.as_class() {
                    let fields = (class.fields.iter().enumerate())
                        .map(|(i, field)| (field.name.to_string(), e.field(place, i)))
                        .collect();
                    return self.print_fields(e, &name, fields, f);
                }
                let Some(def) = def.as_enum() else {
                    return internal("an interface printed by its parts");
                };
                let bare = tcx.is_lang_adt(adt, LangItem::Result);
                let mut done = Ok(());
                e.cases(place, def.variants.len(), |e, v| {
                    let case = &def.variants[v];
                    let title = match bare {
                        true => case.name.to_string(),
                        false => format!("{name}.{}", case.name),
                    };
                    let fields: Vec<(String, Place)> = (0..case.fields.len())
                        .map(|i| {
                            let p = e.payload(place, VariantIdx::new(v), i);
                            (case.fields[i].name.to_string(), p)
                        })
                        .collect();
                    let one = match case.value {
                        Some(VariantValue::Text(id)) => {
                            let text = tcx.str(id);
                            match nested {
                                true => self.write(e, f, &quoted(&text)),
                                false => self.write(e, f, &text),
                            }
                        }
                        _ => self.print_fields(e, &title, fields, f),
                    };
                    done = std::mem::replace(&mut done, Ok(())).and(one);
                    true
                });
                done
            }
            // Asked for only through an interface's table.
            TyKind::Void
            | TyKind::Nullable(_)
            | TyKind::Ref(_)
            | TyKind::Boxed(_)
            | TyKind::Raw(_)
            | TyKind::FnPtr(..) => self.print(e, ty, place, f, nested),
            _ => internal(format!("no printing of `{}`", tcx.ty_string(ty))),
        }
    }

    /// `Name { a: 1, b: 2 }`, or the name alone with no field to print; an anonymous
    /// object, whose name is empty, is then `{}`.
    fn print_fields(
        &mut self,
        e: &mut Emit,
        name: &str,
        fields: Vec<(String, Place)>,
        f: &Operand,
    ) -> Res<()> {
        let shown: Vec<(String, Place)> = (fields.into_iter())
            .filter(|(_, p)| self.tcx.kind(e.ty(*p)) != TyKind::Void)
            .collect();
        if shown.is_empty() {
            return self.write(e, f, if name.is_empty() { "{}" } else { name });
        }
        let mut before = match name {
            "" => "{ ".to_owned(),
            _ => format!("{name} {{ "),
        };
        for (field, p) in shown {
            self.write(e, f, &format!("{before}{field}: "))?;
            self.print_part(e, p, f)?;
            before = ", ".to_owned();
        }
        self.write(e, f, " }")
    }

    /// A part of another value, copied out first from a `@packed` class.
    fn print_part(&mut self, e: &mut Emit, p: Place, f: &Operand) -> Res<()> {
        let at = e.unpacked(p);
        self.print(e, e.ty(at), at, f, true)
    }
}

/// `text` as `__fmtQuoted` writes it.
fn quoted(text: &str) -> String {
    let mut out = String::from("'");
    for c in text.chars() {
        match c {
            '\\' => out += "\\\\",
            '\'' => out += "\\'",
            '\n' => out += "\\n",
            '\t' => out += "\\t",
            '\r' => out += "\\r",
            '\0' => out += "\\0",
            c if c < ' ' || c == '\u{7f}' => out += &format!("\\x{:02X}", c as u32),
            c => out.push(c),
        }
    }
    out + "'"
}

impl Emit<'_> {
    /// `p`, or a copy of it when it is a field of a `@packed` class.
    pub fn unpacked(&mut self, p: Place) -> Place {
        match self.is_packed(p) {
            true => {
                let ty = self.ty(p);
                self.hold(ty, Rvalue::Use(Operand::Copy(p))).into()
            }
            false => p,
        }
    }

    /// Whether `p` is a field of a `@packed` class.
    fn is_packed(&self, p: Place) -> bool {
        let mut at = enrang_mir::PlaceTy::of(self.body.locals[p.local].ty);
        for &proj in self.body.projs(p) {
            if let (Proj::Field(FieldIdx(_)), TyKind::Adt(adt, _)) = (proj, self.tcx.kind(at.ty))
                && self.tcx.def(self.tcx.adt(adt).def).attrs.packed
            {
                return true;
            }
            match at.project(self.tcx, proj) {
                Some(next) => at = next,
                None => return false,
            }
        }
        false
    }

    /// `&place` for a parameter that writes, of a value made here.
    pub fn exclusive(&mut self, place: impl Into<Place>) -> Operand {
        self.borrow(place, true)
    }
}
