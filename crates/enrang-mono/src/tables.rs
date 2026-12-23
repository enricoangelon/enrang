//! Method and interface tables (S:1655; A:638; M4 plan b.4).
//!
//! A class's table is its header, then, for each class from the root down to it,
//! what dynamic uses introduced there: the table of each interface its references
//! become, and one slot per overridable method called and set of string forms it is
//! called in. So a table starts with its base's, and a slot has one place in every
//! subclass's. An interface's table is the header, the two printers and the members
//! that are called. Only what is called has a slot, so tables are laid out when
//! nothing new is reached.

use std::collections::{BTreeMap, BTreeSet};

use enrang_hir::{ConstTree, ConstValue, DefId, FnRef, LangItem, Ty, TyKind};
use enrang_layout::StrForm;
use enrang_mir::{
    AggregateKind, Body, BodyOwner, Callee, ConvKind, InstanceId, Operand, Rvalue, ShimKind,
    StatementKind, StaticId, TerminatorKind,
};

use crate::program::{ClassInfo, Instance, Reach, Reloc, ShapeKind, StaticDef, TableRef, table};
use crate::resolve::Found;
use crate::strform::operand_ty;
use crate::worklist::{Mono, Res, Sig, internal, plain};

/// A word that a class adds to its table and its subclasses'.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Iface(Ty),
    /// A method the class declares, or one the compiler writes.
    Method(DefId),
}

#[derive(Default)]
pub struct Tables {
    /// Each class's table, made when first named.
    of: BTreeMap<Ty, StaticId>,
    /// The classes some object is of, whose tables need code.
    made: BTreeSet<Ty>,
    keys: BTreeMap<Ty, BTreeMap<Key, Reach>>,
    /// The slot of a method a subclass declares again, by class and method.
    same: BTreeMap<(Ty, DefId), (Ty, DefId)>,
    /// The members called through each interface.
    called: BTreeMap<Ty, BTreeMap<DefId, Reach>>,
    /// The types whose references become an interface's.
    converted: BTreeMap<(Ty, Ty), Reach>,
    ifaces: BTreeMap<(Ty, Ty), StaticId>,
}

impl Tables {
    fn count(&self) -> usize {
        let inner = |m: &BTreeMap<Ty, BTreeMap<_, _>>| m.values().map(BTreeMap::len).sum::<usize>();
        let called: usize = self.called.values().map(BTreeMap::len).sum();
        self.made.len() + inner(&self.keys) + called + self.converted.len()
    }
}

impl Mono<'_> {
    fn new_table(&mut self, name: String) -> StaticId {
        self.out.statics.push(StaticDef {
            name,
            bytes: Vec::new(),
            relocs: Vec::new(),
            rodata: true,
            align: self.out.ptr(),
            fixed: None,
        })
    }

    fn table_of(&mut self, class: Ty) -> StaticId {
        if let Some(&id) = self.tables.of.get(&class) {
            return id;
        }
        let id = self.new_table(format!("table of {}", self.tcx.ty_string(class)));
        self.tables.of.insert(class, id);
        id
    }

    /// The table an object of `class` is given.
    pub fn made(&mut self, class: Ty) -> Res<StaticId> {
        self.tables.made.insert(class);
        self.plain_shape(class)?;
        Ok(self.table_of(class))
    }

    /// Records what a lowered body asks of tables, and the bytes of its texts.
    pub fn record(&mut self, body: &Body) -> Res<()> {
        let tcx = self.tcx;
        let here = self.site();
        let mut texts = Vec::new();
        let mut kinds = Vec::new();
        for block in body.blocks.iter() {
            for st in &block.stmts {
                kinds.push((st.span, st.kind.clone()));
            }
            let mut term = block.term.kind.clone();
            crate::subst::terminator_operands(&mut term, &mut |op| texts.push(op.clone()));
            if let TerminatorKind::Call {
                callee: Callee::Virtual { method, table },
                ..
            } = &block.term.kind
            {
                let (TyKind::Ref(of) | TyKind::Boxed(of)) = tcx.kind(operand_ty(tcx, body, table))
                else {
                    return internal("a dynamic call on no reference");
                };
                let span = block.term.span;
                self.dynamic_call(of, method.def, Reach { span, ..here })?;
            }
        }
        for (span, mut kind) in kinds {
            crate::subst::statement_operands(&mut kind, &mut |op| texts.push(op.clone()));
            match kind {
                StatementKind::SetTable { class, .. } => {
                    self.made(class)?;
                }
                // An object built from its parts, a constant's or a clone's, is given
                // its table with them.
                StatementKind::Assign {
                    value: Rvalue::Aggregate(AggregateKind::Adt { adt, args, .. }, _),
                    ..
                } => {
                    let class = tcx.mk_adt(adt, &tcx.list(args));
                    if self.has_table(class) {
                        self.made(class)?;
                    }
                }
                StatementKind::Assign {
                    dest,
                    value: Rvalue::Convert(ConvKind::RefToInterface | ConvKind::BoxToInterface, op),
                } => {
                    let to = body.place_ty(tcx, dest).map(|t| tcx.kind(t.ty));
                    let from = tcx.kind(operand_ty(tcx, body, &op));
                    let (
                        TyKind::Ref(a) | TyKind::Boxed(a),
                        Some(TyKind::Ref(b) | TyKind::Boxed(b)),
                    ) = (from, to)
                    else {
                        return internal("an interface made of no reference");
                    };
                    let site = Reach { span, ..here };
                    if self.is_open(a) {
                        let keys = self.tables.keys.entry(a).or_default();
                        keys.entry(Key::Iface(b)).or_insert(site);
                    }
                    self.tables.converted.entry((a, b)).or_insert(site);
                }
                _ => {}
            }
        }
        for op in texts {
            if let enrang_mir::Operand::Const(c) = op
                && let enrang_mir::ConstKind::Value(enrang_hir::ConstValue::Str(id)) = c.kind
            {
                self.text(id);
            }
        }
        Ok(())
    }

    /// Records a call of `method` through a reference to `of`.
    fn dynamic_call(&mut self, of: Ty, method: DefId, site: Reach) -> Res<()> {
        if self.tcx.is_interface_ty(of) {
            let called = self.tables.called.entry(of).or_default();
            called.entry(method).or_insert(site);
            return Ok(());
        }
        let class = match self.is_glue(method) {
            true => of,
            false => match self.declared_in(of, method) {
                Some(class) => class,
                None => return internal("a dynamic call of another class's method"),
            },
        };
        let slot = match self.is_glue(method) {
            true => (class, method),
            false => self.first_slot(class, method),
        };
        self.tables.same.insert((class, method), slot);
        let keys = self.tables.keys.entry(slot.0).or_default();
        keys.entry(Key::Method(slot.1)).or_insert(site);
        Ok(())
    }

    /// The functions a dynamic call names to reach what the compiler writes for the
    /// object's own type: `Display.fmt` and `fmtNested`, and `__eq` and `__show` in a
    /// test build.
    fn is_glue(&self, method: DefId) -> bool {
        self.is_member_of(method, LangItem::Display)
            || (self.tcx.lang_item_of(method)).is_some_and(LangItem::is_per_object)
    }

    /// A call of the glue `method` on the object that `this`, a reference to `ty`,
    /// refers to: its own type's, read from its table.
    pub fn own_glue(&self, method: DefId, ty: Ty, this: &Operand) -> Res<Callee> {
        let table = match this {
            Operand::Move(p) | Operand::Copy(p) => Operand::Copy(*p),
            Operand::Const(_) => return internal("an object that is a constant"),
        };
        let args = match self.tcx.sig(method).receiver {
            Some(_) => self.tcx.empty_list(),
            None => self.tcx.intern_list(&[ty]),
        };
        let method = FnRef { def: method, args };
        Ok(Callee::Virtual { method, table })
    }

    /// The word of one of the two printers in every interface's table.
    fn printer_word(&self, method: DefId) -> Option<u32> {
        if self.tcx.lang_opt(LangItem::FmtNested) == Some(method) {
            return Some(table::FMT_NESTED);
        }
        (self.is_member_of(method, LangItem::Display)).then_some(table::FMT)
    }

    /// A class's method at the class's arguments.
    fn method_of(&self, class: Ty, method: DefId) -> FnRef {
        let mut args = match self.tcx.kind(class) {
            TyKind::Adt(_, args) => self.tcx.list(args).to_vec(),
            _ => Vec::new(),
        };
        let all = self.tcx.all_params(self.tcx.sig(method).generics).len();
        args.resize(all, self.tcx.common().error);
        self.dynamic(FnRef {
            def: method,
            args: self.tcx.intern_list(&args),
        })
    }

    /// The highest declaration that `method` of `class` overrides and that is
    /// called in the same forms: the two share a slot (S:1655).
    fn first_slot(&self, class: Ty, method: DefId) -> (Ty, DefId) {
        let f = self.method_of(class, method);
        let sig = self.decl_sig(f);
        for base in self.chain(class).into_iter().rev() {
            let TyKind::Adt(adt, _) = self.tcx.kind(base) else {
                continue;
            };
            for &def in &self.tcx.adt(adt).as_class().expect("a class").methods {
                if !self.has_slot(def) || self.tcx.def(def).name() != self.tcx.def(method).name() {
                    continue;
                }
                let g = self.method_of(base, def);
                let other = self.decl_sig(g);
                if self.implementation(class, g).def == method
                    && other.forms == sig.forms
                    && other.ret == sig.ret
                {
                    return (base, def);
                }
            }
        }
        (class, method)
    }

    /// Makes the code each table now needs; whether any is new.
    pub fn settle(&mut self) -> Res<bool> {
        let before = (self.out.instances.len(), self.tables.count());
        for class in self.tables.made.clone() {
            self.words(class)?;
        }
        for ((from, iface), site) in self.tables.converted.clone() {
            if !self.is_open(from) {
                self.at(site);
                self.iface_members(from, iface)?;
            }
        }
        Ok(before != (self.out.instances.len(), self.tables.count()))
    }

    /// The code of the words after the header of the table of `class`.
    fn words(&mut self, class: Ty) -> Res<Vec<Reloc>> {
        let mut out = Vec::new();
        let mut chain = self.chain(class);
        chain.reverse();
        for level in chain {
            let keys = self.tables.keys.get(&level).cloned().unwrap_or_default();
            for (key, site) in keys {
                self.at(site);
                out.push(match key {
                    Key::Iface(iface) => {
                        self.iface_members(class, iface)?;
                        Reloc::Static(self.iface_table(class, iface))
                    }
                    Key::Method(m) if self.is_glue(m) => Reloc::Inst(self.glue_for(class, m)?),
                    Key::Method(m) => Reloc::Inst(self.slot(class, level, m)?),
                });
            }
        }
        self.shim(ShimKind::DropGlue(class))?;
        Ok(out)
    }

    /// What `ty` runs for the glue `method`, given an object by its address and a
    /// `string` by its descriptor's.
    fn glue_for(&mut self, ty: Ty, method: DefId) -> Res<InstanceId> {
        let whole = |mut sig: Sig| {
            let forms = sig.forms.params.iter_mut().flatten();
            forms.for_each(|f| *f = StrForm::Whole);
            sig
        };
        if self.is_member_of(method, LangItem::Display) {
            let glue = plain(self.tcx, BodyOwner::Shim(ShimKind::DisplayGlue(ty)));
            let forms = match self.tcx.kind(ty) {
                TyKind::Str => Some(whole(self.sig_of(&glue)?).forms),
                _ => None,
            };
            return self.instance(Instance { forms, ..glue });
        }
        let args = self.tcx.intern_list(&[ty]);
        let f = FnRef { def: method, args };
        let sig = whole(self.decl_sig(f));
        self.adapted(f, &sig.params, sig.ret, sig.forms)
    }

    /// What an object of `class` runs for the method `m` that `level` declares.
    fn slot(&mut self, class: Ty, level: Ty, m: DefId) -> Res<InstanceId> {
        let f = self.method_of(level, m);
        let mut sig = self.decl_sig(f);
        sig.params[0] = self.tcx.mk_ref(class);
        let g = self.implementation(class, f);
        self.entry(g, sig)
    }

    fn entry(&mut self, g: FnRef, sig: Sig) -> Res<InstanceId> {
        if !self.is_abstract(g.def) {
            return self.adapted(g, &sig.params, sig.ret, sig.forms);
        }
        let mut list = sig.params;
        list.push(sig.ret);
        self.instance(Instance {
            args: self.tcx.intern_list(&list),
            forms: Some(sig.forms),
            ..plain(self.tcx, BodyOwner::Shim(ShimKind::AbstractStub(g)))
        })
    }

    /// What `ty` runs for each member called through `iface`, the printers first.
    fn iface_members(&mut self, ty: Ty, iface: Ty) -> Res<Vec<(DefId, InstanceId)>> {
        let tcx = self.tcx;
        self.shim(ShimKind::DropGlue(ty))?;
        let mut out = Vec::new();
        for (m, site) in self.tables.called.get(&iface).cloned().unwrap_or_default() {
            self.at(site);
            if self.is_glue(m) {
                out.push((m, self.glue_for(ty, m)?));
                continue;
            }
            let mut f = self.method_of(iface, m);
            let mut args = tcx.list(f.args).to_vec();
            args.push(ty);
            f.args = tcx.intern_list(&args);
            let mut sig = self.decl_sig(f);
            // An object is given by its address, a string by its descriptor's.
            sig.forms.params[0].fill(StrForm::Whole);
            let Some(mut g) = self.member_for(ty, f) else {
                return internal(format!(
                    "`{}` has no `{}`",
                    tcx.ty_string(ty),
                    self.def_name(m)
                ));
            };
            if self.is_open(ty) {
                g = self.implementation(ty, g);
            }
            debug_assert!(matches!(self.resolve(g, None, false), Ok(Found::Fn(_))));
            out.push((m, self.entry(g, sig)?));
        }
        Ok(out)
    }

    fn iface_table(&mut self, ty: Ty, iface: Ty) -> StaticId {
        if let Some(&id) = self.tables.ifaces.get(&(ty, iface)) {
            return id;
        }
        let (a, b) = (self.tcx.ty_string(ty), self.tcx.ty_string(iface));
        let id = self.new_table(format!("table of {a} as {b}"));
        self.tables.ifaces.insert((ty, iface), id);
        id
    }

    /// The word of each member called through `iface`.
    fn iface_slots(&self, iface: Ty) -> BTreeMap<DefId, u32> {
        let mut next = table::MEMBERS;
        let mut out = BTreeMap::new();
        for &m in self
            .tables
            .called
            .get(&iface)
            .into_iter()
            .flat_map(|c| c.keys())
        {
            let word = self.printer_word(m).unwrap_or_else(|| {
                next += 1;
                next - 1
            });
            out.insert(m, word);
        }
        out
    }

    /// The word of each key a class's table has.
    fn class_slots(&self, class: Ty) -> BTreeMap<(Ty, Key), u32> {
        let mut out = BTreeMap::new();
        let mut chain = self.chain(class);
        chain.reverse();
        for level in chain {
            for &key in self
                .tables
                .keys
                .get(&level)
                .into_iter()
                .flat_map(|k| k.keys())
            {
                out.insert((level, key), table::HEAD + out.len() as u32);
            }
        }
        out
    }

    // -----------------------------------------------------------------------------
    // Writing them, once everything is reached.

    pub fn fill_tables(&mut self) -> Res<()> {
        let p = self.out.ptr() as usize;
        // Each shape's facts first.
        let mut i = 0;
        while i < self.shapes.of.len() {
            let id = crate::ShapeId(i as u32);
            i += 1;
            let ty = self.shapes.of[id].0;
            if self.tcx.is_interface_ty(ty) {
                let slots = self.iface_slots(ty);
                self.shapes.shapes[id].kind = ShapeKind::Iface { slots };
            } else if self.has_table(ty) {
                let below = |c: &&Ty| self.chain(**c).contains(&ty);
                let used = self.tables.made.iter().find(below).copied();
                let info = ClassInfo {
                    table: self.table_of(ty),
                    used: used.map(|c| self.table_of(c)),
                    slots: self.method_slots(ty),
                };
                self.shapes.shapes[id].kind = ShapeKind::Record { class: Some(info) };
            }
        }
        for (from, iface) in self.tables.converted.clone().into_keys() {
            let to = self.plain_shape(iface)?;
            let table = match self.is_open(from) {
                true => {
                    let slots = self.class_slots(from);
                    let key = |t: &Ty| slots.get(&(*t, Key::Iface(iface))).copied();
                    match self.chain(from).iter().rev().find_map(key) {
                        Some(word) => TableRef::Indexed(word),
                        None => return internal("an interface with no word in the table"),
                    }
                }
                false => TableRef::Static(self.iface_table(from, iface)),
            };
            let from = self.plain_shape(from)?;
            self.shapes.shapes[from].ifaces.insert(to, table);
        }
        for (class, id) in self.tables.of.clone() {
            let made = self.tables.made.contains(&class);
            let words = match made {
                true => self.words(class)?,
                false => Vec::new(),
            };
            let n = table::HEAD as usize + self.class_slots(class).len();
            self.out.statics[id].bytes = vec![0; n * p];
            self.header(id, class, made)?;
            let relocs = words.into_iter().enumerate();
            let at = |i: usize| ((table::HEAD as usize + i) * p) as u32;
            let relocs = relocs.map(|(i, r)| (at(i), r));
            self.out.statics[id].relocs.extend(relocs);
        }
        for ((ty, iface), id) in self.tables.ifaces.clone() {
            let slots = self.iface_slots(iface);
            let members = slots
                .keys()
                .filter(|&&m| self.printer_word(m).is_none())
                .count();
            self.out.statics[id].bytes = vec![0; (table::MEMBERS as usize + members) * p];
            self.header(id, ty, true)?;
            for (m, inst) in self.iface_members(ty, iface)? {
                let at = slots[&m] * p as u32;
                self.out.statics[id].relocs.push((at, Reloc::Inst(inst)));
            }
        }
        for def in self.out.statics.iter_mut() {
            def.relocs.sort_by_key(|r| r.0);
        }
        match self.settle()? {
            true => internal("a table's code was made after every table"),
            false => Ok(()),
        }
    }

    /// The word of each method a dynamic call on `class` can name.
    fn method_slots(&self, class: Ty) -> BTreeMap<DefId, u32> {
        let words = self.class_slots(class);
        let mut out = BTreeMap::new();
        let mut chain = self.chain(class);
        chain.reverse();
        for level in chain {
            for (&(_, m), &(at, first)) in
                (self.tables.same.iter()).filter(|((of, _), _)| *of == level)
            {
                if let Some(&word) = words.get(&(at, Key::Method(first))) {
                    out.entry(m).or_insert(word);
                }
            }
        }
        out
    }

    fn header(&mut self, id: StaticId, ty: Ty, code: bool) -> Res<()> {
        let p = self.out.ptr() as usize;
        let shape = self.plain_shape(ty)?;
        let (size, align) = {
            let s = &self.shapes.shapes[shape];
            (s.size, s.align)
        };
        let def = &mut self.out.statics[id];
        for (word, n) in [(table::SIZE, size), (table::ALIGN, align)] {
            let at = word as usize * p;
            def.bytes[at..at + p].copy_from_slice(&n.to_le_bytes()[..p]);
        }
        let name = self.tcx.intern_str(&self.tcx.ty_string(ty));
        let name = ConstTree::Scalar(ConstValue::Str(name));
        let name = self.new_static("name", self.tcx.common().str, Some(&name))?;
        let name = Reloc::Static(name);
        self.out.statics[id]
            .relocs
            .push((table::NAME * p as u32, name));
        if code {
            let glue = Reloc::Inst(self.shim(ShimKind::DropGlue(ty))?);
            self.out.statics[id]
                .relocs
                .push((table::DROP * p as u32, glue));
        }
        Ok(())
    }
}
