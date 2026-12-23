//! What a call reaches at concrete types (A:599-602; M4 plan b.3 step 2): a bound's
//! or an interface's member becomes the type's own, an overridable method of an
//! object of a known class its class's, and the members the compiler writes
//! (`clone`, `equals`, printing) their glue.

use enrang_base::{Idx, Symbol};
use enrang_hir::{
    Bound, ClassModifier, DefId, DefKind, FnRef, FoundMethod, Implicit, LangItem, MemberKind,
    ModuleId, ParamEnv, Receiver, Ty, TyKind, TyList, Vis,
};

use crate::worklist::{Mono, Res, internal};

/// What a call runs.
#[derive(Clone, Copy, Debug)]
pub enum Found {
    Fn(FnRef),
    /// This method of the receiver's class or interface, through its table.
    Virtual(FnRef),
    /// The compiler's `clone`, `equals` and printer of a type.
    Clone(Ty),
    Equal(Ty),
    Print(Ty),
}

impl Mono<'_> {
    /// `f`, or the function that a library `declare` with a `@lang` name stands for:
    /// the OS layer's, which `core` and `alloc` do not import.
    fn defined(&self, f: FnRef) -> Res<FnRef> {
        let data = self.tcx.def(f.def);
        let def = match (data.kind, data.attrs.lang) {
            (DefKind::DeclareFn, Some(item)) => self.lang(item)?,
            _ => f.def,
        };
        Ok(FnRef { def, ..f })
    }

    /// Resolves a call of `f` whose first argument is of type `recv`; `dynamic`
    /// when the MIR calls it through a table.
    pub fn resolve(&self, f: FnRef, recv: Option<Ty>, dynamic: bool) -> Res<Found> {
        let tcx = self.tcx;
        let f = self.defined(f)?;
        let object = recv.map(|t| match tcx.kind(t) {
            TyKind::Ref(t) | TyKind::Boxed(t) => t,
            _ => t,
        });
        if self.iface_of(f.def).is_none() {
            let Some(object) = object.filter(|_| dynamic) else {
                return Ok(Found::Fn(f));
            };
            return Ok(match self.is_open(object) {
                true => Found::Virtual(self.dynamic(f)),
                false => Found::Fn(self.implementation(object, f)),
            });
        }
        let args = tcx.list(f.args);
        let n = tcx.all_params(tcx.sig(f.def).generics).len();
        let Some(me) = args.get(n).copied().or(object) else {
            return internal(format!("`{}` called on nothing", self.def_name(f.def)));
        };
        if self.is_member_of(f.def, LangItem::Display) {
            return Ok(Found::Print(me));
        }
        if tcx.is_interface_ty(me) {
            return Ok(Found::Virtual(self.dynamic(f)));
        }
        if self.is_member_of(f.def, LangItem::Clone) {
            return Ok(match self.own_clone(me) {
                Some(g) => Found::Fn(g),
                None => Found::Clone(me),
            });
        }
        let Some(g) = self.member_for(me, f) else {
            if self.is_member_of(f.def, LangItem::Eq) {
                return Ok(Found::Equal(me));
            }
            return internal(format!(
                "`{}` has no `{}`",
                tcx.ty_string(me),
                self.def_name(f.def)
            ));
        };
        Ok(match self.is_open(me) && self.has_slot(g.def) {
            true => Found::Virtual(self.dynamic(g)),
            false => Found::Fn(g),
        })
    }

    pub fn is_member_of(&self, def: DefId, item: LangItem) -> bool {
        self.iface_of(def).is_some() && self.iface_of(def) == self.tcx.lang_adt(item)
    }

    /// Whether an object behind a reference to `ty` may be of a subclass.
    pub fn is_open(&self, ty: Ty) -> bool {
        match self.tcx.kind(ty) {
            TyKind::Adt(adt, _) => (self.tcx.adt(adt).as_class())
                .is_some_and(|c| c.hidden_table && c.modifier != ClassModifier::Final),
            _ => false,
        }
    }

    /// Whether a class's method has a table slot (A:1279).
    pub fn has_slot(&self, def: DefId) -> bool {
        let tcx = self.tcx;
        let of_class = (tcx.def(def).parent.and_then(|p| tcx.adt_of(p)))
            .is_some_and(|adt| tcx.adt(adt).is_class());
        of_class
            && tcx.def(def).vis != Vis::Private
            && tcx.takes_this(def)
            && !self.moves_this(def)
            && tcx.once_per_type(def).is_none()
    }

    /// `f` with its own implicit interface parameters standing for the interface
    /// itself, the one copy a table's slot can name (A:1279).
    pub fn dynamic(&self, f: FnRef) -> FnRef {
        let tcx = self.tcx;
        let g = tcx.sig(f.def).generics;
        let all = tcx.all_params(g);
        let own = all.len() - tcx.generics(g).params.len();
        let subst = self.fn_subst(f);
        let mut args = tcx.list(f.args).to_vec();
        for (i, &p) in all.iter().enumerate().skip(own) {
            if let Some(Implicit::Interface(adt)) = tcx.param(p).implicit {
                let bound = tcx.param(p).bounds.iter().map(|&b| tcx.bound(b));
                let of = bound.filter(|b| b.adt() == adt).map(Bound::args).next();
                let of = of.map_or(Vec::new(), |l| tcx.list(l).to_vec());
                args[i] = subst.ty(tcx, tcx.mk_adt(adt, &of));
            }
        }
        args.truncate(all.len());
        FnRef {
            def: f.def,
            args: tcx.intern_list(&args),
        }
    }

    /// The type arguments a call gives `f`'s own parameters.
    pub fn own_args(&self, f: FnRef) -> Vec<Ty> {
        let g = self.tcx.sig(f.def).generics;
        let own = self.tcx.generics(g).params.len();
        let all = self.tcx.all_params(g).len();
        self.tcx.list(f.args)[all - own..all].to_vec()
    }

    /// The parameter types of `f` without `this`, `Self` standing for `me`.
    fn wanted(&self, f: FnRef, me: Ty) -> Vec<Ty> {
        let tcx = self.tcx;
        let mut subst = self.fn_subst(f);
        if let Some(iface) = self.iface_of(f.def) {
            let p = tcx.adt(iface).as_interface().expect("one").self_param;
            if !subst.params.contains(&p) {
                subst.params.push(p);
                subst.args.push(me);
            }
        }
        let params = tcx.sig(f.def).params.iter();
        params.map(|p| subst.ty(tcx, p.ty)).collect()
    }

    /// `m` at its owner's arguments, given `own`, when it takes `want`.
    fn taking(&self, m: FoundMethod, own: &[Ty], want: &[Ty], this: bool) -> Option<FnRef> {
        let tcx = self.tcx;
        let sig = tcx.sig_opt(m.def)?;
        let mut args = tcx.list(m.args).to_vec();
        args.extend(own);
        let f = FnRef {
            def: m.def,
            args: tcx.intern_list(&args),
        };
        let fits = tcx.takes_this(m.def) == this
            && args.len() == tcx.all_params(sig.generics).len()
            && sig.params.len() == want.len()
            && (self.wanted(f, tcx.common().error).iter().zip(want))
                .all(|(&a, &b)| tcx.same_ignoring_rows(a, b));
        fits.then_some(f)
    }

    /// The member of `me` that satisfies the interface member `f`: its own or an
    /// inherited one, then an `extend` block's, those the body here sees first.
    pub fn member_for(&self, me: Ty, f: FnRef) -> Option<FnRef> {
        let name = self.tcx.def(f.def).name()?;
        let (want, own) = (self.wanted(f, me), self.own_args(f));
        let this = self.tcx.takes_this(f.def);
        let fits = |m: &FoundMethod| self.taking(*m, &own, &want, this);
        self.members(me, name).iter().find_map(fits)
    }

    /// Every method `name` of `ty`, nearest first.
    fn members(&self, ty: Ty, name: Symbol) -> Vec<FoundMethod> {
        let tcx = self.tcx;
        let from: Vec<ModuleId> = (self.module_here().into_iter())
            .chain(
                match tcx.kind(ty) {
                    TyKind::Adt(adt, _) => Some(adt),
                    _ => tcx.lang_class_of(ty).map(|c| c.0),
                }
                .map(|adt| tcx.def(tcx.adt(adt).def).module),
            )
            .collect();
        let mut out = Vec::new();
        for m in from {
            if let Some(found) = tcx.member_in(ty, name, m, &ParamEnv::empty())
                && let MemberKind::Methods(ms) = found.kind
            {
                out.extend(ms);
            }
        }
        let on = |t: Ty, out: &mut Vec<FoundMethod>| {
            for ext in tcx.extends() {
                let Some(args) = tcx.match_extend(ext, t) else {
                    continue;
                };
                let named = |m: &&DefId| tcx.def(**m).name() == Some(name);
                out.extend(ext.members.iter().filter(named).map(|&def| FoundMethod {
                    def,
                    owner: ext.def,
                    args,
                }));
            }
        };
        on(ty, &mut out);
        if let TyKind::Array(e) | TyKind::Fixed(e, _) = tcx.kind(ty) {
            on(tcx.mk_slice(e), &mut out);
        }
        out
    }

    /// The method `name` of `ty` itself, not inherited, which takes `this`.
    pub fn own_method(&self, ty: Ty, name: &str) -> Option<FnRef> {
        let tcx = self.tcx;
        let owner = match tcx.kind(ty) {
            TyKind::Adt(adt, _) => Some(tcx.adt(adt).def),
            _ => None,
        };
        let found = self.members(ty, enrang_base::intern(name)).into_iter();
        let mut found = found.filter(|m| owner.is_none_or(|o| m.owner == o));
        found.find(|m| tcx.takes_this(m.def)).map(|m| FnRef {
            def: m.def,
            args: m.args,
        })
    }

    /// The method `name` of `ty`, own or inherited, that takes `this`.
    pub fn any_method(&self, ty: Ty, name: &str) -> Option<FnRef> {
        let found = self.members(ty, enrang_base::intern(name)).into_iter();
        let mut found = found.filter(|m| self.tcx.takes_this(m.def));
        found.next().map(|m| FnRef {
            def: m.def,
            args: m.args,
        })
    }

    /// The `clone` a type writes for itself; a subclass's object has none of its
    /// base's, which would copy the base's part.
    fn own_clone(&self, ty: Ty) -> Option<FnRef> {
        match self.is_copy(ty) {
            true => None,
            false => self.own_method(ty, "clone"),
        }
    }

    pub fn is_copy(&self, ty: Ty) -> bool {
        self.tcx.is_copy(ty, &ParamEnv::empty())
    }

    /// The module whose code the instance being made is.
    fn module_here(&self) -> Option<ModuleId> {
        self.owner_here()?.module(self.tcx)
    }

    // -----------------------------------------------------------------------------
    // Classes.

    /// `ty` and each class above it, at their arguments.
    pub fn chain(&self, ty: Ty) -> Vec<Ty> {
        let mut out = Vec::new();
        let mut at = Some(ty);
        while let Some(t) = at {
            let TyKind::Adt(adt, args) = self.tcx.kind(t) else {
                break;
            };
            if !self.tcx.adt(adt).is_class() {
                break;
            }
            out.push(t);
            at = self.base(adt, args);
        }
        out
    }

    fn base(&self, adt: enrang_hir::AdtId, args: TyList) -> Option<Ty> {
        let (base, args) = self.tcx.base_of(adt, args)?;
        Some(self.tcx.mk_adt(base, &self.tcx.list(args)))
    }

    /// The method an object of class `class` runs for `f`, declared by it or a
    /// class above: the most derived override.
    pub fn implementation(&self, class: Ty, f: FnRef) -> FnRef {
        let tcx = self.tcx;
        let (name, want) = (tcx.def(f.def).name(), self.wanted(f, class));
        let own = self.own_args(f);
        for t in self.chain(class) {
            let TyKind::Adt(adt, args) = tcx.kind(t) else {
                break;
            };
            for &def in &tcx.adt(adt).as_class().expect("a class").methods {
                if def == f.def {
                    return f;
                }
                let owner = tcx.adt(adt).def;
                if tcx.def(def).name() == name
                    && let Some(g) =
                        self.taking(FoundMethod { def, owner, args }, &own, &want, true)
                {
                    return g;
                }
            }
        }
        f
    }

    /// The class `def` is a member of, seen from its subclass `class`.
    pub fn declared_in(&self, class: Ty, def: DefId) -> Option<Ty> {
        let adt = self.tcx.adt_of(self.tcx.def(def).parent?)?;
        let is = |t: &Ty| matches!(self.tcx.kind(*t), TyKind::Adt(a, _) if a == adt);
        self.chain(class).into_iter().find(is)
    }

    /// Whether `def` is written with no body of its own: an `abstract` method.
    pub fn is_abstract(&self, def: DefId) -> bool {
        self.tcx.def(def).flags.is_abstract
    }

    /// The method `name` of the `@lang` class `item`, whatever its receiver.
    pub fn lang_method(&self, item: LangItem, name: &str) -> Res<DefId> {
        let tcx = self.tcx;
        let class = tcx.lang_adt(item).and_then(|a| tcx.adt(a).as_class());
        let named = |d: &&DefId| tcx.def(**d).name() == Some(enrang_base::intern(name));
        match class.and_then(|c| c.methods.iter().find(named)) {
            Some(&d) => Ok(d),
            None => internal(format!("the library has no `{item}.{name}`")),
        }
    }

    pub fn lang(&self, item: LangItem) -> Res<DefId> {
        match self.tcx.lang_opt(item) {
            Some(d) => Ok(d),
            None => internal(format!("the library has no `@lang(\"{item}\")`")),
        }
    }

    pub fn receiver(&self, def: DefId) -> Option<Receiver> {
        self.tcx.sig_opt(def)?.receiver
    }

    /// The field `name` of the `@lang` class `item`.
    pub fn lang_field(&self, item: LangItem, name: &str) -> Res<usize> {
        let class = self.tcx.lang_adt(item);
        let class = class.and_then(|a| self.tcx.adt(a).as_class());
        match class.and_then(|c| c.field_named(enrang_base::intern(name))) {
            Some((f, _)) => Ok(f.index()),
            None => internal(format!("the library has no `{item}.{name}`")),
        }
    }
}
