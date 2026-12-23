//! Module interface files (ARCHITECTURE 6.8): what a module is shared as, without its
//! source. The file holds the module's declarations, its contracts and its compiled
//! code, and no line of its source.
//!
//! **Writing.** `check` in a project writes one per user module that another could
//! import, once every phase passed, at `out/interfaces/<module path>.eni` under the
//! project's root. Its text depends on nothing but the program: not on where the
//! checkout is, nor on where the module is in it, since the file names its imports as
//! the module does (`"./lib"`). To share a module, put its file where its source would
//! be: `lib.eni` for `lib.en`.
//!
//! **Reading.** An import finds `lib.en` first, so a module that has its source is
//! always compiled from it, and `lib.eni` otherwise. No file is trusted. Its declarations
//! go through phase 2 as any module's do, and its code through the verifier, the checks
//! of [`enrang_mir::check_stored`] and all of phase 3. What is wrong is told apart by
//! what it was compiled against, which its header records:
//!
//! - **EN0315**, out of date: another compiler, format or target, contents that are not
//!   what they were, or an import that declares something else now, when that matters
//!   to this module.
//! - When only the contracts of an import changed, the module is checked against the
//!   new ones, and an error is reported as in any module, at its place in the source.
//! - **EN0316**: nothing changed, and yet the code does not pass, or is not what this
//!   compiler makes of it. Someone changed the file.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

use enrang_base::{FileId, SourceMap, Span};
use enrang_diag::{DiagCtx, Diagnostic, Severity};
use enrang_hir::{
    BodyOwner as Parent, CheckedProgram, DefId, Imported, ItemPath, ModuleId, ModulePath, Named,
    Perm, Tcx, quote,
};
use enrang_mir::{Bodies, Body, BodyOwner};
use enrang_sema::{
    InterfaceText, LoadedModule, LoadedProgram, StoredError, StoredUse, is_of_file, missing_import,
    stale_interface, wrong_interface,
};
use enrang_syntax::{FieldDefaults, print_declarations};
use enrang_target::TargetSpec;

mod format;
mod places;
mod uses;

use format::hex;
pub use format::{FORMAT, FileText, Import, Name, Use};

/// Where a project's interface files go, under its root.
pub const DIR: &str = "out/interfaces";

/// FNV-1a 64 of `text`, the compiler's own hash (ARCHITECTURE 1).
pub fn stable_hash(text: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.bytes() {
        h ^= u64::from(byte);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// This compiler, its library with it, whose items an interface file names freely.
pub fn compiler() -> &'static str {
    static NAME: OnceLock<String> = OnceLock::new();
    NAME.get_or_init(|| {
        let modules = enrang_rtlib::all_modules().iter();
        let hashes: Vec<String> = modules
            .map(|(key, text)| format!("{key} {}\n", hex(stable_hash(text))))
            .collect();
        let library = hex(stable_hash(&hashes.concat()));
        format!("enrang {} {library}", env!("CARGO_PKG_VERSION"))
    })
}

/// The target a file is for: a VM row runs what was checked for its native twin.
fn target_name(target: &TargetSpec) -> &str {
    match &*target.name {
        "vm64" => "x86_64-linux",
        "vm32" => "i386-linux",
        name => name,
    }
}

/// The file of `module` under the project root, or `None` for a module path that
/// would leave `out/interfaces/`: such a module gets no file.
pub fn file_of(root: &Path, module: ModulePath) -> Option<PathBuf> {
    let rel = Path::new(module.as_str().trim_start_matches("./"));
    let plain = rel.components().all(|c| matches!(c, Component::Normal(_)));
    (plain && rel.file_name().is_some()).then(|| {
        let file = format!("{}.eni", rel.display());
        root.join(DIR).join(file)
    })
}

/// Writes `text` as the interface file `file`.
pub fn write(file: &Path, text: &str) -> std::io::Result<()> {
    if let Some(dir) = file.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(file, text)
}

/// Fills in the `compiler ...` and `content ...` lines of the interface files in `dir`: a
/// fixture and a page of `enrang explain` hold a file that was changed, and what it is
/// changed from is a file of the compiler that runs them.
pub fn seal_files(dir: &Path) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.extension().is_none_or(|e| e != "eni") {
            continue;
        }
        let text = fs::read_to_string(&path)?;
        let named = text.replacen("compiler ...\n", &format!("compiler {}\n", compiler()), 1);
        if let Some((head, rest)) = named.split_once("content ...\n") {
            let content = hex(stable_hash(&format!("{head}{rest}")));
            fs::write(&path, format!("{head}content {content}\n{rest}"))?;
        }
    }
    Ok(())
}

/// What the loader needs of the file `text`, or why this compiler can't use it for
/// `target` (EN0315).
pub fn read(text: &str, target: &TargetSpec) -> Result<InterfaceText, String> {
    let (file, at) = FileText::parse(text)?;
    if file.compiler != compiler() {
        return Err(format!(
            "it was made by another compiler, `{}`, and this one is `{}`",
            file.compiler,
            compiler()
        ));
    }
    let target = target_name(target);
    if file.target != target {
        return Err(format!(
            "it was made for the target `{}`, and this program is for `{target}`",
            file.target
        ));
    }
    Ok(InterfaceText {
        declarations: format!("{}{}", "\n".repeat(at), file.declarations),
        // A place that is none is found again once there is code to give it to.
        places: places::blank(&file.places).unwrap_or_default(),
    })
}

/// What a module's file says of the modules around it, known once it is loaded.
#[derive(Clone)]
struct Known {
    /// Its declarations, as its file holds them.
    declarations: String,
    /// A hash of what it declares, with what its imports declare.
    declared: u64,
    /// The user modules it depends on.
    imports: Vec<ModulePath>,
    /// The file its code's places are in.
    places: FileId,
    /// Whether another module could import it.
    importable: bool,
}

/// A module read from its interface file.
#[derive(Clone)]
struct StoredModule {
    /// The file, as messages name it.
    shown: String,
    /// The first import of it.
    at: Span,
    /// The file of its declarations; its code's places are in [`Known::places`].
    source: FileId,
    text: String,
    file: FileText,
    bodies: Bodies,
    /// What its code does that no checked code does.
    broken: Option<String>,
}

/// The interface files of one compile: those it reads, and what it needs to write one
/// for each user module. Empty when it does neither.
#[derive(Clone, Default)]
pub struct Store {
    target: String,
    modules: BTreeMap<ModulePath, Known>,
    stored: BTreeMap<ModulePath, StoredModule>,
    /// A hash of each module's declarations and contracts, once phase 3 has them.
    api: BTreeMap<ModulePath, u64>,
}

impl Store {
    /// The store of a loaded program, which needs one when `writes` or when a module of
    /// it has no source.
    pub fn new(
        loaded: &LoadedProgram,
        map: &SourceMap,
        target: &TargetSpec,
        writes: bool,
    ) -> Store {
        let mut store = Store {
            target: target_name(target).to_owned(),
            ..Store::default()
        };
        if !writes && loaded.modules.iter().all(|m| m.stored.is_none()) {
            return store;
        }
        for index in 0..loaded.modules.len() {
            store.know(loaded, index, &mut BTreeSet::new());
            let module = &loaded.modules[index];
            if let Some(stored) = &module.stored {
                let (file, _) = FileText::parse(&stored.text).expect("the loader read it");
                let stored = StoredModule {
                    shown: map.file(module.file).path.display().to_string(),
                    at: loaded.imported_at(index).unwrap_or(Span::DUMMY),
                    source: module.file,
                    text: stored.text.to_string(),
                    file,
                    bodies: Bodies::new(),
                    broken: None,
                };
                store.stored.insert(module.path, stored);
            }
        }
        store
    }

    /// Fills in what is known of the user module `index` and of all it depends on, and
    /// returns the hash of what it declares. `above` are the modules being filled in,
    /// so an import cycle, which phase 2 reports, ends.
    fn know(&mut self, loaded: &LoadedProgram, index: usize, above: &mut BTreeSet<usize>) -> u64 {
        let module = &loaded.modules[index];
        if module.library {
            return 0;
        }
        if let Some(known) = self.modules.get(&module.path) {
            return known.declared;
        }
        if !above.insert(index) {
            return 0;
        }
        let depends = loaded.depends_on(index).into_iter();
        let depends: Vec<usize> = depends.filter(|&m| !loaded.modules[m].library).collect();
        let mut key = print_declarations(&module.ast, FieldDefaults::LeftOut);
        for &m in &depends {
            key.push_str(&hex(self.know(loaded, m, above)));
            key.push('\n');
        }
        above.remove(&index);
        let declared = stable_hash(&key);
        let known = Known {
            declarations: print_declarations(&module.ast, FieldDefaults::Written),
            declared,
            imports: depends.iter().map(|&m| loaded.modules[m].path).collect(),
            places: module.stored.as_ref().map_or(module.file, |s| s.places),
            importable: !module.folder && module.ast.stmts.is_empty(),
        };
        self.modules.insert(module.path, known);
        declared
    }

    /// Reads the code of a stored module against the declarations `tcx` has, for the
    /// rules of phase 2 ([`enrang_sema::StoredCode`]).
    pub fn code(
        &mut self,
        tcx: &mut Tcx,
        loaded: &LoadedModule,
        module: ModuleId,
    ) -> Result<Vec<StoredUse>, String> {
        let stored = self.stored.get_mut(&loaded.path).expect("a stored module");
        let places = self.modules[&loaded.path].places;
        match code(tcx, module, &stored.file, places) {
            Ok((bodies, uses)) => {
                stored.bodies = bodies;
                Ok(uses)
            }
            Err(why) => {
                stored.broken = Some(why.clone());
                Err(why)
            }
        }
    }

    /// Reports each stored module that phase 2 or the reading of its code found wrong,
    /// or that uses an item another module no longer declares as it did. Nothing more
    /// when a file could not be read: what the others lack may be in it.
    pub fn report(
        &self,
        tcx: &Tcx,
        program: &CheckedProgram,
        errors: &[StoredError],
        loaded: &LoadedProgram,
        dcx: &mut DiagCtx,
    ) {
        if dcx.any(is_of_file) {
            return;
        }
        for (path, stored) in &self.stored {
            let error = errors
                .iter()
                .find(|e| loaded.modules[e.module].path == *path);
            let changed = self.changed_name(tcx, program, *path, &stored.file);
            // A name that stands for something else may be why a module is not here.
            if changed.is_none()
                && let Some(missing) = self.missing_import(*path, &stored.file)
            {
                dcx.emit(missing_import(&stored.shown, stored.at, missing));
                continue;
            }
            let changed = changed.or_else(|| self.changed_use(tcx, *path, &stored.file));
            let diag = match (changed, error) {
                (Some(why), _) => stale_interface(&stored.shown, stored.at, &why),
                (None, Some(e)) => match (self.changed_import(*path, &stored.file), &stored.broken)
                {
                    (Some(import), _) => {
                        let why = format!("it does not fit {import}, which has changed: {}", e.why);
                        stale_interface(&stored.shown, stored.at, &why)
                    }
                    (None, Some(what)) => wrong_interface(&stored.shown, stored.at, what),
                    (None, None) => {
                        let what = format!("breaks a rule of the language: {}", e.why);
                        wrong_interface(&stored.shown, stored.at, &what)
                    }
                },
                (None, None) => continue,
            };
            dcx.emit(diag);
        }
    }

    /// The first module that `path` was compiled against and that this program lacks: one
    /// it imports, or one it uses an item of, in a folder it imports. As `path` names it.
    fn missing_import<'f>(&self, path: ModulePath, file: &'f FileText) -> Option<&'f str> {
        let here = self.seen_from(path);
        let imports = file.imports.iter().map(|i| i.name.as_str());
        let named = (file.names.iter()).filter_map(|n| n.module());
        let used = (file.uses.iter()).filter_map(|u| Some(module_of(&u.item)?.0));
        let mut needed = imports.chain(named).chain(used);
        let missing = needed.find(|name| !here.contains(*name))?;
        Some(missing.trim_matches('"'))
    }

    /// Every module here, as `path` names it.
    fn seen_from(&self, path: ModulePath) -> BTreeSet<String> {
        (self.modules.keys())
            .map(|m| quote(&m.seen_from(path)))
            .collect()
    }

    /// The first name of a module here that `path` was compiled with and that stands for
    /// something else now.
    fn changed_name(
        &self,
        tcx: &Tcx,
        program: &CheckedProgram,
        path: ModulePath,
        file: &FileText,
    ) -> Option<String> {
        let (module, _) = tcx.modules().find(|(_, m)| m.path == path)?;
        let now = names(tcx, &program.imported[&module], path);
        let here = self.seen_from(path);
        let was = file.names.iter().find(|was| {
            let of = module_of(&was.name).map(|(module, _)| module);
            of.is_some_and(|m| here.contains(m))
                && match now.get(&was.name) {
                    Some(to) => *to != was.to,
                    // The module it stood for is not here.
                    None => was.module().is_none_or(|m| here.contains(m)),
                }
        })?;
        Some(format!(
            "it uses {}, which has changed",
            item_name(&was.name)
        ))
    }

    /// The first name in another module that `path`'s code relies on and that is not of
    /// what it was compiled against.
    fn changed_use(&self, tcx: &Tcx, path: ModulePath, file: &FileText) -> Option<String> {
        let mut items: BTreeMap<String, Vec<DefId>> = BTreeMap::new();
        for (d, data) in tcx.defs() {
            let user = !tcx.module(data.module).library && data.path.module != path;
            if user && !data.path.segments.is_empty() && !data.test_part {
                let name = enrang_mir::stored_name(tcx, &data.path, path);
                items.entry(name).or_default().push(d);
            }
        }
        file.uses.iter().find_map(|used| {
            let defs = items.get(&used.item).map_or(&[][..], |defs| defs);
            if stable_hash(&enrang_mir::print_used(tcx, defs)) == used.hash {
                return None;
            }
            let how = if defs.is_empty() {
                "is gone"
            } else {
                "has changed"
            };
            Some(format!("it uses {}, which {how}", item_name(&used.item)))
        })
    }

    /// The first direct import of `path` that does not declare what it did.
    fn changed_import(&self, path: ModulePath, file: &FileText) -> Option<String> {
        self.moved(path, file, |import, now| {
            self.modules.get(&now).map(|k| k.declared) != Some(import.declarations)
        })
    }

    /// The first direct import of `path` whose declarations or contracts changed.
    fn changed_api(&self, path: ModulePath, file: &FileText) -> Option<String> {
        self.moved(path, file, |import, now| {
            self.api.get(&now) != Some(&import.api)
        })
    }

    fn moved(
        &self,
        path: ModulePath,
        file: &FileText,
        differs: impl Fn(&Import, ModulePath) -> bool,
    ) -> Option<String> {
        let imports = self.modules[&path].imports.iter();
        imports
            .map(|&now| (now, now.seen_from(path)))
            .find(|(now, name)| {
                let name = quote(name);
                let was = file.imports.iter().find(|i| i.name == name);
                was.is_none_or(|import| differs(import, *now))
            })
            .map(|(_, name)| format!("`{name}`"))
    }

    /// The bodies read for `module`, none when it has its source.
    pub(crate) fn take_bodies(&mut self, module: ModulePath) -> Bodies {
        let stored = self.stored.get_mut(&module);
        stored.map_or_else(Bodies::new, |s| std::mem::take(&mut s.bodies))
    }

    /// Names the interface file in each error of a module that has no source.
    pub fn name_files(&self, map: &SourceMap, dcx: &mut DiagCtx) {
        for (path, stored) in &self.stored {
            let files = [stored.source, self.modules[path].places];
            let found = dcx.extract(|d| {
                let span = d.primary.span;
                !span.is_dummy() && files.contains(&map.file_of(span.lo).id)
            });
            for d in found {
                let note = format!("`{}`: this module has no source", stored.shown);
                dcx.emit(d.note(note));
            }
        }
    }

    /// Keeps a hash of `module`'s contracts, which phase 3 has just inferred, and
    /// settles what phase 3 found in it when it has no source: in a file whose imports
    /// are what they were, anything is EN0316, since the module passed when it was
    /// written; otherwise an error is the module's own. False for a file that is wrong.
    pub(crate) fn settle(
        &mut self,
        tcx: &Tcx,
        program: &CheckedProgram,
        module: ModuleId,
        bodies: &Bodies,
        dcx: &mut DiagCtx,
    ) -> bool {
        let path = tcx.module(module).path;
        let Some(known) = self.modules.get(&path) else {
            return true;
        };
        let contracts = contracts(tcx, module);
        let mut key = format!("{}\n{contracts}", hex(known.declared));
        for import in &known.imports {
            key.push_str(&hex(self.api.get(import).copied().unwrap_or_default()));
            key.push('\n');
        }
        self.api.insert(path, stable_hash(&key));
        let Some(stored) = self.stored.get(&path) else {
            return true;
        };
        let files = [stored.source, known.places];
        let found = dcx.extract(|d| {
            let span = d.primary.span;
            !span.is_dummy() && files.contains(&tcx.map().file_of(span.lo).id)
        });
        let mut errors = found.into_iter().filter(|d| d.severity == Severity::Error);
        if let Some(import) = self.changed_api(path, &stored.file) {
            for d in errors {
                dcx.emit(rechecked(d, &stored.shown, &import));
            }
            return true;
        }
        let what = match errors.next() {
            Some(d) => Some(format!(
                "holds code that does not pass its checks: {}",
                d.message
            )),
            None => {
                contract_differs(tcx, module, &stored.file.contracts, &contracts).or_else(|| {
                    let same = self.text(tcx, program, module, bodies.values());
                    let same = same.as_ref() == Some(&stored.text);
                    (!same).then(|| "is not what this compiler writes for what it holds".to_owned())
                })
            }
        };
        if let Some(what) = &what {
            dcx.emit(wrong_interface(&stored.shown, stored.at, what));
        }
        what.is_none()
    }

    /// The interface file of `module`, whose phase 3 passed; `None` for a module nothing
    /// can import.
    pub fn text<'b>(
        &self,
        tcx: &Tcx,
        program: &CheckedProgram,
        module: ModuleId,
        bodies: impl Iterator<Item = &'b Body>,
    ) -> Option<String> {
        let path = tcx.module(module).path;
        let known = self.modules.get(&path).filter(|k| k.importable)?;
        let mut code: Vec<((String, u32), &Body)> = bodies
            .filter_map(|b| Some((order(tcx, module, b.owner)?, b)))
            .collect();
        code.sort_by(|a, b| a.0.cmp(&b.0));
        let code: Vec<&Body> = code.into_iter().map(|(_, b)| b).collect();
        let imports = known.imports.iter().map(|import| Import {
            name: quote(&import.seen_from(path)),
            declarations: self.modules[import].declared,
            api: self.api.get(import).copied().unwrap_or_default(),
        });
        let mut imports: Vec<Import> = imports.collect();
        imports.sort_by(|a, b| a.name.cmp(&b.name));
        let bound = &program.imported[&module];
        let reached = enrang_mir::reached_items(tcx, module, &code, &bound.items);
        let uses = enrang_mir::used_names(tcx, module, &reached).into_iter();
        let file = FileText {
            compiler: compiler().to_owned(),
            target: self.target.clone(),
            imports,
            names: names(tcx, &used_names(tcx, bound, &reached), path)
                .into_iter()
                .map(|(name, to)| Name { name, to })
                .collect(),
            uses: uses
                .map(|(item, defs)| Use {
                    item,
                    hash: stable_hash(&enrang_mir::print_used(tcx, &defs)),
                })
                .collect(),
            declarations: known.declarations.clone(),
            contracts: contracts(tcx, module),
            bodies: (code.iter())
                .map(|b| enrang_mir::print_stored_body(tcx, b))
                .collect(),
            places: (code.iter())
                .map(|b| places::line(tcx.map(), known.places, b))
                .collect(),
        };
        Some(file.render())
    }
}

/// The names of `bound` that lead to something in `used`.
fn used_names(tcx: &Tcx, bound: &Imported, used: &BTreeSet<DefId>) -> Imported {
    // The modules whose names lead there, until there are no more.
    let mut modules: BTreeSet<ModuleId> = used.iter().map(|&d| tcx.def(d).module).collect();
    loop {
        let leads = |to: &Named| match to {
            Named::Items(defs) => defs.iter().any(|d| used.contains(d)),
            Named::Module(m) => modules.contains(m),
        };
        let names = bound.names.iter().filter(|(_, to)| leads(to));
        let names: BTreeMap<_, _> = names.map(|(name, to)| (*name, to.clone())).collect();
        let before = modules.len();
        modules.extend(names.keys().map(|(module, _)| *module));
        if modules.len() == before {
            return Imported {
                names,
                ..Imported::default()
            };
        }
    }
}

/// Each name of `bound` as an interface file of `from` writes it, and what it stands
/// for.
fn names(tcx: &Tcx, bound: &Imported, from: ModulePath) -> BTreeMap<String, String> {
    let item = |path: &ItemPath| enrang_mir::stored_name(tcx, path, from);
    let names = bound.names.iter().map(|((module, name), to)| {
        let to = match to {
            Named::Items(defs) => item(&tcx.def(defs[0]).path),
            Named::Module(m) => quote(&tcx.module(*m).path.seen_from(from)),
        };
        (item(&ItemPath::item(tcx.module(*module).path, *name)), to)
    });
    names.collect()
}

/// Where a body stands in the file: by its function's name, its arrows after it. `None`
/// for a body no importer's build needs: a constant's arrows, and all of a test part.
fn order(tcx: &Tcx, module: ModuleId, owner: BodyOwner) -> Option<(String, u32)> {
    let (d, arrow) = match owner {
        BodyOwner::Fn(d) => (d, 0),
        BodyOwner::Arrow(Parent::Fn(d), a) => (d, a.0 + 1),
        _ => return None,
    };
    let data = tcx.def(d);
    (data.module == module && !data.test_part)
        .then(|| (enrang_mir::stored_path(tcx, d, data.path.module), arrow))
}

/// The `[contracts]` section of `module`, whose contracts were inferred.
fn contracts(tcx: &Tcx, module: ModuleId) -> String {
    let own = (tcx.defs()).filter(|(_, d)| d.module == module && !d.test_part);
    let mut lines: Vec<String> = own
        .filter_map(|(d, _)| enrang_mir::print_contract(tcx, d))
        .map(|line| line + "\n")
        .collect();
    lines.sort();
    lines.concat()
}

/// The code of the module `module` in `file`, checked, and what it does with types.
fn code(
    tcx: &mut Tcx,
    module: ModuleId,
    file: &FileText,
    places: FileId,
) -> Result<(Bodies, Vec<StoredUse>), String> {
    let path = tcx.module(module).path;
    let start = enrang_base::BytePos(0);
    let list = enrang_mir::parse_stored_bodies(tcx, path, &file.bodies, start);
    let mut list = list.map_err(|e| format!("holds code that can't be read: {}", e.message))?;
    places::set(&mut list, &file.places, tcx.map().file(places))?;
    let mut bodies = Bodies::new();
    for body in list {
        let owner = body.owner;
        let known = matches!(owner, BodyOwner::Fn(d) | BodyOwner::Arrow(Parent::Fn(d), _)
            if order(tcx, module, owner).is_some() && tcx.def(d).flags.has_body);
        if !known || bodies.insert(owner, body).is_some() {
            return Err(format!("holds other code for {}", shown_owner(tcx, owner)));
        }
    }
    for (d, data) in tcx.defs() {
        let own = data.module == module && !data.test_part;
        let coded = own && data.flags.has_body && data.kind.has_sig();
        if coded && !bodies.contains_key(&BodyOwner::Fn(d)) {
            return Err(format!(
                "holds no code for {}",
                enrang_mir::shown_name(tcx, d)
            ));
        }
    }
    let mut uses = Vec::new();
    for body in bodies.values() {
        if let Err(what) = enrang_mir::check_stored(tcx, body, &bodies) {
            // `..., which it can't see, in ...`: a clause ends with its comma.
            let comma = if what.contains(", ") { "," } else { "" };
            let name = shown_owner(tcx, body.owner);
            return Err(format!("{what}{comma} in {name}"));
        }
        if enrang_borrowck::unset_temporary(tcx, body) {
            let name = shown_owner(tcx, body.owner);
            return Err(format!("uses a value before there is one in {name}"));
        }
        uses.extend(uses::of_body(tcx, body));
    }
    Ok((bodies, uses))
}

/// The function a stored body is, or is an arrow of, as messages name it.
fn shown_owner(tcx: &Tcx, owner: BodyOwner) -> String {
    match owner.source(tcx) {
        Some(Parent::Fn(d)) => enrang_mir::shown_name(tcx, d),
        _ => "no function".to_owned(),
    }
}

/// `"./lib"` and `grow`, for `"./lib"::grow`.
fn module_of(item: &str) -> Option<(&str, &str)> {
    let end = item.find("\"::")? + 1;
    Some((&item[..end], &item[end + 2..]))
}

/// `grow` of `./lib`, for `"./lib"::grow`.
fn item_name(item: &str) -> String {
    let (module, name) = module_of(item).unwrap_or(("", item));
    let name = name.split('@').next().unwrap_or(name).replace("::", ".");
    let module = module.trim_matches('"');
    match name.strip_suffix(".#ctor") {
        Some(class) => format!("the constructor of `{class}` of `{module}`"),
        None => format!("`{name}` of `{module}`"),
    }
}

/// Phase 3's error `d` in a module with no source, whose import `import` changed: with
/// no advice on an edit nobody can make.
fn rechecked(mut d: Diagnostic, shown: &str, import: &str) -> Diagnostic {
    d.helps.clear();
    let import = import.trim_matches('`');
    let import = import.rsplit('/').next().unwrap_or(import);
    d.note(format!(
        "`{shown}`: this module has no source; it was rechecked against the new `{import}`"
    ))
}

/// The first contract the file states that is not the one its code has.
fn contract_differs(tcx: &Tcx, module: ModuleId, stated: &str, found: &str) -> Option<String> {
    if stated == found {
        return None;
    }
    let of = |text: &str| -> BTreeMap<String, String> {
        let lines = text.lines().map(|line| {
            let (item, contract) = line.split_once(' ').unwrap_or((line, ""));
            (item.to_owned(), contract.to_owned())
        });
        lines.collect()
    };
    let (stated, found) = (of(stated), of(found));
    let names = stated.keys().chain(found.keys());
    let mut names = names.filter(|n| stated.get(*n) != found.get(*n));
    let item = names.next()?;
    let path = tcx.module(module).path;
    let name = item.trim_start_matches("::").replace("::", ".");
    let def = (tcx.defs())
        .find(|(d, data)| data.module == module && enrang_mir::stored_path(tcx, *d, path) == *item);
    // The parameter it says is only read, and which the code writes through.
    let written = def.and_then(|(d, _)| {
        let contract = tcx.contract_memo(d)?;
        let perms = stated
            .get(item)?
            .strip_prefix("perms(")?
            .split(')')
            .next()?;
        let at = perms.split(", ").zip(&contract.perms);
        let at = at
            .enumerate()
            .find(|(_, (said, is))| *said == "read" && **is == Perm::Write)?
            .0;
        let this = usize::from(tcx.takes_this(d));
        Some(match at.checked_sub(this) {
            None => "this".to_owned(),
            Some(i) => tcx.sig(d).params.get(i)?.name.to_string(),
        })
    });
    Some(match written {
        Some(param) => format!("says `{name}` only reads `{param}`, but its code changes it"),
        None => format!("says of `{name}` what its code does not do"),
    })
}
