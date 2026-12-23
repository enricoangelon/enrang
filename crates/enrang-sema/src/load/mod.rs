//! The module loader (plan d.2; A:884, SPEC 4.12): phase 1 of a program.
//!
//! Order, for determinism (ARCHITECTURE 1): the entry, then its `.test.en` part
//! (but in `ParseMode::Build`), then a breadth-first walk of import declarations in source
//! order, each module loaded once; then every module of `core`, `alloc` and
//! `os/<layer>` in key order (plan choice: the whole library of the target's layers
//! is loaded on every run), and whatever their imports reach. Module indices follow
//! load order, and nothing in output depends on them.
//!
//! User files are added to the source map as `FileOrigin::User` under their
//! normalised path relative to the input's directory (`src/util.en`, never
//! `./src/util.en`), and a user module's path is that path, spelled `./core/x` when
//! it reads as a library key (`paths.rs`); library files as
//! `FileOrigin::Library` under `lib/<key>.en`, which is how the parser knows a
//! library module (SPEC 3.1). An import that names nothing is EN0305 at its path,
//! recorded here and reported at the start of phase 2.
//!
//! SPEC 4.12's binding rule reaches child modules: `import { serial, vga } from
//! "./drivers"` names the modules `drivers/serial.en` and `drivers/vga.en`, and
//! `import { x } from "./p"` names the child module `p/x` when `p` declares no `x`;
//! the loader loads each such child when the import is walked (an import's
//! [`ImportEdge::children`]). `import * as d from "./drivers"` binds a namespace for
//! the folder itself: the loader gives the folder a module of its own with no text
//! ([`LoadedModule::folder`], an empty file in the source map, plan choice, since a
//! namespace is a `ModuleId`), and loads every child module and sub-folder of it, so
//! `d.serial` resolves. The cycle check, EN0312 and the topological order are
//! `graph.rs`'s.

pub(crate) mod graph;
pub(crate) mod paths;
mod source;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_base::{FileId, FileOrigin, SourceMap, Span, Symbol};
use enrang_diag::{Code, DiagCtx, Diagnostic, Help};
use enrang_hir::ModulePath;
use enrang_syntax::{NodeIdGen, ParseMode, ast, expect_calls, parse_file, report_invalid_utf8};
use enrang_target::TargetSpec;

use crate::{LoadError, ProgramInput};
use paths::Spec;
use source::{Child, ModuleFile, SourceProvider, UserText};

/// What a test file imports in TypeScript for `test` and `expect`.
const RUNNERS: &[&str] = &["vitest", "@jest/globals", "bun:test", "node:test"];

/// A loaded program: its modules in load order, the entry first.
#[derive(Debug)]
pub struct LoadedProgram {
    pub modules: Vec<LoadedModule>,
    /// The index of the entry module (always 0).
    pub entry: usize,
    pub mode: ParseMode,
    /// The OS layer's library folder (`os/linux_x64`).
    pub os_folder: &'static str,
    /// What loading found for phase 2 to report (EN0305).
    pub(crate) pending: Vec<Diagnostic>,
    /// The load index of each module path.
    pub(crate) by_path: BTreeMap<ModulePath, usize>,
    /// The child module `p/x` of each parent module path `p` the loader reached,
    /// by name, as the loader spelled it (`x` for the input directory `.`, and a
    /// path that re-enters the input directory spelled from inside it).
    pub(crate) children: BTreeMap<(ModulePath, String), usize>,
}

impl LoadedProgram {
    /// The load index of the module at `path` (`src/util`, `core/mem`), if loaded.
    pub fn index_of(&self, path: &str) -> Option<usize> {
        self.by_path.get(&ModulePath::new(path)).copied()
    }

    /// The loaded modules and folders in the folder at `path`, by name.
    pub(crate) fn inside(&self, path: ModulePath) -> impl Iterator<Item = (&str, usize)> {
        let all = self.children.range((path, String::new())..);
        all.take_while(move |((parent, _), _)| *parent == path)
            .map(|((_, name), &m)| (name.as_str(), m))
    }

    /// The modules that module `index` depends on, by path: what its own imports lead
    /// to, or what the folder holds.
    pub fn depends_on(&self, index: usize) -> Vec<usize> {
        let module = &self.modules[index];
        let mut out: Vec<usize> = match module.folder {
            true => self.inside(module.path).map(|(_, m)| m).collect(),
            false => module.imports.iter().flat_map(graph::reached).collect(),
        };
        out.sort_by_key(|&m| self.modules[m].path);
        out.dedup();
        out
    }

    /// The path of the first import that leads to module `index`, by itself or through
    /// a folder that holds it, in load order; `None` for the entry.
    pub fn imported_at(&self, index: usize) -> Option<Span> {
        let mut reached = vec![index];
        while let Some(at) = reached.pop() {
            for module in &self.modules {
                let part = module.test_part.iter().map(|p| (&p.ast, &p.imports));
                let own = std::iter::once((&module.ast, &module.imports));
                for (file, edges) in own.chain(part) {
                    let mut imports = file.imports.iter().zip(edges);
                    let import = imports.find(|(_, e)| graph::reached(e).contains(&at));
                    if let Some((import, _)) = import {
                        return Some(import.path.span);
                    }
                }
            }
            let folders = (0..self.modules.len()).filter(|&f| self.modules[f].folder);
            reached.extend(folders.filter(|&f| self.depends_on(f).contains(&at)));
        }
        None
    }

    /// The loaded child module `parent/name` (SPEC 4.12), built the one way the
    /// loader builds it, so the input directory `.` and a path re-entering it name
    /// the same module whichever way the entry was spelled (plan d.2, G31).
    pub(crate) fn child_of(&self, parent: ModulePath, name: &str) -> Option<usize> {
        if let Some(&index) = self.children.get(&(parent, name.to_owned())) {
            return Some(index);
        }
        if parent.is_library() {
            return self.index_of(&format!("{parent}/{name}"));
        }
        let rel = match paths::user_rel(parent) {
            "." => name.to_owned(),
            rel => format!("{rel}/{name}"),
        };
        self.by_path.get(&paths::user_module(&rel)).copied()
    }
}

/// One module: its own file, and, as [`ParseMode`] says, its `.test.en` part.
#[derive(Debug)]
pub struct LoadedModule {
    pub path: ModulePath,
    pub library: bool,
    pub file: FileId,
    pub ast: ast::File,
    /// One per `ast.imports` entry.
    pub imports: Vec<ImportEdge>,
    pub test_part: Option<LoadedPart>,
    /// A folder imported as a namespace: no text of its own, and its members are
    /// its child modules (SPEC 4.12).
    pub folder: bool,
    /// Set for a module read from its interface file, which has no source: `ast` is
    /// its declarations alone, a function's body among them empty, and `file` that
    /// file.
    pub stored: Option<Stored>,
}

/// What is kept of the interface file of a module with no source.
#[derive(Clone, Debug)]
pub struct Stored {
    /// The whole text.
    pub text: Arc<str>,
    /// The file the places of the stored code are in: the module's own, `x.en`,
    /// blank.
    pub places: FileId,
}

/// A module's `.test.en` part, a unit above it (A:884).
#[derive(Debug)]
pub struct LoadedPart {
    pub file: FileId,
    pub ast: ast::File,
    /// One per `ast.imports` entry; not counted for EN0304.
    pub imports: Vec<ImportEdge>,
}

/// Where one import declaration leads; `target` is `None` when its path names
/// nothing (EN0305).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportEdge {
    pub target: Option<ImportTarget>,
    /// The child modules its names reach (`p/x`, SPEC 4.12), by load index, in the
    /// order the names are written.
    pub children: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportTarget {
    /// A module, by load index: a file, or a folder imported as a namespace.
    Module(usize),
    /// A folder whose files are child modules (SPEC 4.12), named by `{ x }`: the
    /// module path a user folder would have (`src/drivers`, `./core`), or its library
    /// key (`core`, `os/linux_x64`), so `{folder}/{x}` is its child's module path.
    Folder(String),
}

/// A user file that is there and could not be read.
struct Unread {
    path: PathBuf,
    error: std::io::Error,
}

/// What one import declaration asks for, copied out of the tree.
struct ImportAsk {
    spec: Arc<str>,
    span: Span,
    /// `None` for `* as n`; the names of `{ ... }` otherwise.
    names: Option<Vec<Symbol>>,
}

struct Loader<'i, 'm> {
    provider: SourceProvider<'i>,
    map: &'m mut SourceMap,
    ids: &'m mut NodeIdGen,
    dcx: &'m mut DiagCtx,
    mode: ParseMode,
    target: &'i TargetSpec,
    os_folder: &'static str,
    modules: Vec<LoadedModule>,
    by_path: BTreeMap<ModulePath, usize>,
    children: BTreeMap<(ModulePath, String), usize>,
    pending: Vec<Diagnostic>,
    /// The user modules whose interface file can't be used, each reported once.
    unusable: BTreeSet<String>,
    /// The first imported file that could not be read, which stops the load.
    unread: Option<Unread>,
}

pub(crate) fn load(
    input: &ProgramInput,
    target: &TargetSpec,
    map: &mut SourceMap,
    ids: &mut NodeIdGen,
    dcx: &mut DiagCtx,
) -> Result<LoadedProgram, LoadError> {
    let mut loader = Loader {
        provider: SourceProvider::new(input),
        map,
        ids,
        dcx,
        mode: input.mode,
        target,
        os_folder: paths::os_folder(target.os),
        modules: Vec::new(),
        by_path: BTreeMap::new(),
        children: BTreeMap::new(),
        pending: Vec::new(),
        unusable: BTreeSet::new(),
        unread: None,
    };
    let entry = paths::normalize(&input.entry);
    if let Err(Unread { path, error }) = loader.load_entry(&entry) {
        // The entry by the path it was given with.
        let path = match path == entry {
            true => input.entry.clone(),
            false => path,
        };
        return Err(LoadError::Unreadable { path, error });
    }
    // A compile fixture of a library-only rule is a library module (G50).
    if input.library_entry
        && let Some(entry) = loader.modules.first_mut()
    {
        entry.library = true;
    }
    let mut next = 0;
    loop {
        while next < loader.modules.len() {
            loader.resolve_imports(next);
            next += 1;
        }
        if let Some(Unread { path, error }) = loader.unread {
            return Err(LoadError::Unreadable { path, error });
        }
        let missing: Vec<String> = loader
            .provider
            .lib_keys()
            .into_iter()
            .filter(|key| loader.in_layers(key))
            .filter(|key| !loader.by_path.contains_key(&ModulePath::new(key)))
            .collect();
        if missing.is_empty() {
            break;
        }
        for key in missing {
            loader.load_lib(&key);
        }
    }
    loader.dcx.finish_phase().map_err(LoadError::Aborted)?;
    Ok(LoadedProgram {
        modules: loader.modules,
        entry: 0,
        mode: input.mode,
        os_folder: loader.os_folder,
        pending: loader.pending,
        by_path: loader.by_path,
        children: loader.children,
    })
}

/// The name an item declares in its module's scope, if any.
pub(crate) fn item_name(item: &ast::Item) -> Option<ast::Ident> {
    match &item.kind {
        ast::ItemKind::Function(f) => Some(f.name),
        ast::ItemKind::Class(c) => Some(c.name),
        ast::ItemKind::Enum(e) => Some(e.name),
        ast::ItemKind::Interface(i) => Some(i.name),
        ast::ItemKind::TypeAlias(a) => Some(a.name),
        ast::ItemKind::TopConst(c) => Some(c.name),
        ast::ItemKind::UnsafeLet(u) => Some(u.name),
        ast::ItemKind::DeclareFn(d) => Some(d.name),
        ast::ItemKind::Extend(_)
        | ast::ItemKind::StaticAssert { .. }
        | ast::ItemKind::Describe(_)
        | ast::ItemKind::Test(_)
        | ast::ItemKind::CompileCase(_) => None,
    }
}

/// Whether `file` declares `name`: an item, a local function, or a name one of its
/// `public import`s re-exports.
fn declares(file: &ast::File, name: Symbol) -> bool {
    file.items
        .iter()
        .any(|i| item_name(i).is_some_and(|n| n.name == name))
        || file.stmts.iter().any(
            |s| matches!(&s.kind, ast::StmtKind::LocalFn { decl, .. } if decl.name.name == name),
        )
        || file.imports.iter().any(|i| {
            i.public
                && match &i.kind {
                    ast::ImportKind::Named(names) => {
                        names.iter().any(|n| n.alias.unwrap_or(n.name).name == name)
                    }
                    ast::ImportKind::Namespace(alias) => alias.name == name,
                }
        })
}

/// EN0315 at `at`, the path of an import: `file`, all there is of the module, can't
/// be used, because of `why`.
pub fn stale_interface(file: &str, at: Span, why: &str) -> Diagnostic {
    let source = file.strip_suffix('i').unwrap_or(file);
    Diagnostic::new(
        Code::EN0315,
        format!("`{file}` is out of date, and there is no `{source}` to make it again from"),
        at,
        "this module has only its interface file",
    )
    .note(why)
    .with_help(Help::text(format!(
        "get a `{file}` made for this program by `enrang check`, or the module's source"
    )))
}

/// EN0305 at `at`, the path of an import: `file`, all there is of the module, was made
/// against the module `missing`, and the program has none there.
pub fn missing_import(file: &str, at: Span, missing: &str) -> Diagnostic {
    Diagnostic::new(
        Code::EN0305,
        format!("import path not found: `{missing}`, which `{file}` needs"),
        at,
        "this module has only its interface file",
    )
    .with_help(Help::text(format!(
        "add that module too: its interface file `{missing}.eni`, or its source `{missing}.en`"
    )))
}

/// EN0316 at `at`, the path of an import: `file`, all there is of the module, does
/// `what`, which no file this compiler writes does.
pub fn wrong_interface(file: &str, at: Span, what: &str) -> Diagnostic {
    let source = file.strip_suffix('i').unwrap_or(file);
    Diagnostic::new(
        Code::EN0316,
        format!("the interface file of `{source}` {what}"),
        at,
        "this module has only its interface file",
    )
    .note("the file was not written by this compiler, or it was changed afterwards")
}

fn is_expect(name: ast::Ident) -> bool {
    name.name.as_str() == "expect"
}

/// Whether `file` declares an item `expect`, which its test part sees too.
fn declares_expect(file: &ast::File) -> bool {
    file.items.iter().filter_map(item_name).any(is_expect)
}

/// Whether `expect` names an item, a local function or an import in `file`.
fn has_expect(file: &ast::File) -> bool {
    let is = is_expect;
    declares_expect(file)
        || file
            .stmts
            .iter()
            .any(|s| matches!(&s.kind, ast::StmtKind::LocalFn { decl, .. } if is(decl.name)))
        || file.imports.iter().any(|i| match &i.kind {
            ast::ImportKind::Named(names) => names.iter().any(|n| is(n.alias.unwrap_or(n.name))),
            ast::ImportKind::Namespace(alias) => is(*alias),
        })
}

fn asks(file: &ast::File) -> Vec<ImportAsk> {
    file.imports
        .iter()
        .map(|i| ImportAsk {
            spec: Arc::from(i.path.value.as_str()),
            span: i.path.span,
            names: match &i.kind {
                ast::ImportKind::Named(names) => Some(names.iter().map(|n| n.name.name).collect()),
                ast::ImportKind::Namespace(_) => None,
            },
        })
        .collect()
}

impl Loader<'_, '_> {
    /// Whether a library key belongs to a layer the target loads.
    fn in_layers(&self, key: &str) -> bool {
        ["core", "alloc", self.os_folder]
            .iter()
            .any(|layer| key.starts_with(&format!("{layer}/")))
    }

    fn parse(&mut self, file: FileId) -> ast::File {
        parse_file(self.map.file(file), self.ids, self.mode, self.dcx)
    }

    /// The user path (without `.en`) or library key of module `index`, which its
    /// relative imports and child modules start from.
    fn rel(&self, index: usize) -> &'static str {
        let m = &self.modules[index];
        if m.library {
            m.path.as_str()
        } else {
            paths::user_rel(m.path)
        }
    }

    /// The module path of the user or library file or folder `rel`.
    fn module_path(rel: &str, library: bool) -> ModulePath {
        if library {
            ModulePath::new(rel)
        } else {
            paths::user_module(rel)
        }
    }

    /// The entry `rel`, normalised: its source, or, for the tests of a module that has
    /// none, its interface file.
    fn load_entry(&mut self, rel: &Path) -> Result<(), Unread> {
        let module = paths::rel_of(rel);
        match self.provider.user_module_file(&module) {
            Some(ModuleFile::Interface(file)) => {
                let loaded = self.load_interface(&module, &file, Span::DUMMY)?;
                if loaded.is_none() {
                    // The file is reported; the program goes on without its items.
                    let path = paths::user_module(&module);
                    self.push_empty(path, false, rel.to_path_buf(), FileOrigin::User, false);
                }
            }
            _ => {
                self.load_user(rel)?;
            }
        }
        Ok(())
    }

    /// Reads, adds and parses a user file and, as [`ParseMode`] says, its part.
    /// `rel` is normalised. A file or part that exists and cannot be read stops the
    /// load: nothing is checked without it.
    fn load_user(&mut self, rel: &Path) -> Result<usize, Unread> {
        let spelled = paths::rel_of(rel);
        let inside = self.provider.reenter(&spelled);
        let reentered = (inside != spelled).then(|| PathBuf::from(format!("{inside}.en")));
        let rel = reentered.as_deref().unwrap_or(rel);
        let path = paths::user_module(&inside);
        if let Some(&index) = self.by_path.get(&path) {
            return Ok(index);
        }
        let text = self.read(rel)?;
        let part = self.read_part(rel)?;
        let file = self.map.add(rel.to_path_buf(), text.text, FileOrigin::User);
        report_invalid_utf8(self.map.file(file), &text.invalid, self.dcx);
        let mut ast = self.parse(file);
        if has_expect(&ast) {
            expect_calls(&mut ast, self.ids);
        }
        let test_part = part.map(|(part, text)| self.part(part, text, &ast));
        Ok(self.push(path, false, file, ast, test_part, false))
    }

    fn read(&self, path: &Path) -> Result<UserText, Unread> {
        self.provider.read_user(path).map_err(|error| Unread {
            path: path.to_path_buf(),
            error,
        })
    }

    /// The test part of the module whose source is, or would be, `rel`, if it has one
    /// and [`ParseMode`] asks for it.
    fn read_part(&self, rel: &Path) -> Result<Option<(PathBuf, UserText)>, Unread> {
        let parted = match self.mode {
            ParseMode::Build => false,
            ParseMode::Check => true,
            ParseMode::Test => self.modules.is_empty(),
        };
        let part = parted.then(|| paths::test_part_of(rel)).flatten();
        let part = part.filter(|part| self.provider.user_exists(part));
        part.map(|part| Ok((part.clone(), self.read(&part)?)))
            .transpose()
    }

    /// Adds and parses the test part `part` of the module that `own` declares.
    fn part(&mut self, part: PathBuf, text: UserText, own: &ast::File) -> LoadedPart {
        let file = self.map.add(part, text.text, FileOrigin::User);
        report_invalid_utf8(self.map.file(file), &text.invalid, self.dcx);
        let mut ast = self.parse(file);
        if declares_expect(own) || has_expect(&ast) {
            expect_calls(&mut ast, self.ids);
        }
        LoadedPart {
            file,
            ast,
            imports: Vec::new(),
        }
    }

    /// Adds the user module `rel` (without an extension) from its interface file,
    /// `interface`, for the import at `at`. One this compiler can't use is EN0315
    /// there, and `None`.
    fn load_interface(
        &mut self,
        rel: &str,
        interface: &Path,
        at: Span,
    ) -> Result<Option<usize>, Unread> {
        let Some(read) = self.provider.interface_reader() else {
            return Ok(None);
        };
        let text = (self.provider.read_interface(interface)).map_err(|error| Unread {
            path: interface.to_path_buf(),
            error,
        })?;
        let part = self.read_part(Path::new(&format!("{rel}.en")))?;
        let shown = interface.display().to_string();
        let known = match read(&text, self.target) {
            Ok(known) => known,
            Err(why) => {
                self.unusable.insert(rel.to_owned());
                self.pending.push(stale_interface(&shown, at, &why));
                return Ok(None);
            }
        };
        let file = self.map.add(
            interface.to_path_buf(),
            Arc::from(known.declarations),
            FileOrigin::User,
        );
        let places = self.map.add(
            PathBuf::from(format!("{rel}.en")),
            Arc::from(known.places),
            FileOrigin::Stored,
        );
        let mut quiet = DiagCtx::default();
        let ast = parse_file(self.map.file(file), self.ids, self.mode, &mut quiet);
        if quiet.has_errors() || !ast.stmts.is_empty() {
            let first = quiet.take().into_iter().find(|d| d.severity.fails());
            let what = first.map_or_else(
                || "has top-level statements".to_owned(),
                |d| format!("does not declare a module: {}", d.message),
            );
            self.unusable.insert(rel.to_owned());
            self.pending.push(wrong_interface(&shown, at, &what));
            return Ok(None);
        }
        let test_part = part.map(|(part, text)| self.part(part, text, &ast));
        let index = self.push(paths::user_module(rel), false, file, ast, test_part, false);
        self.modules[index].stored = Some(Stored { text, places });
        Ok(Some(index))
    }

    /// The user module `rel` (without an extension), from its source or, when it has
    /// none, its interface file.
    fn load_module(&mut self, rel: &str, file: ModuleFile, at: Span) -> Option<usize> {
        let loaded = match file {
            ModuleFile::Source => self.load_user(Path::new(&format!("{rel}.en"))).map(Some),
            ModuleFile::Interface(_) if self.unusable.contains(rel) => Ok(None),
            ModuleFile::Interface(file) => self.load_interface(rel, &file, at),
        };
        loaded.unwrap_or_else(|unread| {
            self.unread.get_or_insert(unread);
            None
        })
    }

    /// Adds and parses a library module.
    fn load_lib(&mut self, key: &str) -> Option<usize> {
        let path = ModulePath::new(key);
        if let Some(&index) = self.by_path.get(&path) {
            return Some(index);
        }
        let text = self.provider.lib(key)?;
        let file = self.map.add(
            PathBuf::from(format!("lib/{key}.en")),
            text,
            FileOrigin::Library,
        );
        let ast = self.parse(file);
        Some(self.push(path, true, file, ast, None, false))
    }

    /// The module of a folder imported as a namespace, created with no text, and
    /// every child module and sub-folder of it loaded, for the import at `at`.
    fn folder_module(&mut self, folder: &str, library: bool, at: Span) -> usize {
        let inside = match library {
            true => folder.to_owned(),
            false => self.provider.reenter(folder),
        };
        let folder = inside.as_str();
        let path = Self::module_path(folder, library);
        if let Some(&index) = self.by_path.get(&path) {
            return index;
        }
        let (shown, origin) = if library {
            (format!("lib/{folder}/"), FileOrigin::Library)
        } else {
            (format!("{folder}/"), FileOrigin::User)
        };
        let index = self.push_empty(path, library, PathBuf::from(shown), origin, true);
        let children = if library {
            self.provider.lib_children(folder)
        } else {
            self.provider.user_children(Path::new(folder))
        };
        for child in children {
            match child {
                Child::File(name) | Child::Folder(name) => {
                    self.child(folder, library, &name, at);
                }
            }
        }
        index
    }

    /// The child module `parent/name`: a file, or a sub-folder as a namespace,
    /// recorded for the resolver ([`LoadedProgram::child_of`]).
    fn child(&mut self, parent: &str, library: bool, name: &str, at: Span) -> Option<usize> {
        let index = self.child_unrecorded(parent, library, name, at)?;
        self.children
            .insert((Self::module_path(parent, library), name.to_owned()), index);
        Some(index)
    }

    fn child_unrecorded(
        &mut self,
        parent: &str,
        library: bool,
        name: &str,
        at: Span,
    ) -> Option<usize> {
        let path = match (library, parent) {
            (false, ".") => name.to_owned(),
            (false, _) => self.provider.reenter(&format!("{parent}/{name}")),
            (true, _) => format!("{parent}/{name}"),
        };
        if let Some(&index) = self.by_path.get(&Self::module_path(&path, library)) {
            return Some(index);
        }
        if library {
            if self.provider.lib(&path).is_some() {
                return self.load_lib(&path);
            }
            if self.provider.lib_is_folder(&path) {
                return Some(self.folder_module(&path, true, at));
            }
            return None;
        }
        if let Some(file) = self.provider.user_module_file(&path) {
            return self.load_module(&path, file, at);
        }
        if self.provider.user_is_dir(Path::new(&path)) {
            return Some(self.folder_module(&path, false, at));
        }
        None
    }

    /// Adds a module that declares nothing, its text the empty file `shown`.
    fn push_empty(
        &mut self,
        path: ModulePath,
        library: bool,
        shown: PathBuf,
        origin: FileOrigin,
        folder: bool,
    ) -> usize {
        let file = self.map.add(shown, Arc::from(""), origin);
        let start = self.map.file(file).start;
        let ast = ast::File {
            imports: Vec::new(),
            stmts: Vec::new(),
            items: Vec::new(),
            span: Span {
                lo: start,
                hi: start,
            },
        };
        self.push(path, library, file, ast, None, folder)
    }

    fn push(
        &mut self,
        path: ModulePath,
        library: bool,
        file: FileId,
        ast: ast::File,
        test_part: Option<LoadedPart>,
        folder: bool,
    ) -> usize {
        let index = self.modules.len();
        self.by_path.insert(path, index);
        self.modules.push(LoadedModule {
            path,
            library,
            file,
            ast,
            imports: Vec::new(),
            test_part,
            folder,
            stored: None,
        });
        index
    }

    /// Resolves every import of module `index`, loading what they reach.
    fn resolve_imports(&mut self, index: usize) {
        let own = asks(&self.modules[index].ast);
        let part = self.modules[index]
            .test_part
            .as_ref()
            .map(|p| asks(&p.ast))
            .unwrap_or_default();
        let edges: Vec<ImportEdge> = own.iter().map(|ask| self.resolve_one(index, ask)).collect();
        self.modules[index].imports = edges;
        let edges: Vec<ImportEdge> = part
            .iter()
            .map(|ask| self.resolve_one(index, ask))
            .collect();
        if let Some(part) = &mut self.modules[index].test_part {
            part.imports = edges;
        }
    }

    fn resolve_one(&mut self, importer: usize, ask: &ImportAsk) -> ImportEdge {
        let from = self.rel(importer);
        let library = self.modules[importer].library;
        let mut children = Vec::new();
        let spec = paths::classify(&ask.spec, from, library, self.os_folder);
        if let Spec::User(rel) = &spec
            && rel
                .rsplit('/')
                .next()
                .is_some_and(|last| last.ends_with(".test"))
        {
            // `foo.test.en` is a part of the module `foo.en`, never a module of its
            // own (S:799): its path names no module.
            self.pending.push(
                Diagnostic::new(
                    Code::EN0305,
                    format!("import path not found: `{}`", ask.spec),
                    ask.span,
                    "a `.test.en` file is a test part, not a module",
                )
                .note(
                    "a test part belongs to the module of the same name, which it sees whole; nothing imports it",
                ),
            );
            return ImportEdge {
                target: None,
                children,
            };
        }
        let mut unusable = false;
        let target = match spec {
            Spec::Library(key) => {
                if self.provider.lib(&key).is_some() {
                    self.load_lib(&key).map(ImportTarget::Module)
                } else if self.provider.lib_is_folder(&key) {
                    Some(self.folder_target(&key, true, ask, &mut children))
                } else {
                    None
                }
            }
            Spec::User(rel) => {
                let rel = self.provider.reenter(&rel);
                let path = paths::user_module(&rel);
                if let Some(&index) = self.by_path.get(&path) {
                    Some(ImportTarget::Module(index))
                } else if let Some(file) = self.provider.user_module_file(&rel) {
                    unusable = matches!(file, ModuleFile::Interface(_));
                    (self.load_module(&rel, file, ask.span)).map(ImportTarget::Module)
                } else if self.provider.user_is_dir(Path::new(&rel)) {
                    Some(self.folder_target(&rel, false, ask, &mut children))
                } else {
                    None
                }
            }
            Spec::Invalid => None,
        };
        if let (Some(ImportTarget::Module(m)), Some(names)) = (&target, &ask.names) {
            let m = *m;
            for &name in names {
                if self.modules[m].folder || !declares(&self.modules[m].ast, name) {
                    let parent = self.rel(m);
                    let child_library = self.modules[m].library;
                    if let Some(child) = self.child(parent, child_library, name.as_str(), ask.span)
                    {
                        children.push(child);
                    }
                }
            }
        }
        if target.is_none() && !unusable {
            let mut diag = Diagnostic::new(
                Code::EN0305,
                format!("import path not found: `{}`", ask.spec),
                ask.span,
                "no file, folder or library module has this path",
            );
            if RUNNERS.contains(&&*ask.spec) {
                diag = diag.with_help(Help::text(
                    "remove it: a `.test.en` file needs no import for `test` and `expect`",
                ));
            }
            self.pending.push(diag);
        }
        ImportEdge { target, children }
    }

    /// A folder named by an import: for `* as n` the folder's own module; for
    /// `{ x }`, the folder, with each named child loaded.
    fn folder_target(
        &mut self,
        folder: &str,
        library: bool,
        ask: &ImportAsk,
        children: &mut Vec<usize>,
    ) -> ImportTarget {
        match &ask.names {
            None => ImportTarget::Module(self.folder_module(folder, library, ask.span)),
            Some(names) => {
                for &name in names {
                    if let Some(child) = self.child(folder, library, name.as_str(), ask.span) {
                        children.push(child);
                    }
                }
                ImportTarget::Folder(Self::module_path(folder, library).as_str().to_owned())
            }
        }
    }
}
