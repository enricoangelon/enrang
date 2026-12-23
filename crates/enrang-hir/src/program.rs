//! What phase 2 returns (A:750 "typed bodies, signatures, module graph"; its fields
//! are silent there).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use enrang_base::{Span, Symbol};
pub use enrang_syntax::ast::{CompileKind, TestMode};

use crate::body::{Body, BodyOwner, FieldInits};
use crate::ids::{AdtId, DefId, ModuleId, TopVar};
use crate::ty::Ty;

/// A checked program. Maps keyed by id are for lookup only: a reader that produces
/// output walks them in `ItemPath` order (ARCHITECTURE 1).
#[derive(Clone, Debug, Default)]
pub struct CheckedProgram {
    /// Topological order of the imports, ties broken by module path (A:884).
    pub modules: Vec<ModuleId>,
    pub entry: Entry,
    /// Functions, methods, constructors, destructors, local functions, constants'
    /// initialisers and test bodies.
    pub bodies: BTreeMap<DefId, Arc<Body>>,
    /// The entry module's top-level statements.
    pub statements: Option<Arc<Body>>,
    /// Field initialisers and override defaults, typed once per class (SPEC 4.3).
    pub field_inits: BTreeMap<AdtId, FieldInits>,
    /// The test items of the `.test.en` parts loaded.
    pub tests: Vec<TestItem>,
    /// Every satisfaction sema's one satisfaction routine recorded (`implements`,
    /// C22, `&I` and by-value interface parameters, bounds, `where`, written type
    /// arguments): one per member found and interface member, the first by site,
    /// sorted by the item paths of `found` then `member`. Phase 3's fitting reads it
    /// (A:1356; M3 plan K6).
    pub satisfactions: Vec<SatisfactionRecord>,
    /// Each local function's hidden arguments, in `TopVar` order: the top-level
    /// variables it reads or writes, directly or through the local functions it
    /// calls, declared above it (N13; M3 plan K7). The HIR `Call` lists none.
    pub hidden_args: BTreeMap<DefId, Vec<TopVar>>,
    /// The program's top-level variables, `TopVar` indexing them (`args` first).
    pub top_vars: Vec<TopVarInfo>,
    /// The bodies that call `mem.forget`, which may leak with no `unsafe`.
    pub forgets: BTreeSet<BodyOwner>,
    /// What each user module's own imports bind, which its interface file records
    /// (ARCHITECTURE 6.8).
    pub imported: BTreeMap<ModuleId, Imported>,
}

/// What the imports of one module bind, with what the names of the modules they lead to
/// stand for.
#[derive(Clone, Debug, Default)]
pub struct Imported {
    /// The items: one an import names, and every type, constant and alias of a module
    /// imported as a namespace.
    pub items: BTreeSet<DefId>,
    /// Each name of a module imported that stands for something of another: what it
    /// re-exports, and a folder's files.
    pub names: BTreeMap<(ModuleId, Symbol), Named>,
}

/// What a name that is no item of its own module stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Named {
    /// An item of another module, or its overload set.
    Items(Vec<DefId>),
    /// A module, as a namespace.
    Module(ModuleId),
}

/// One recorded satisfaction (M3 plan K6): `ty` used as the interface `iface` at
/// `site` relies on `found` for the interface member `member`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SatisfactionRecord {
    pub ty: Ty,
    pub iface: Ty,
    pub member: DefId,
    pub found: DefId,
    pub site: Span,
}

/// A top-level variable (SPEC 7, N13; M3 plan K7): its name, the type and
/// mutability the statements gave it, and its declaration (`DUMMY` for `args`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TopVarInfo {
    pub name: Symbol,
    pub ty: Ty,
    pub mutable: bool,
    pub span: Span,
}

/// Where a program starts (SPEC 7).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub enum Entry {
    /// The entry module's top-level statements.
    Statements(ModuleId),
    /// `function main`.
    Main(DefId),
    /// A freestanding `@entry` function.
    EntryFn(DefId),
    /// Nothing runs: a library-like module checked on its own.
    #[default]
    None,
}

/// One test item (SPEC 12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestItem {
    /// The ID path: `describe` names and the test's name joined by ` > `.
    pub id: String,
    pub def: DefId,
    pub module: ModuleId,
    pub kind: TestItemKind,
    pub span: Span,
    /// Its name's string literal.
    pub name: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TestItemKind {
    /// `test(...)` or `test.mode(...)`; its body is `BodyOwner::Test(def)`.
    Test {
        mode: Option<TestMode>,
        /// `test.panics`'s expected message substring.
        panic_substring: Option<String>,
        /// `test.each`'s generator, typed as a test body `BodyOwner::Test(def)` of its own.
        cases: Option<DefId>,
        options: TestOptions,
    },
    /// `compileFails` or `compileOk`.
    Compile {
        kind: CompileKind,
        /// The snippet as written, and the whole `raw` literal it is in.
        snippet: String,
        literal: Span,
        snapshot: bool,
        fixes: bool,
    },
}

/// Options a test carries: its budgets of fuel and of bytes of memory, and what it
/// may reach.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct TestOptions {
    pub fuel: Option<u64>,
    pub memory: Option<u64>,
    pub allow: Vec<AllowedPath>,
}

/// `read:data/` of a test's `allow`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AllowedPath {
    pub write: bool,
    pub path: String,
    pub span: Span,
}
