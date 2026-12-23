//! The mono program ([D37], [D39]; M4 plan b.1): concrete MIR and, in one
//! deduplicated table of *shapes*, every type fact the VM and the test runner
//! read, so neither needs a `Tcx`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use enrang_base::{IdVec, Idx, SourceMap, Span};
use enrang_diag::Code;
use enrang_hir::{DefId, FieldIdx, LangItem, Matcher, StringId, Ty, TyList};
use enrang_layout::StrForm;
use enrang_mir::{Body, BodyOwner, InstanceId, Local, StaticId};
use enrang_target::{AsmAttrs, TargetSpec};

/// A row of [`MonoProgram::shapes`].
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct ShapeId(pub u32);

impl Idx for ShapeId {
    fn new(i: usize) -> ShapeId {
        ShapeId(u32::try_from(i).expect("ShapeId exceeds u32"))
    }

    fn index(self) -> usize {
        self.0 as usize
    }
}

/// The form of each `&string` a type has, one per slot of `str_slots` (S:1647; b.7).
pub type Forms = Vec<StrForm>;

/// The forms of a code address's parameters and result.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SigForms {
    pub params: Vec<Forms>,
    pub ret: Forms,
}

/// One concrete body: whose it is, at which type arguments, with which fields a
/// constructor's subclass overrides (A:625), and, for a body whose own contract
/// does not say, the forms it is called with (b.7): an arrow's, an adapter's, and
/// the drop glue's of a tuple that holds a `&string`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instance {
    pub owner: BodyOwner,
    pub args: TyList,
    pub overrides: Vec<FieldIdx>,
    pub forms: Option<SigForms>,
}

/// A static's bytes and the addresses in them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticDef {
    pub name: String,
    pub bytes: Vec<u8>,
    pub relocs: Vec<(u32, Reloc)>,
    pub rodata: bool,
    pub align: u64,
    /// Where an `@at` one is: outside the program, which holds none of its bytes.
    pub fixed: Option<u64>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Reloc {
    Static(StaticId),
    Inst(InstanceId),
}

/// A `Mono` body with the shapes of what it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonoBody {
    pub body: Body,
    /// Each local's shape, its `&string` forms decided.
    pub locals: IdVec<Local, ShapeId>,
    /// Every other type the body names: a constant's, a cast's target, an
    /// aggregate kind's, an intrinsic payload's.
    pub tys: BTreeMap<Ty, ShapeId>,
    /// The pointer hash of its parameters and result (D:96).
    pub sig_hash: u64,
    /// Whether its first argument is a method's `this`.
    pub takes_this: bool,
    /// How the `asm`s in it are read.
    pub asm: AsmAttrs,
    /// The arguments the references of a writable result may come from, which the
    /// caller retags under `--oracle` (D:132).
    pub retag: Vec<u32>,
}

/// What the VM knows of one type in one form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    pub name: String,
    pub size: u64,
    pub align: u64,
    pub kind: ShapeKind,
    /// What `Field(f)` names, by `FieldIdx`: a record's parts, and the declared
    /// fields of the `@lang` class behind `string`, `T[]`, `Slice<T>` and `Box<T>`.
    pub fields: Vec<Field>,
    /// Its `DropGlue` instance, when dropping it runs code.
    pub drop: Option<InstanceId>,
    /// Where the table for each interface it is converted to is.
    pub ifaces: BTreeMap<ShapeId, TableRef>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShapeKind {
    Int {
        bits: u8,
        signed: bool,
    },
    Float {
        bits: u8,
    },
    Bool,
    /// `void` and `never`.
    Unit,
    /// A reference, a raw pointer or a `Box`: two words to a pointee without a size.
    Ptr {
        to: ShapeId,
        words: u8,
        raw: bool,
    },
    /// The `string` descriptor.
    Str,
    /// A `&string` as its pointer and length.
    StrPart {
        string: ShapeId,
    },
    /// A `&string` that is a part, or the pointer to a whole one and a word of ones.
    StrEither,
    /// `T[]`.
    Array {
        elem: ShapeId,
    },
    /// `T[N]`.
    Fixed {
        elem: ShapeId,
        n: u64,
    },
    /// A view, only ever a pointee.
    Slice {
        elem: ShapeId,
    },
    /// A class, a tuple, an object type or a closure's environment.
    Record {
        class: Option<ClassInfo>,
    },
    /// An enum, `Result` or `T | null`.
    Sum {
        tag: TagRepr,
        cases: Vec<Case>,
    },
    /// An `fn` value, with its pointer hash.
    Fn {
        hash: u64,
    },
    /// A closure's `{ code, environment }`.
    Closure,
    /// An interface, only ever a pointee: the table slot of each member.
    Iface {
        slots: BTreeMap<DefId, u32>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub name: String,
    pub offset: u64,
    pub shape: ShapeId,
    /// A `readonly &` field, whose stored pointer is a shared one (c.7).
    pub shared_retag: bool,
}

/// What a class whose objects point at a method table has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassInfo {
    pub table: StaticId,
    /// The table of some object that a reference to the class may be to, its own or a
    /// subclass's: a class that no object is exactly of has no code in its own.
    pub used: Option<StaticId>,
    /// The word of each method a `Virtual` call can name, overrides included.
    pub slots: BTreeMap<DefId, u32>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TableRef {
    /// The type's own, which a value of it is always exactly of.
    Static(StaticId),
    /// The word of the object's method table that holds its class's.
    Indexed(u32),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TagRepr {
    /// A tag of `width` bytes at offset 0.
    Direct { width: u8 },
    /// `&I | null`: the object word at offset 0 is 0 for `null`.
    Niche,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub name: String,
    pub tag: u64,
    /// What `as` gives, for a case of a payload-free enum of integers.
    pub discr: Option<i128>,
    pub fields: Vec<Field>,
}

/// Who reached an instance first, and where (A:593): the chain a mono-time error
/// prints.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Reach {
    pub span: Span,
    pub parent: Option<InstanceId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestEntry {
    /// The index in `CheckedProgram::tests`.
    pub item: usize,
    /// Its `Test` shim, which takes the number of a case.
    pub run: InstanceId,
    /// Whether it is a `test.each`.
    pub each: bool,
    /// What it reaches that the VM cannot run.
    pub native: Option<Native>,
    /// Whether none of the program's own code that it reaches is `unsafe` or calls
    /// `mem.forget`, so that a leak is not that code's doing (S:1796).
    pub safe: bool,
}

/// What makes a test `native-only`: the error a program would get, where, and the
/// functions that lead there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Native {
    pub code: Code,
    pub span: Span,
    pub via: Vec<String>,
}

/// One `expect`, as a report of it needs it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Site {
    pub matcher: Matcher,
    pub negated: bool,
    pub span: Span,
    pub actual: Span,
    pub args: Vec<Span>,
    /// The actual's type when it is a `T | null`, whose value is what is compared.
    pub nullable: Option<String>,
    /// The text of a `toMatchInlineSnapshot`.
    pub text: Option<String>,
}

/// The names of a type's parts, which a test's messages leave out (T:116).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Shown {
    /// Empty for an object type and for `Result`.
    pub name: String,
    pub fields: Vec<String>,
    pub cases: Vec<(String, Vec<String>)>,
}

/// What a test tells its runner (T:111-116). A frame is `1E 'E' 'N' kind(u8)
/// len(u32) payload`, numbers little-endian. Each payload starts with a byte that
/// `kind` gives a meaning, and the site as a `u32`; a longer message goes on in the
/// next frame, which starts the same.
pub mod frame {
    pub const MAGIC: [u8; 3] = [0x1E, b'E', b'N'];

    /// How a test ended by itself: `DONE`, or `NO_CASE` for a case past the last,
    /// with the number of them in place of the site.
    pub const ENDED: u8 = 2;
    pub const DONE: u8 = 0;
    pub const NO_CASE: u8 = 1;

    /// The number of a `T` code, and the failure's text.
    pub const FAIL: u8 = 3;

    /// The role of a value, and its record.
    pub const VALUE: u8 = 4;
    pub const ACTUAL: u8 = 0;
    pub const EXPECTED: u8 = 1;
    /// `toBeCloseTo`'s second argument.
    pub const MARGIN: u8 = 2;
    pub const SNAPSHOT: u8 = 3;

    /// What a native program allocated, the last frame of all: after the start every
    /// payload has, three `u64`s for the allocations, then the blocks and the bytes
    /// that were never given back.
    pub const COUNTS: u8 = 5;

    /// The number of a block that ran for the first time, a `u32`, of a native program
    /// with probes.
    pub const HIT: u8 = 6;

    /// A number's record: its tag, twice its size plus 1 when signed, and its bytes.
    pub const BOOL: u8 = b'B';
    pub const INT: u8 = b'I';
    pub const FLOAT: u8 = b'F';
    pub const ADDRESS: u8 = b'P';
    /// The length as a `u32`, and the bytes.
    pub const TEXT: u8 = b'S';
    /// What a written `fmt` printed: pieces as `TEXT` has one, then a zero.
    pub const PRINTED: u8 = b'T';
    /// Two `u32`s, then the parts' records and `END`: the row of `shown` and the
    /// number of fields, the row and the case, or zero and the number of elements.
    pub const OBJECT: u8 = b'R';
    pub const CASE: u8 = b'E';
    pub const LIST: u8 = b'A';
    pub const END: u8 = b'C';
    pub const NULL: u8 = b'N';
    /// `void`.
    pub const NOTHING: u8 = b'V';
}

/// The words every method table and interface table starts with, and the two an
/// interface table has before its members (S:1655; b.4).
pub mod table {
    pub const SIZE: u32 = 0;
    pub const ALIGN: u32 = 1;
    pub const NAME: u32 = 2;
    pub const DROP: u32 = 3;
    /// The words of the shared header.
    pub const HEAD: u32 = 4;
    /// An interface table's two printers, after its header.
    pub const FMT: u32 = 4;
    pub const FMT_NESTED: u32 = 5;
    /// Where an interface table's members start.
    pub const MEMBERS: u32 = 6;
}

/// A program of concrete bodies, all a VM run or a code generator needs.
#[derive(Clone, Debug)]
pub struct MonoProgram {
    pub target: Arc<TargetSpec>,
    pub instances: IdVec<InstanceId, Instance>,
    pub bodies: IdVec<InstanceId, MonoBody>,
    /// How each instance is named in a panic's stack: a user function's name, or
    /// `None` for library code and shims, which a stack leaves out ([D36]).
    pub names: IdVec<InstanceId, Option<String>>,
    /// What listings and symbol tables call each instance.
    pub labels: IdVec<InstanceId, String>,
    pub reach: IdVec<InstanceId, Reach>,
    /// The instances each one names: what it calls, drops with, and takes the address of.
    pub calls: IdVec<InstanceId, BTreeSet<InstanceId>>,
    pub shapes: IdVec<ShapeId, Shape>,
    pub statics: IdVec<StaticId, StaticDef>,
    /// Each string literal's bytes.
    pub strings: BTreeMap<StringId, StaticId>,
    /// The `Start` shim.
    pub entry: Option<InstanceId>,
    pub tests: Vec<TestEntry>,
    pub sites: Vec<Site>,
    pub shown: Vec<Shown>,
    /// `__rt_alloc`, which `AllocArray` calls.
    pub rt_alloc: Option<InstanceId>,
    /// `LangItem::HELPERS`, in a program for a native target.
    pub helpers: BTreeMap<LangItem, InstanceId>,
    pub host_names: Vec<String>,
    /// Whether any user body has an `unsafe` region (c.6).
    pub user_unsafe: bool,
    pub map: Arc<SourceMap>,
}

impl MonoProgram {
    /// A program with nothing in it.
    pub fn new(target: Arc<TargetSpec>, map: Arc<SourceMap>) -> MonoProgram {
        MonoProgram {
            target,
            instances: IdVec::new(),
            bodies: IdVec::new(),
            names: IdVec::new(),
            labels: IdVec::new(),
            reach: IdVec::new(),
            calls: IdVec::new(),
            shapes: IdVec::new(),
            statics: IdVec::new(),
            strings: BTreeMap::new(),
            entry: None,
            tests: Vec::new(),
            sites: Vec::new(),
            shown: Vec::new(),
            rt_alloc: None,
            helpers: BTreeMap::new(),
            host_names: Vec::new(),
            user_unsafe: false,
            map,
        }
    }

    /// `P`, in bytes.
    pub fn ptr(&self) -> u64 {
        u64::from(self.target.layout.ptr_bytes)
    }
}
