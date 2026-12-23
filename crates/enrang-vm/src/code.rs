//! The VM's code (M4 plan c.2; D:62-71): one [`Op`] per MIR statement or
//! terminator, with every offset, width and table slot resolved.

use enrang_base::Span;
use enrang_hir::HostCallId;
use enrang_mir::{BinOp, CheckedOp, InstanceId, UnOp};
use enrang_mono::ShapeId;

use crate::memory::Val;
use crate::oracle::Extent;

/// How a scalar's bits are read.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Num {
    Int {
        bits: u8,
        signed: bool,
    },
    F32,
    F64,
    Bool,
    /// A thin pointer or an `fn` value: `bits` is `P`'s.
    Ptr {
        bits: u8,
    },
}

impl Num {
    pub fn size(self) -> u64 {
        match self {
            Num::Int { bits, .. } | Num::Ptr { bits } => u64::from(bits) / 8,
            Num::F32 => 4,
            Num::F64 => 8,
            Num::Bool => 1,
        }
    }
}

/// What a value is to the VM: a scalar of a slot's width, or bytes it copies.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Scalar(Num),
    Bytes { size: u64, align: u64 },
}

impl Ty {
    pub fn size(self) -> u64 {
        match self {
            Ty::Scalar(n) => n.size(),
            Ty::Bytes { size, .. } => size,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Go to where the pointer word here points: through a reference, a `Box` or
    /// a raw pointer, or to the elements of a `T[]`.
    Load,
    /// The same through a two-word pointer, whose second word the place keeps.
    LoadWide,
    Offset(u64),
    /// Element `index` (a slot of any integer type) of `size` bytes.
    Index {
        index: u32,
        size: u64,
    },
}

/// Where a sum keeps its tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tags {
    /// In its first `width` bytes: one of `cases`, which are sorted.
    Stored { width: u8, cases: Box<[u64]> },
    /// `&I | null`: whether the object word is set.
    Niche,
}

/// A place: a local and its resolved steps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlaceCode {
    pub local: u32,
    /// The local is a frame allocation, else a slot.
    pub mem: bool,
    pub steps: Box<[Step]>,
    pub ty: Ty,
    /// `ty`'s alignment, 1 below a `@packed` class.
    pub align: u64,
    pub shape: ShapeId,
    /// It holds a raw pointer, which is under no borrow even when it is the address
    /// word of a two-word reference.
    pub raw: bool,
}

impl PlaceCode {
    /// A local held in a slot, with no step.
    pub fn slot(&self) -> Option<usize> {
        (!self.mem && self.steps.is_empty()).then_some(self.local as usize)
    }
}

/// An operand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Src {
    Place {
        place: Box<PlaceCode>,
        moved: bool,
    },
    /// A constant scalar.
    Scalar(Val),
    /// A constant of several words: a `string` or `&string` text.
    Words(Box<[Val]>),
    /// `void`.
    Unit,
}

/// Where a `BoxToInterface` or `RefToInterface` finds its table.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TableSrc {
    Fixed(Val),
    /// The word at this offset of the object's own method table.
    Object(u64),
}

/// A part of an aggregate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub at: u64,
    pub src: Src,
    pub ty: Ty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cast {
    /// To an integer that must hold the value.
    Int {
        from: Num,
        to: Num,
    },
    /// To an integer keeping its low bits (`IntWrap`).
    Wrap {
        from: Num,
        to: Num,
    },
    IntToFloat {
        from: Num,
        to: Num,
    },
    FloatToInt {
        from: Num,
        to: Num,
    },
    FloatToFloat {
        from: Num,
        to: Num,
    },
    /// The discriminant of the case each tag names.
    Enum {
        cases: Box<[(u64, i128)]>,
        to: Num,
    },
    /// A `bool`, or an address taken as it is.
    Bits,
    /// Exposes the address.
    RawToUsize,
    UsizeToRaw,
}

/// An operation that gives a scalar or two words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Binary {
        op: BinOp,
        num: Num,
        a: Src,
        b: Src,
        shift: Num,
    },
    Checked {
        op: CheckedOp,
        num: Num,
        a: Src,
        b: Src,
        shift: Num,
    },
    Unary {
        op: UnOp,
        num: Num,
        a: Src,
    },
    CheckedNeg {
        num: Num,
        a: Src,
    },
    Cast {
        cast: Cast,
        src: Src,
        ty: Ty,
        name: Box<str>,
    },
    /// The place's address, with its second word when it has no size.
    Ref {
        place: PlaceCode,
        wide: bool,
        tag: Tag,
        extent: Extent,
    },
    Discriminant {
        place: PlaceCode,
        tags: Tags,
    },
    /// `{ code, environment }`.
    Closure {
        code: Val,
        env: PlaceCode,
    },
    /// Two words: a pointer from `src` and a constant length.
    Pair {
        src: Src,
        second: Val,
    },
    /// The pointer and length of the `T[]` that `src` points at.
    ArrayView {
        src: Src,
        /// The size of an element.
        elem: u64,
    },
    Iface {
        src: Src,
        table: TableSrc,
    },
}

/// The borrow a `Ref` makes, for `--oracle` (c.7).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Tag {
    /// A raw address, which is under no borrow.
    None,
    Shared,
    Unique,
    /// Exclusive once it is written through (`s += v`, S:876).
    Reserved,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Target {
    Direct(InstanceId),
    /// An `fn` value and the pointer hash its type has.
    Fn {
        value: Src,
        hash: u64,
    },
    Closure(PlaceCode),
    /// The word at `at` of a method table: of the one the object `value` points at
    /// holds a pointer to, or, for an interface, `value` itself.
    Virtual {
        value: Src,
        at: u64,
        object: bool,
    },
}

/// An argument and the callee's local it fills.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arg {
    pub local: u32,
    pub src: Src,
    pub ty: Ty,
}

/// An intrinsic, its element type resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Intr {
    Load {
        ty: Ty,
        align: u64,
    },
    Store {
        ty: Ty,
        align: u64,
        atomic: bool,
    },
    Exchange {
        ty: Ty,
    },
    Alu {
        op: enrang_hir::AluOp,
        num: Num,
    },
    /// The pointer so many elements of `size` bytes on.
    Step {
        size: u64,
    },
    /// Adds 1, or takes it away, and says whether the result is 0.
    IncDecTest {
        inc: bool,
        num: Num,
    },
    /// Sets a bit, or clears it, and gives the old one.
    BitTest {
        set: bool,
        num: Num,
    },
    CompareExchange {
        num: Num,
    },
    FetchAdd {
        num: Num,
    },
    Fence,
    MulWide,
    DivWide,
    Copy {
        size: u64,
        align: u64,
        overlap: bool,
    },
    Set,
    ToBits {
        num: Num,
    },
    FromBits,
    SliceFromRaw {
        size: u64,
        align: u64,
    },
}

/// Which panic a failed `CheckClass` prints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClassCheck {
    pub place: PlaceCode,
    /// The address of the static class's table.
    pub table: Val,
    pub op: String,
    pub class: String,
    pub through_box: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Op {
    /// A block's statements and terminator, charged at its entry (D:68), and its
    /// place in the run's block counters.
    Fuel {
        units: u32,
        block: u32,
    },
    Set {
        dest: PlaceCode,
        src: Src,
    },
    Eval {
        dest: PlaceCode,
        expr: Box<Expr>,
    },
    /// An aggregate: its tag, if it has one, then its parts, the first one `repeat`
    /// times. Each other byte becomes uninitialised. The first part of an object with
    /// a hidden table pointer is that pointer.
    Build {
        dest: PlaceCode,
        tag: Option<(u8, u64)>,
        parts: Box<[Part]>,
        repeat: u64,
    },
    /// A value with its `&string` parts in their other form (b.7).
    StringForm {
        dest: PlaceCode,
        src: Src,
        parts: Box<[FormPart]>,
    },
    CheckBounds {
        index: Src,
        of: Num,
        len: Src,
    },
    /// `null` where a present value is needed, or a case only a compiler bug
    /// gets wrong.
    CheckTag {
        place: PlaceCode,
        tag: u64,
        tags: Tags,
        null: bool,
    },
    CheckClass(Box<ClassCheck>),
    Live(u32),
    Dead(u32),
    /// Runs the glue of a place, then uninitialises it.
    Glue {
        place: PlaceCode,
        drop: InstanceId,
    },
    Intrinsic {
        op: Intr,
        args: Box<[(Src, Ty)]>,
        dest: Option<PlaceCode>,
    },
    /// The `T[]` of an `AllocArray`: its elements moved into the block that slot
    /// `block` points at, or, with no block to allocate, a pointer of `dangling`.
    ArrayFill {
        dest: PlaceCode,
        block: Option<u32>,
        elems: Box<[Src]>,
        elem: Ty,
        dangling: u64,
    },
    Host {
        id: HostCallId,
        args: Box<[(Src, Ty)]>,
        dest: Option<PlaceCode>,
    },
    Jump(u32),
    Switch {
        value: Src,
        ty: Ty,
        arms: Box<[(u64, u32)]>,
        otherwise: Option<u32>,
    },
    Call {
        target: Target,
        args: Box<[Arg]>,
        dest: Option<PlaceCode>,
        next: Next,
    },
    Return,
    /// Under `--oracle`, the pointer in the `readonly &` field that is `at` in
    /// `place` is a shared borrow (D:132).
    ShareField {
        place: PlaceCode,
        at: PointerAt,
    },
    Nop,
    Trap(String),
}

/// A pointer in a value, for `--oracle`: its offset, and how many bytes it is of.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct PointerAt {
    pub at: u64,
    pub extent: Extent,
}

/// The references of a writable result, and the arguments' locals they may come from.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Retag {
    pub parts: Vec<PointerAt>,
    pub args: Vec<u32>,
}

/// A part of a value whose `&string`s change form, at its offset before and after.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FormPart {
    Copy {
        from: u64,
        to: u64,
        size: u64,
    },
    /// A whole `&string` to its pointer and length.
    Narrow {
        from: u64,
        to: u64,
    },
    /// A whole `&string` to one that may be a part: a word of ones after it.
    Mark {
        from: u64,
        to: u64,
    },
    /// The whole `&string` in one that may be a part.
    Unmark {
        from: u64,
        to: u64,
    },
    /// The pointer and length of a `&string` that may be a part or whole.
    Read {
        from: u64,
        to: u64,
    },
}

/// Where a call goes on.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Next {
    At(u32),
    /// The next op, for a call a statement makes.
    Follows,
    Never,
}

/// How a local is kept.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LocalCode {
    pub ty: Ty,
    pub mem: bool,
    /// Made at entry and freed at return, as nothing in the body starts it.
    pub whole_frame: bool,
    pub span: Span,
}

/// One instance's code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    pub ops: Vec<Op>,
    pub spans: Vec<Span>,
    /// How many units of its block's fuel each op has used once it ran.
    pub used: Vec<u32>,
    pub locals: Vec<LocalCode>,
    pub args: u32,
    /// The bytes one frame counts for against the stack's limit.
    pub frame_bytes: u64,
    pub sig_hash: u64,
    pub retag: Retag,
    /// The name a panic's stack prints, `None` for library code and shims.
    pub name: Option<String>,
}
