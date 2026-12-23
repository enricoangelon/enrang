//! Functions, instructions and their operands.
//!
//! Flags never live across an instruction: whatever sets them also reads them. A
//! value narrower than its register has undefined upper bits.

pub use enrang_target::Phys;
use enrang_target::{AsmAttrs, Cond, Reg, Width, Xmm};

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident)*) => {
        $($(#[$doc])*
        #[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        })*
    };
}

ids! {
    /// A virtual register.
    VReg
    /// A piece of the frame.
    SlotId
    BlockId
    /// A symbol, numbered by the code generator.
    Sym
    /// A row of [`LirFn::sites`].
    SiteId
    /// A place in the source, numbered by the code generator.
    SrcLoc
}

/// The kind of register that holds a value.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
    /// General.
    G,
    /// SSE.
    X,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Val {
    V(VReg),
    /// Sign-extended to the operation's width.
    Imm(i32),
}

impl From<VReg> for Val {
    fn from(v: VReg) -> Val {
        Val::V(v)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Base {
    V(VReg),
    Slot(SlotId),
    Sym(Sym),
}

/// `[base + index * scale + disp]`; the scale is 1, 2, 4 or 8.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Mem {
    pub base: Base,
    pub index: Option<(VReg, u8)>,
    pub disp: i32,
}

impl Mem {
    pub fn at(base: Base, disp: i32) -> Mem {
        Mem {
            base,
            index: None,
            disp,
        }
    }

    pub fn plus(self, disp: i32) -> Mem {
        Mem {
            disp: self.disp + disp,
            ..self
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FpWidth {
    S,
    D,
}

impl FpWidth {
    pub fn bytes(self) -> u32 {
        match self {
            FpWidth::S => 4,
            FpWidth::D => 8,
        }
    }
}

/// Names an enum's variants for the text form.
macro_rules! named {
    ($(#[$doc:meta])* $name:ident: $($(#[$vdoc:meta])* $variant:ident $text:literal,)*) => {
        $(#[$doc])*
        #[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
        pub enum $name { $($(#[$vdoc])* $variant,)* }

        impl $name {
            pub const ALL: &'static [$name] = &[$($name::$variant,)*];

            pub fn name(self) -> &'static str {
                match self { $($name::$variant => $text,)* }
            }
        }
    };
}

named! {
    AluOp: Add "add", Sub "sub", And "and", Or "or", Xor "xor", Mul "mul",
}

impl AluOp {
    pub fn commutes(self) -> bool {
        self != AluOp::Sub
    }
}

named! {
    UnaryOp: Neg "neg", Not "not",
}

named! {
    /// Division truncates; the remainder has the dividend's sign.
    DivOp: Quot "quot", Rem "rem",
}

named! {
    ShiftOp: Shl "shl", Shr "shr", Sar "sar",
}

named! {
    FpOp: Add "fadd", Sub "fsub", Mul "fmul", Div "fdiv",
}

named! {
    /// Every condition but `Ne` is false of a NaN.
    FpCond: Eq "eq", Ne "ne", Lt "lt", Le "le", Gt "gt", Ge "ge",
}

named! {
    /// A read-modify-write that nothing interrupts.
    AtomicOp:
    /// Stores the operand, gives the old value.
    Xchg "xchg",
    Add "add", Sub "sub", And "and", Or "or", Xor "xor",
    /// Gives whether the result is zero.
    Inc "inc", Dec "dec",
    /// Gives the bit as it was.
    SetBit "bts", ClearBit "btr",
    /// Gives the old value.
    FetchAdd "xadd",
    /// Stores the operand where the value is `expected`, gives the old value.
    CmpXchg "cmpxchg",
}

/// An `asm` with its operands in registers of its own choice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Asm {
    pub text: String,
    pub ins: Vec<(Phys, VReg)>,
    pub outs: Vec<(Phys, VReg)>,
    pub clobbers: Vec<Phys>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    Sym(Sym),
    Ptr(VReg),
    /// The address stored there.
    Mem(Mem),
}

/// An argument, by the parameter it fills.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Arg {
    Val(Val),
    /// A parameter that the callee fills in: its register holds anything.
    None(Class),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Inst {
    /// Copies within a class.
    Mov {
        dst: VReg,
        src: Val,
    },
    MovImm64 {
        dst: VReg,
        imm: u64,
    },
    /// Copies the bits from one class to the other.
    MovBits {
        dst: VReg,
        src: VReg,
        w: FpWidth,
    },
    /// Widens to 64 bits.
    Ext {
        dst: VReg,
        src: VReg,
        from: Width,
        signed: bool,
    },
    Load {
        dst: VReg,
        mem: Mem,
        w: Width,
    },
    /// Loads and widens to 64 bits.
    LoadExt {
        dst: VReg,
        mem: Mem,
        from: Width,
        signed: bool,
    },
    Store {
        mem: Mem,
        src: Val,
        w: Width,
    },
    Lea {
        dst: VReg,
        mem: Mem,
    },
    Alu {
        op: AluOp,
        dst: VReg,
        a: Val,
        b: Val,
        w: Width,
    },
    Unary {
        op: UnaryOp,
        dst: VReg,
        a: VReg,
        w: Width,
    },
    /// `Add`, `Sub` or `Mul` that goes to its site on overflow.
    Checked {
        op: AluOp,
        dst: VReg,
        a: Val,
        b: Val,
        w: Width,
        signed: bool,
        site: SiteId,
    },
    /// The divisor is not zero and the quotient fits.
    Div {
        op: DivOp,
        dst: VReg,
        a: Val,
        b: Val,
        w: Width,
        signed: bool,
    },
    /// The count is below the width.
    Shift {
        op: ShiftOp,
        dst: VReg,
        a: Val,
        count: Val,
        w: Width,
    },
    /// Goes to its site when the comparison holds.
    Guard {
        cc: Cond,
        a: Val,
        b: Val,
        w: Width,
        site: SiteId,
    },
    /// 0 or 1, in the low byte.
    Set {
        cc: Cond,
        dst: VReg,
        a: Val,
        b: Val,
        w: Width,
    },
    Fp {
        op: FpOp,
        dst: VReg,
        a: VReg,
        b: VReg,
        w: FpWidth,
    },
    Sqrt {
        dst: VReg,
        a: VReg,
        w: FpWidth,
    },
    FpSet {
        cc: FpCond,
        dst: VReg,
        a: VReg,
        b: VReg,
        w: FpWidth,
    },
    /// To the other width.
    FpConv {
        dst: VReg,
        src: VReg,
        from: FpWidth,
    },
    /// From 64 bits, rounded once.
    IntToFp {
        dst: VReg,
        src: VReg,
        signed: bool,
        w: FpWidth,
    },
    /// Truncates; goes to its site when the integer type does not have the value.
    FpToInt {
        dst: VReg,
        src: VReg,
        from: FpWidth,
        to: Width,
        signed: bool,
        site: SiteId,
    },
    Copy {
        dst: Mem,
        src: Mem,
        bytes: u32,
    },
    /// `bytes` is a `usize`; the ranges may meet only with `overlap`.
    CopyDyn {
        dst: VReg,
        src: VReg,
        bytes: VReg,
        overlap: bool,
    },
    Fill {
        dst: Mem,
        byte: u8,
        bytes: u32,
    },
    FillDyn {
        dst: VReg,
        byte: Val,
        bytes: VReg,
    },
    Atomic {
        op: AtomicOp,
        dst: Option<VReg>,
        mem: Mem,
        val: Val,
        expected: Option<VReg>,
        w: Width,
    },
    Fence,
    Call {
        target: Target,
        args: Vec<Arg>,
        ret: Option<VReg>,
        /// Where the call is, when a stack is to show it.
        loc: Option<SrcLoc>,
    },
    Asm(Box<Asm>),
    // What ends a block.
    Jmp(BlockId),
    Branch {
        cc: Cond,
        a: Val,
        b: Val,
        w: Width,
        then_: BlockId,
        else_: BlockId,
    },
    FpBranch {
        cc: FpCond,
        a: VReg,
        b: VReg,
        w: FpWidth,
        then_: BlockId,
        else_: BlockId,
    },
    Ret(Option<VReg>),
    /// Stops the program: no path comes here.
    Trap,
}

/// A panic that a check goes to, whose arguments are as they were at the check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Site {
    pub target: Sym,
    pub args: Vec<SiteArg>,
    pub loc: Option<SrcLoc>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum SiteArg {
    /// Widened to 64 bits.
    Int(Val, Width, bool),
    Fp(VReg),
    Wide(u64),
    Addr(Sym),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Slot {
    pub size: u32,
    pub align: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct LirFn {
    pub name: String,
    pub asm: AsmAttrs,
    pub params: Vec<VReg>,
    /// Each virtual register's class.
    pub vregs: Vec<Class>,
    pub slots: Vec<Slot>,
    /// The first is where the function starts.
    pub blocks: Vec<Vec<Inst>>,
    pub sites: Vec<Site>,
}

impl LirFn {
    pub fn class(&self, v: VReg) -> Class {
        self.vregs[v.index()]
    }

    pub fn vreg(&mut self, class: Class) -> VReg {
        self.vregs.push(class);
        VReg(self.vregs.len() as u32 - 1)
    }

    pub fn slot(&mut self, size: u32, align: u32) -> SlotId {
        self.slots.push(Slot { size, align });
        SlotId(self.slots.len() as u32 - 1)
    }
}

/// How an instruction treats a register: every use is over before the first
/// definition is written.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Role {
    Use,
    Def,
}

/// Writes the walk over an instruction's registers for `&` and for `&mut`, and the one
/// over its addresses.
macro_rules! walk {
    ($name:ident, $mem:ident, $site:ident, $iter:ident, $mems:ident $(, $mutable:tt)?) => {
        fn $mem(m: &$($mutable)? Mem, f: &mut dyn FnMut(&$($mutable)? VReg, Role)) {
            if let Base::V(v) = &$($mutable)? m.base {
                f(v, Role::Use);
            }
            if let Some((v, _)) = &$($mutable)? m.index {
                f(v, Role::Use);
            }
        }

        impl Site {
            pub fn $site(&$($mutable)? self, f: &mut dyn FnMut(&$($mutable)? VReg, Role)) {
                for arg in self.args.$iter() {
                    match arg {
                        SiteArg::Int(Val::V(v), ..) | SiteArg::Fp(v) => f(v, Role::Use),
                        SiteArg::Int(..) | SiteArg::Wide(_) | SiteArg::Addr(_) => {}
                    }
                }
            }
        }

        impl Inst {
            pub fn $mems(&$($mutable)? self, f: &mut dyn FnMut(&$($mutable)? Mem)) {
                match self {
                    Inst::Load { mem, .. }
                    | Inst::LoadExt { mem, .. }
                    | Inst::Lea { mem, .. }
                    | Inst::Store { mem, .. }
                    | Inst::Atomic { mem, .. }
                    | Inst::Fill { dst: mem, .. }
                    | Inst::Call {
                        target: Target::Mem(mem),
                        ..
                    } => f(mem),
                    Inst::Copy { dst, src, .. } => {
                        f(dst);
                        f(src);
                    }
                    _ => {}
                }
            }

            /// Every register it names, uses first; a site's are not its own.
            pub fn $name(&$($mutable)? self, f: &mut dyn FnMut(&$($mutable)? VReg, Role)) {
                use Role::{Def, Use};
                macro_rules! val {
                    ($v:expr) => {
                        if let Val::V(v) = $v {
                            f(v, Use);
                        }
                    };
                }
                match self {
                    Inst::Mov { dst, src } => {
                        val!(src);
                        f(dst, Def);
                    }
                    Inst::MovImm64 { dst, .. } => f(dst, Def),
                    Inst::MovBits { dst, src, .. }
                    | Inst::Ext { dst, src, .. }
                    | Inst::FpConv { dst, src, .. }
                    | Inst::IntToFp { dst, src, .. }
                    | Inst::FpToInt { dst, src, .. } => {
                        f(src, Use);
                        f(dst, Def);
                    }
                    Inst::Load { dst, mem, .. }
                    | Inst::LoadExt { dst, mem, .. }
                    | Inst::Lea { dst, mem } => {
                        $mem(mem, f);
                        f(dst, Def);
                    }
                    Inst::Store { mem, src, .. } => {
                        $mem(mem, f);
                        val!(src);
                    }
                    Inst::Alu { dst, a, b, .. }
                    | Inst::Checked { dst, a, b, .. }
                    | Inst::Div { dst, a, b, .. }
                    | Inst::Set { dst, a, b, .. }
                    | Inst::Shift { dst, a, count: b, .. } => {
                        val!(a);
                        val!(b);
                        f(dst, Def);
                    }
                    Inst::Unary { dst, a, .. } | Inst::Sqrt { dst, a, .. } => {
                        f(a, Use);
                        f(dst, Def);
                    }
                    Inst::Guard { a, b, .. } | Inst::Branch { a, b, .. } => {
                        val!(a);
                        val!(b);
                    }
                    Inst::Fp { dst, a, b, .. } | Inst::FpSet { dst, a, b, .. } => {
                        f(a, Use);
                        f(b, Use);
                        f(dst, Def);
                    }
                    Inst::FpBranch { a, b, .. } => {
                        f(a, Use);
                        f(b, Use);
                    }
                    Inst::Copy { dst, src, .. } => {
                        $mem(dst, f);
                        $mem(src, f);
                    }
                    Inst::CopyDyn { dst, src, bytes, .. } => {
                        f(dst, Use);
                        f(src, Use);
                        f(bytes, Use);
                    }
                    Inst::Fill { dst, .. } => $mem(dst, f),
                    Inst::FillDyn { dst, byte, bytes } => {
                        f(dst, Use);
                        val!(byte);
                        f(bytes, Use);
                    }
                    Inst::Atomic {
                        dst,
                        mem,
                        val,
                        expected,
                        ..
                    } => {
                        $mem(mem, f);
                        val!(val);
                        if let Some(v) = expected {
                            f(v, Use);
                        }
                        if let Some(v) = dst {
                            f(v, Def);
                        }
                    }
                    Inst::Call {
                        target, args, ret, ..
                    } => {
                        match target {
                            Target::Sym(_) => {}
                            Target::Ptr(v) => f(v, Use),
                            Target::Mem(m) => $mem(m, f),
                        }
                        for arg in args.$iter() {
                            if let Arg::Val(v) = arg {
                                val!(v);
                            }
                        }
                        if let Some(v) = ret {
                            f(v, Def);
                        }
                    }
                    Inst::Asm(asm) => {
                        for (_, v) in asm.ins.$iter() {
                            f(v, Use);
                        }
                        for (_, v) in asm.outs.$iter() {
                            f(v, Def);
                        }
                    }
                    Inst::Ret(v) => {
                        if let Some(v) = v {
                            f(v, Use);
                        }
                    }
                    Inst::Fence | Inst::Jmp(_) | Inst::Trap => {}
                }
            }
        }
    };
}

walk!(walk, walk_mem, walk, iter, mems);
walk!(walk_mut, walk_mem_mut, walk_mut, iter_mut, mems_mut, mut);

/// A constant-size copy or fill up to this many bytes is moves through scratch
/// registers; a longer one is a string instruction, which takes `rdi` and `rsi`.
pub const INLINE_BYTES: u32 = 64;

impl Inst {
    /// Its registers, each with its role.
    pub fn regs(&self) -> Vec<(VReg, Role)> {
        let mut out = Vec::new();
        self.walk(&mut |v, role| out.push((*v, role)));
        out
    }

    /// Where it goes when its check fails.
    pub fn site(&self) -> Option<SiteId> {
        match self {
            Inst::Checked { site, .. } | Inst::Guard { site, .. } | Inst::FpToInt { site, .. } => {
                Some(*site)
            }
            _ => None,
        }
    }

    pub fn site_mut(&mut self) -> Option<&mut SiteId> {
        match self {
            Inst::Checked { site, .. } | Inst::Guard { site, .. } | Inst::FpToInt { site, .. } => {
                Some(site)
            }
            _ => None,
        }
    }

    pub fn ends_block(&self) -> bool {
        matches!(
            self,
            Inst::Jmp(_) | Inst::Branch { .. } | Inst::FpBranch { .. } | Inst::Ret(_) | Inst::Trap
        )
    }

    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Inst::Jmp(b) => vec![*b],
            Inst::Branch { then_, else_, .. } | Inst::FpBranch { then_, else_, .. } => {
                vec![*then_, *else_]
            }
            _ => Vec::new(),
        }
    }

    pub fn successors_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            Inst::Jmp(b) => vec![b],
            Inst::Branch { then_, else_, .. } | Inst::FpBranch { then_, else_, .. } => {
                vec![then_, else_]
            }
            _ => Vec::new(),
        }
    }

    /// Whether leaving it out changes nothing when its result is not read.
    pub fn is_pure(&self) -> bool {
        matches!(
            self,
            Inst::Mov { .. }
                | Inst::MovImm64 { .. }
                | Inst::MovBits { .. }
                | Inst::Ext { .. }
                | Inst::Lea { .. }
                | Inst::Alu { .. }
                | Inst::Unary { .. }
                | Inst::Shift { .. }
                | Inst::Set { .. }
                | Inst::Fp { .. }
                | Inst::Sqrt { .. }
                | Inst::FpSet { .. }
                | Inst::FpConv { .. }
                | Inst::IntToFp { .. }
        )
    }

    /// The general registers it destroys beside the ones never allocated, and
    /// whether every register that a callee need not save goes.
    pub fn clobbers(&self) -> (Vec<Reg>, bool) {
        match self {
            Inst::Call { .. } => (Vec::new(), true),
            Inst::Copy { bytes, .. } if *bytes > INLINE_BYTES => (vec![Reg::Si, Reg::Di], false),
            Inst::Fill { bytes, .. } if *bytes > INLINE_BYTES => (vec![Reg::Di], false),
            Inst::CopyDyn { .. } => (vec![Reg::Si, Reg::Di], false),
            Inst::FillDyn { .. } => (vec![Reg::Di], false),
            Inst::Asm(asm) => {
                let all = (asm.ins.iter().map(|i| i.0))
                    .chain(asm.outs.iter().map(|o| o.0))
                    .chain(asm.clobbers.iter().copied());
                let mut regs: Vec<Reg> = all.filter_map(Phys::reg).collect();
                regs.sort_unstable();
                regs.dedup();
                (regs, false)
            }
            _ => (Vec::new(), false),
        }
    }

    /// The SSE registers an `asm` names.
    pub fn xmm_clobbers(&self) -> Vec<Xmm> {
        let Inst::Asm(asm) = self else {
            return Vec::new();
        };
        let all = (asm.ins.iter().map(|i| i.0))
            .chain(asm.outs.iter().map(|o| o.0))
            .chain(asm.clobbers.iter().copied());
        all.filter_map(|p| match p {
            Phys::X(x) => Some(x),
            _ => None,
        })
        .collect()
    }
}
