//! The instructions the table has forms of, by their Intel names.

use crate::operand::Cond;

/// Generates [`Mnemonic`] from one entry per instruction. The conditional ones follow
/// from [`Cond`].
macro_rules! mnemonics {
    ($($variant:ident $name:literal)*) => {
        /// An instruction by its Intel name. Two names stand for two instructions each:
        /// `movsd` and `cmpsd` are string instructions with no operands ([`Mnemonic::Movsd`])
        /// and SSE2 ones with operands ([`Mnemonic::MovsdX`]).
        #[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
        pub enum Mnemonic {
            $($variant,)*
            J(Cond),
            Set(Cond),
            Cmov(Cond),
        }

        const PLAIN: &[(&str, Mnemonic)] = &[$(($name, Mnemonic::$variant),)*];

        impl Mnemonic {
            /// The name in Intel syntax, of the several spellings the one `objdump` prints.
            pub const fn name(self) -> &'static str {
                match self {
                    $(Mnemonic::$variant => $name,)*
                    Mnemonic::J(cc) => J[cc as usize],
                    Mnemonic::Set(cc) => SET[cc as usize],
                    Mnemonic::Cmov(cc) => CMOV[cc as usize],
                }
            }
        }
    };
}

mnemonics! {
    // Arithmetic and logic.
    Add "add" Adc "adc" Sub "sub" Sbb "sbb" And "and" Or "or" Xor "xor" Cmp "cmp" Test "test"
    Inc "inc" Dec "dec" Neg "neg" Not "not" Mul "mul" Imul "imul" Div "div" Idiv "idiv" Lea "lea"
    Cbw "cbw" Cwde "cwde" Cdqe "cdqe" Cwd "cwd" Cdq "cdq" Cqo "cqo"
    Daa "daa" Das "das" Aaa "aaa" Aas "aas" Aam "aam" Aad "aad"
    Xadd "xadd" Cmpxchg "cmpxchg" Cmpxchg8b "cmpxchg8b" Cmpxchg16b "cmpxchg16b" Bswap "bswap"
    // Shifts and bits.
    Rol "rol" Ror "ror" Rcl "rcl" Rcr "rcr" Shl "shl" Shr "shr" Sar "sar" Shld "shld" Shrd "shrd"
    Bt "bt" Bts "bts" Btr "btr" Btc "btc" Bsf "bsf" Bsr "bsr" Popcnt "popcnt"
    // Data movement.
    Mov "mov" Movabs "movabs" Movzx "movzx" Movsx "movsx" Movsxd "movsxd" Xchg "xchg" Xlat "xlat"
    Lahf "lahf" Sahf "sahf" Lds "lds" Les "les" Lss "lss" Lfs "lfs" Lgs "lgs"
    // The stack.
    Push "push" Pushw "pushw" Pushd "pushd" Pop "pop"
    Pusha "pusha" Pushaw "pushaw" Pushad "pushad" Popa "popa" Popaw "popaw" Popad "popad"
    Pushf "pushf" Pushfw "pushfw" Pushfd "pushfd" Pushfq "pushfq"
    Popf "popf" Popfw "popfw" Popfd "popfd" Popfq "popfq" Enter "enter" Leave "leave"
    // Control flow.
    Jmp "jmp" Jmpd "jmpd" Call "call" Calld "calld" Ret "ret" Retf "retf" Retfd "retfd" Retfq "retfq"
    Loop "loop" Loope "loope" Loopne "loopne" Jcxz "jcxz" Jecxz "jecxz" Jrcxz "jrcxz"
    Int "int" Int3 "int3" Into "into" Bound "bound" Ud2 "ud2"
    Iret "iret" Iretw "iretw" Iretd "iretd" Iretq "iretq"
    Syscall "syscall" Sysretd "sysretd" Sysretq "sysretq" Sysenter "sysenter" Sysexit "sysexit"
    // Strings.
    Movsb "movsb" Movsw "movsw" Movsd "movsd" Movsq "movsq"
    Cmpsb "cmpsb" Cmpsw "cmpsw" Cmpsd "cmpsd" Cmpsq "cmpsq"
    Scasb "scasb" Scasw "scasw" Scasd "scasd" Scasq "scasq"
    Lodsb "lodsb" Lodsw "lodsw" Lodsd "lodsd" Lodsq "lodsq"
    Stosb "stosb" Stosw "stosw" Stosd "stosd" Stosq "stosq"
    Insb "insb" Insw "insw" Insd "insd" Outsb "outsb" Outsw "outsw" Outsd "outsd"
    // Flags, ports and the system.
    Cmc "cmc" Clc "clc" Stc "stc" Cli "cli" Sti "sti" Cld "cld" Std "std"
    In "in" Out "out" Hlt "hlt" Nop "nop" Pause "pause"
    Lgdt "lgdt" Lgdtd "lgdtd" Lidt "lidt" Lidtd "lidtd"
    Sgdt "sgdt" Sgdtd "sgdtd" Sidt "sidt" Sidtd "sidtd"
    Lldt "lldt" Sldt "sldt" Ltr "ltr" Str "str" Lmsw "lmsw" Smsw "smsw"
    Lar "lar" Lsl "lsl" Verr "verr" Verw "verw" Arpl "arpl" Clts "clts"
    Invd "invd" Wbinvd "wbinvd" Invlpg "invlpg"
    Cpuid "cpuid" Rdtsc "rdtsc" Rdmsr "rdmsr" Wrmsr "wrmsr" Swapgs "swapgs"
    // Scalar SSE and SSE2, and what goes with them.
    Movss "movss" MovsdX "movsd" Movd "movd" Movq "movq"
    Addss "addss" Addsd "addsd" Subss "subss" Subsd "subsd" Mulss "mulss" Mulsd "mulsd"
    Divss "divss" Divsd "divsd" Minss "minss" Minsd "minsd" Maxss "maxss" Maxsd "maxsd"
    Sqrtss "sqrtss" Sqrtsd "sqrtsd" Rcpss "rcpss" Rsqrtss "rsqrtss" Cmpss "cmpss" CmpsdX "cmpsd"
    Comiss "comiss" Comisd "comisd" Ucomiss "ucomiss" Ucomisd "ucomisd"
    Cvtss2sd "cvtss2sd" Cvtsd2ss "cvtsd2ss" Cvtsi2ss "cvtsi2ss" Cvtsi2sd "cvtsi2sd"
    Cvtss2si "cvtss2si" Cvtsd2si "cvtsd2si" Cvttss2si "cvttss2si" Cvttsd2si "cvttsd2si"
    Ldmxcsr "ldmxcsr" Stmxcsr "stmxcsr" Fxsave "fxsave" Fxrstor "fxrstor"
    Fxsave64 "fxsave64" Fxrstor64 "fxrstor64"
    Sfence "sfence" Lfence "lfence" Mfence "mfence" Clflush "clflush" Movnti "movnti"
    Prefetchnta "prefetchnta" Prefetcht0 "prefetcht0" Prefetcht1 "prefetcht1" Prefetcht2 "prefetcht2"
    // x87, to probe the unit and to switch contexts.
    Fninit "fninit" Fnstsw "fnstsw" Fnstcw "fnstcw" Fnsave "fnsave" Frstor "frstor" Fwait "fwait"
    // x87 arithmetic.
    Fld "fld" Fst "fst" Fstp "fstp" Fild "fild" Fist "fist" Fistp "fistp" Fbld "fbld" Fbstp "fbstp"
    Fadd "fadd" Fmul "fmul" Fcom "fcom" Fcomp "fcomp" Fsub "fsub" Fsubr "fsubr" Fdiv "fdiv" Fdivr "fdivr"
    Faddp "faddp" Fmulp "fmulp" Fsubp "fsubp" Fsubrp "fsubrp" Fdivp "fdivp" Fdivrp "fdivrp"
    Fiadd "fiadd" Fimul "fimul" Ficom "ficom" Ficomp "ficomp"
    Fisub "fisub" Fisubr "fisubr" Fidiv "fidiv" Fidivr "fidivr"
    Fcompp "fcompp" Fucom "fucom" Fucomp "fucomp" Fucompp "fucompp"
    Fcomi "fcomi" Fcomip "fcomip" Fucomi "fucomi" Fucomip "fucomip"
    Fcmovb "fcmovb" Fcmove "fcmove" Fcmovbe "fcmovbe" Fcmovu "fcmovu"
    Fcmovnb "fcmovnb" Fcmovne "fcmovne" Fcmovnbe "fcmovnbe" Fcmovnu "fcmovnu"
    Fxch "fxch" Ffree "ffree" Fnop "fnop" Fincstp "fincstp" Fdecstp "fdecstp"
    Fchs "fchs" Fabs "fabs" Ftst "ftst" Fxam "fxam" Fsqrt "fsqrt" Frndint "frndint" Fscale "fscale"
    Fprem "fprem" Fprem1 "fprem1" Fxtract "fxtract"
    Fld1 "fld1" Fldl2t "fldl2t" Fldl2e "fldl2e" Fldpi "fldpi" Fldlg2 "fldlg2" Fldln2 "fldln2" Fldz "fldz"
    F2xm1 "f2xm1" Fyl2x "fyl2x" Fyl2xp1 "fyl2xp1" Fptan "fptan" Fpatan "fpatan"
    Fsin "fsin" Fcos "fcos" Fsincos "fsincos"
    Fldcw "fldcw" Fnclex "fnclex" Fldenv "fldenv" Fnstenv "fnstenv"
}

macro_rules! per_condition {
    ($prefix:literal) => {
        [
            concat!($prefix, "o"),
            concat!($prefix, "no"),
            concat!($prefix, "b"),
            concat!($prefix, "ae"),
            concat!($prefix, "e"),
            concat!($prefix, "ne"),
            concat!($prefix, "be"),
            concat!($prefix, "a"),
            concat!($prefix, "s"),
            concat!($prefix, "ns"),
            concat!($prefix, "p"),
            concat!($prefix, "np"),
            concat!($prefix, "l"),
            concat!($prefix, "ge"),
            concat!($prefix, "le"),
            concat!($prefix, "g"),
        ]
    };
}

const J: [&str; 16] = per_condition!("j");
const SET: [&str; 16] = per_condition!("set");
const CMOV: [&str; 16] = per_condition!("cmov");

/// The other spellings of a condition.
const CONDITIONS: [(&str, Cond); 14] = [
    ("z", Cond::E),
    ("nz", Cond::Ne),
    ("c", Cond::B),
    ("nc", Cond::Ae),
    ("nae", Cond::B),
    ("nb", Cond::Ae),
    ("na", Cond::Be),
    ("nbe", Cond::A),
    ("pe", Cond::P),
    ("po", Cond::Np),
    ("nge", Cond::L),
    ("nl", Cond::Ge),
    ("ng", Cond::Le),
    ("nle", Cond::G),
];

/// The other spellings of an instruction.
const ALIASES: [(&str, Mnemonic); 5] = [
    ("sal", Mnemonic::Shl),
    ("loopz", Mnemonic::Loope),
    ("loopnz", Mnemonic::Loopne),
    ("xlatb", Mnemonic::Xlat),
    ("wait", Mnemonic::Fwait),
];

impl Mnemonic {
    /// The instruction spelled `name`, in lower case, with so many operands, which
    /// only tell the two `movsd` and the two `cmpsd` apart.
    pub fn from_name(name: &str, operands: usize) -> Option<Mnemonic> {
        match name {
            "movsd" if operands > 0 => return Some(Mnemonic::MovsdX),
            "cmpsd" if operands > 0 => return Some(Mnemonic::CmpsdX),
            _ => {}
        }
        (PLAIN.iter().chain(&ALIASES))
            .find(|&&(spelling, _)| spelling == name)
            .map(|&(_, m)| m)
            .or_else(|| {
                let of = |prefix, m: fn(Cond) -> Mnemonic| {
                    Some(m(condition(name.strip_prefix(prefix)?)?))
                };
                of("cmov", Mnemonic::Cmov)
                    .or_else(|| of("set", Mnemonic::Set))
                    .or_else(|| of("j", Mnemonic::J))
            })
    }

    /// Every spelling [`Mnemonic::from_name`] knows but the rarer ones of a condition,
    /// for "did you mean".
    pub fn names() -> impl Iterator<Item = &'static str> {
        (PLAIN.iter().chain(&ALIASES))
            .map(|&(name, _)| name)
            .chain(J)
            .chain(SET)
            .chain(CMOV)
    }

    /// Whether `lock` may stand before it when it writes memory.
    pub(crate) fn lockable(self) -> bool {
        use Mnemonic::*;
        matches!(
            self,
            Add | Adc
                | And
                | Btc
                | Btr
                | Bts
                | Cmpxchg
                | Cmpxchg8b
                | Cmpxchg16b
                | Dec
                | Inc
                | Neg
                | Not
                | Or
                | Sbb
                | Sub
                | Xadd
                | Xchg
                | Xor
        )
    }

    /// Whether `repne` means something before it.
    pub(crate) fn compares_strings(self) -> bool {
        use Mnemonic::*;
        matches!(
            self,
            Cmpsb | Cmpsw | Cmpsd | Cmpsq | Scasb | Scasw | Scasd | Scasq
        )
    }

    /// Whether `rep` may stand before it.
    pub(crate) fn repeats(self) -> bool {
        use Mnemonic::*;
        self.compares_strings()
            || matches!(
                self,
                Movsb
                    | Movsw
                    | Movsd
                    | Movsq
                    | Lodsb
                    | Lodsw
                    | Lodsd
                    | Lodsq
                    | Stosb
                    | Stosw
                    | Stosd
                    | Stosq
                    | Insb
                    | Insw
                    | Insd
                    | Outsb
                    | Outsw
                    | Outsd
            )
    }
}

fn condition(suffix: &str) -> Option<Cond> {
    let first = Cond::ALL
        .into_iter()
        .find(|&cc| &J[cc as usize][1..] == suffix);
    first.or_else(|| {
        CONDITIONS
            .iter()
            .find(|&&(spelling, _)| spelling == suffix)
            .map(|&(_, cc)| cc)
    })
}
