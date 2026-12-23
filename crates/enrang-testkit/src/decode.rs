//! A test-only decoder of x86 machine code (TESTING 10, 15.1 and 15.4).
//!
//! It exists to contradict the compiler, so it shares nothing with `enrang-x86`:
//! `TABLE` was written from the opcode maps of the Intel and AMD manuals, in their
//! notation, and so was the feature each row needs. It covers the 80386 through
//! SSE4.2 with POPCNT, the x87, MMX, 3DNow! and the system instructions. AVX and
//! everything after SSE4.2 is not covered and does not decode.
//!
//! It is stricter than a processor. Bytes decode only when the manuals give them
//! one meaning on every processor: a reserved prefix, a `LOCK` that would fault,
//! and an encoding that Intel and AMD execute differently are all errors, because
//! none of them can be what a compiler meant.

use std::collections::BTreeSet;
use std::fmt::{self, Write};
use std::sync::OnceLock;

/// The mode the processor runs the code in, which fixes the default sizes.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Mode {
    Bits16,
    Bits32,
    Bits64,
}

impl Mode {
    pub const ALL: [Mode; 3] = [Mode::Bits16, Mode::Bits32, Mode::Bits64];

    pub const fn bits(self) -> u8 {
        match self {
            Mode::Bits16 => 16,
            Mode::Bits32 => 32,
            Mode::Bits64 => 64,
        }
    }
}

/// Every feature the table names. The first 28 are those of ARCHITECTURE 7.14, in
/// its spelling. The rest mark instructions that no `--cpu` level provides, and are
/// spelled as Linux does in `/proc/cpuinfo` where it has a name.
const FEATURE_NAMES: [&str; 39] = [
    "fpu",
    "cpuid",
    "bswap",
    "cmpxchg",
    "xadd",
    "cmpxchg8b",
    "rdtsc",
    "msr",
    "cr4",
    "cmov",
    "fcomi",
    "mmx",
    "3dnow",
    "sse",
    "sse2",
    "sse3",
    "ssse3",
    "sse4.1",
    "sse4.2",
    "popcnt",
    "fxsave",
    "nopl",
    "pae",
    "nx",
    "lm",
    "invlpg",
    "ud2",
    "ia32",
    "3dnowext",
    "clflush",
    "cx16",
    "lahf_lm",
    "monitor",
    "rdpmc",
    "rdtscp",
    "sep",
    "smm",
    "syscall",
    "testregs",
];

/// A set of processor features, by name.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Default)]
pub struct Features(u64);

impl Features {
    pub const NONE: Features = Features(0);

    /// The features of a list separated by spaces, which is how `enrang-target`
    /// prints a set. The error is the first name that is not a feature.
    pub fn parse(names: &str) -> Result<Features, String> {
        let mut set = Features::NONE;
        for name in names.split_whitespace() {
            match FEATURE_NAMES.iter().position(|&known| known == name) {
                Some(bit) => set.0 |= 1 << bit,
                None => return Err(format!("`{name}` is not a feature the decoder knows")),
            }
        }
        Ok(set)
    }

    /// [`Features::parse`] for a list written in a test.
    ///
    /// # Panics
    ///
    /// If a name is not a feature.
    pub fn of(names: &str) -> Features {
        Features::parse(names).unwrap_or_else(|error| panic!("{error}"))
    }

    pub const fn union(self, other: Features) -> Features {
        Features(self.0 | other.0)
    }

    /// The features of `needed` that this set lacks.
    pub const fn missing(self, needed: Features) -> Features {
        Features(needed.0 & !self.0)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub fn names(self) -> impl Iterator<Item = &'static str> {
        (0..FEATURE_NAMES.len())
            .filter(move |bit| self.0 >> bit & 1 != 0)
            .map(|bit| FEATURE_NAMES[bit])
    }
}

/// The names, separated by spaces.
impl fmt::Display for Features {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.names().collect::<Vec<_>>().join(" "))
    }
}

impl fmt::Debug for Features {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Features({self})")
    }
}

/// The instruction table: one row per form, or per run of forms.
///
/// A row is an encoding, the names, the operands (`-` for none), and then features
/// and flags. The encoding is written as the manuals write it:
///
/// - `66`, `F3`, `F2` first is a mandatory prefix, and `NP` is its required absence.
///   `MX` stands for two rows, `NP` on MMX registers and `66` on XMM registers, and
///   `FP` for four, the packed and scalar forms of a floating-point instruction.
///   Both put the operands where the row has `*`.
/// - `0F`, `0F38`, `0F3A` is the opcode map. `0F0F` is that of 3DNow!, whose opcode
///   byte comes last.
/// - The opcode byte, with `+r` when its low three bits are a register, or `+1` or
///   `+8` when the row's names are at opcodes that far apart.
/// - `/2` is the opcode extension in ModRM, `/0+` a row with one name for each, `mem`
///   or `reg` the only kind of ModRM operand allowed, `=E8` the whole ModRM byte, and
///   `=E8+` one name for each byte from there.
///
/// Names that depend on the operand size are written `16|32|64`. The operand codes
/// are those of the manuals' opcode maps, and `Arg::parse` has their meaning.
///
/// Flags: `no64` and `only64` limit the row to modes, `d64` makes 64 bits the default
/// operand size of long mode, `f64` marks a near branch, whose operand size in long
/// mode is always 64 bits, and `asz` picks the name by the address size. A one-byte
/// opcode with `ia32` is not in the 8086 set; every other map is outside it anyway.
const TABLE: &str = "
00 +8           {alu}                       Eb,Gb
01 +8           {alu}                       Ev,Gv
02 +8           {alu}                       Gb,Eb
03 +8           {alu}                       Gv,Ev
04 +8           {alu}                       AL,Ib
05 +8           {alu}                       rAX,Iz
06              push                        ES          no64
0E              push                        CS          no64
16              push                        SS          no64
1E              push                        DS          no64
07              pop                         ES          no64
17              pop                         SS          no64
1F              pop                         DS          no64
27              daa                         -           no64
2F              das                         -           no64
37              aaa                         -           no64
3F              aas                         -           no64
40 +r           inc                         Zv          no64
48 +r           dec                         Zv          no64
50 +r           push                        Zv          d64
58 +r           pop                         Zv          d64
60              pusha|pushad                -           no64 ia32
61              popa|popad                  -           no64 ia32
62 mem          bound                       Gv,Ma       no64 ia32
63              arpl                        Ew,Gw       no64 ia32
63              movsxd                      Gv,Ez       only64
68              push                        Iz          d64 ia32
69              imul                        Gv,Ev,Iz    ia32
6A              push                        Is          d64 ia32
6B              imul                        Gv,Ev,Is    ia32
6C              ins                         Yb,DX       ia32
6D              ins                         Yz,DX       ia32
6E              outs                        DX,Xb       ia32
6F              outs                        DX,Xz       ia32
70 +1           j{cc}                       Jb          f64
80 /0+          {alu}                       Eb,Ib
81 /0+          {alu}                       Ev,Iz
82 /0+          {alu}                       Eb,Ib       no64
83 /0+          {alu}                       Ev,Is
84              test                        Eb,Gb
85              test                        Ev,Gv
86              xchg                        Eb,Gb
87              xchg                        Ev,Gv
88              mov                         Eb,Gb
89              mov                         Ev,Gv
8A              mov                         Gb,Eb
8B              mov                         Gv,Ev
8C reg          mov                         Rv,S
8C mem          mov                         Mw,S
8D mem          lea                         Gv,M
8E              mov                         S,Ew
8F /0           pop                         Ev          d64
90 +r           xchg                        Zv,rAX
98              cbw|cwde|cdqe               -
99              cwd|cdq|cqo                 -
9A              call                        Ap          no64
9B              fwait                       -           fpu
9C              pushf|pushfd|pushfq         -           d64
9D              popf|popfd|popfq            -           d64
9E              sahf                        -
9F              lahf                        -
A0              mov                         AL,Ob
A1              mov                         rAX,Ov
A2              mov                         Ob,AL
A3              mov                         Ov,rAX
A4              movs                        Yb,Xb
A5              movs                        Yv,Xv
A6              cmps                        Xb,Yb
A7              cmps                        Xv,Yv
A8              test                        AL,Ib
A9              test                        rAX,Iz
AA              stos                        Yb,AL
AB              stos                        Yv,rAX
AC              lods                        AL,Xb
AD              lods                        rAX,Xv
AE              scas                        AL,Yb
AF              scas                        rAX,Yv
B0 +r           mov                         Zb,Ib
B8 +r           mov                         Zv,Iv
C0 /0+          {shift}                     Eb,Ib       ia32
C1 /0+          {shift}                     Ev,Ib       ia32
C2              ret                         Iw          f64
C3              ret                         -           f64
C4 mem          les                         Gv,Mp       no64
C5 mem          lds                         Gv,Mp       no64
C6 /0           mov                         Eb,Ib
C7 /0           mov                         Ev,Iz
C8              enter                       Iw,Ib       d64 ia32
C9              leave                       -           d64 ia32
CA              retf                        Iw
CB              retf                        -
CC              int3                        -
CD              int                         Ib
CE              into                        -           no64
CF              iret|iretd|iretq            -
D0 /0+          {shift}                     Eb,1
D1 /0+          {shift}                     Ev,1
D2 /0+          {shift}                     Eb,CL
D3 /0+          {shift}                     Ev,CL
D4              aam                         Ib          no64
D5              aad                         Ib          no64
D7              xlat                        Bb
E0 +1           loopne/loope/loop           Jb          f64
E3              jcxz|jecxz|jrcxz            Jb          f64 asz
E4              in                          AL,Ib
E5              in                          eAX,Ib
E6              out                         Ib,AL
E7              out                         Ib,eAX
E8              call                        Jz          f64
E9              jmp                         Jz          f64
EA              jmp                         Ap          no64
EB              jmp                         Jb          f64
EC              in                          AL,DX
ED              in                          eAX,DX
EE              out                         DX,AL
EF              out                         DX,eAX
F1              int1                        -           ia32
F4              hlt                         -
F5              cmc                         -
F6 /0           test                        Eb,Ib
F6 /1           test                        Eb,Ib
F6 /2           not                         Eb
F6 /3           neg                         Eb
F6 /4           mul                         Eb
F6 /5           imul                        Eb
F6 /6           div                         Eb
F6 /7           idiv                        Eb
F7 /0           test                        Ev,Iz
F7 /1           test                        Ev,Iz
F7 /2           not                         Ev
F7 /3           neg                         Ev
F7 /4           mul                         Ev
F7 /5           imul                        Ev
F7 /6           div                         Ev
F7 /7           idiv                        Ev
F8 +1           clc/stc/cli/sti/cld/std     -
FE /0+          inc/dec                     Eb
FF /0+          inc/dec                     Ev
FF /2           call                        Ev          f64
FF /3 mem       call                        Mp
FF /4           jmp                         Ev          f64
FF /5 mem       jmp                         Mp
FF /6           push                        Ev          d64

D8 mem /0+      {farith}                    Md          fpu
D8 reg /0+      fadd/fmul                   ST,STi      fpu
D8 reg /2+      fcom/fcomp                  STi         fpu
D8 reg /4+      fsub/fsubr/fdiv/fdivr       ST,STi      fpu
D9 mem /0       fld                         Md          fpu
D9 mem /2       fst                         Md          fpu
D9 mem /3       fstp                        Md          fpu
D9 mem /4       fldenv                      M           fpu
D9 mem /5       fldcw                       Mw          fpu
D9 mem /6       fnstenv                     M           fpu
D9 mem /7       fnstcw                      Mw          fpu
D9 reg /0       fld                         STi         fpu
D9 reg /1       fxch                        STi         fpu
D9 =D0          fnop                        -           fpu
D9 =E0          fchs                        -           fpu
D9 =E1          fabs                        -           fpu
D9 =E4          ftst                        -           fpu
D9 =E5          fxam                        -           fpu
D9 =E8+         fld1/fldl2t/fldl2e/fldpi/fldlg2/fldln2/fldz - fpu
D9 =F0+         f2xm1/fyl2x/fptan/fpatan/fxtract/fprem1/fdecstp/fincstp - fpu
D9 =F8+         fprem/fyl2xp1/fsqrt/fsincos/frndint/fscale/fsin/fcos - fpu
DA mem /0+      {fiarith}                   Md          fpu
DA reg /0+      fcmovb/fcmove/fcmovbe/fcmovu ST,STi     fpu cmov
DA =E9          fucompp                     -           fpu
DB mem /0       fild                        Md          fpu
DB mem /1       fisttp                      Md          fpu sse3
DB mem /2       fist                        Md          fpu
DB mem /3       fistp                       Md          fpu
DB mem /5       fld                         Mt          fpu
DB mem /7       fstp                        Mt          fpu
DB reg /0+      fcmovnb/fcmovne/fcmovnbe/fcmovnu ST,STi fpu cmov
DB =E2          fnclex                      -           fpu
DB =E3          fninit                      -           fpu
DB reg /5       fucomi                      ST,STi      fpu fcomi
DB reg /6       fcomi                       ST,STi      fpu fcomi
DC mem /0+      {farith}                    Mq          fpu
DC reg /0       fadd                        STi,ST      fpu
DC reg /1       fmul                        STi,ST      fpu
DC reg /4       fsubr                       STi,ST      fpu
DC reg /5       fsub                        STi,ST      fpu
DC reg /6       fdivr                       STi,ST      fpu
DC reg /7       fdiv                        STi,ST      fpu
DD mem /0       fld                         Mq          fpu
DD mem /1       fisttp                      Mq          fpu sse3
DD mem /2       fst                         Mq          fpu
DD mem /3       fstp                        Mq          fpu
DD mem /4       frstor                      M           fpu
DD mem /6       fnsave                      M           fpu
DD mem /7       fnstsw                      Mw          fpu
DD reg /0       ffree                       STi         fpu
DD reg /2       fst                         STi         fpu
DD reg /3       fstp                        STi         fpu
DD reg /4       fucom                       STi         fpu
DD reg /5       fucomp                      STi         fpu
DE mem /0+      {fiarith}                   Mw          fpu
DE reg /0       faddp                       STi,ST      fpu
DE reg /1       fmulp                       STi,ST      fpu
DE =D9          fcompp                      -           fpu
DE reg /4       fsubrp                      STi,ST      fpu
DE reg /5       fsubp                       STi,ST      fpu
DE reg /6       fdivrp                      STi,ST      fpu
DE reg /7       fdivp                       STi,ST      fpu
DF mem /0       fild                        Mw          fpu
DF mem /1       fisttp                      Mw          fpu sse3
DF mem /2       fist                        Mw          fpu
DF mem /3       fistp                       Mw          fpu
DF mem /4       fbld                        Mt          fpu
DF mem /5       fild                        Mq          fpu
DF mem /6       fbstp                       Mt          fpu
DF mem /7       fistp                       Mq          fpu
DF =E0          fnstsw                      AX          fpu
DF reg /5       fucomip                     ST,STi      fpu fcomi
DF reg /6       fcomip                      ST,STi      fpu fcomi

0F 00 reg /0+   sldt/str                    Rv
0F 00 mem /0+   sldt/str                    Mw
0F 00 /2        lldt                        Ew
0F 00 /3        ltr                         Ew
0F 00 /4        verr                        Ew
0F 00 /5        verw                        Ew
0F 01 mem /0+   sgdt/sidt/lgdt/lidt         Ms
0F 01 reg /4    smsw                        Rv
0F 01 mem /4    smsw                        Mw
0F 01 /6        lmsw                        Ew
0F 01 mem /7    invlpg                      Mb          invlpg
0F 01 =C8       monitor                     -           monitor
0F 01 =C9       mwait                       -           monitor
0F 01 =F8       swapgs                      -           only64
0F 01 =F9       rdtscp                      -           rdtscp
0F 02           lar                         Gv,Ew
0F 03           lsl                         Gv,Ew
0F 05           syscall                     -           syscall
0F 06           clts                        -
0F 07           sysret                      -           syscall
0F 08           invd                        -           invlpg
NP 0F 09        wbinvd                      -           invlpg
0F 0B           ud2                         -           ud2
0F 0D mem /0    prefetch                    Mb          3dnow
0F 0D mem /1    prefetchw                   Mb          3dnow
0F 0E           femms                       -           3dnow
0F 18 mem /0+   prefetchnta/prefetcht0/prefetcht1/prefetcht2 Mb sse
F3 0F 1E =FA    endbr64                     -           nopl
F3 0F 1E =FB    endbr32                     -           nopl
0F 1F /0        nop                         Ev          nopl
0F 20           mov                         Rn,C
0F 21           mov                         Rn,D
0F 22           mov                         C,Rn
0F 23           mov                         D,Rn
0F 24           mov                         Rn,T        no64 testregs
0F 26           mov                         T,Rn        no64 testregs
0F 30           wrmsr                       -           msr
0F 31           rdtsc                       -           rdtsc
0F 32           rdmsr                       -           msr
0F 33           rdpmc                       -           rdpmc
0F 34           sysenter                    -           sep
0F 35           sysexit                     -           sep
0F 40 +1        cmov{cc}                    Gv,Ev       cmov
0F 80 +1        j{cc}                       Jz          f64
0F 90 +1        set{cc}                     Eb
0F A0           push                        FS          d64
0F A1           pop                         FS          d64
0F A2           cpuid                       -           cpuid
0F A3           bt                          Ev,Gv
0F A4           shld                        Ev,Gv,Ib
0F A5           shld                        Ev,Gv,CL
0F A8           push                        GS          d64
0F A9           pop                         GS          d64
0F AA           rsm                         -           smm
0F AB           bts                         Ev,Gv
0F AC           shrd                        Ev,Gv,Ib
0F AD           shrd                        Ev,Gv,CL
NP 0F AE mem /0 fxsave|fxsave|fxsave64      M           fxsave
NP 0F AE mem /1 fxrstor|fxrstor|fxrstor64   M           fxsave
NP 0F AE mem /2 ldmxcsr                     Md          sse
NP 0F AE mem /3 stmxcsr                     Md          sse
NP 0F AE mem /7 clflush                     Mb          clflush
NP 0F AE =E8    lfence                      -           sse2
NP 0F AE =F0    mfence                      -           sse2
NP 0F AE =F8    sfence                      -           sse
0F AF           imul                        Gv,Ev
0F B0           cmpxchg                     Eb,Gb       cmpxchg
0F B1           cmpxchg                     Ev,Gv       cmpxchg
0F B2 mem       lss                         Gv,Mp
0F B3           btr                         Ev,Gv
0F B4 mem       lfs                         Gv,Mp
0F B5 mem       lgs                         Gv,Mp
0F B6           movzx                       Gv,Eb
0F B7           movzx                       Gv,Ew
F3 0F B8        popcnt                      Gv,Ev       popcnt
0F B9           ud1                         Gv,Ev       ud2
0F BA /4        bt                          Ev,Ib
0F BA /5        bts                         Ev,Ib
0F BA /6        btr                         Ev,Ib
0F BA /7        btc                         Ev,Ib
0F BB           btc                         Ev,Gv
0F BC           bsf                         Gv,Ev
0F BD           bsr                         Gv,Ev
0F BE           movsx                       Gv,Eb
0F BF           movsx                       Gv,Ew
0F C0           xadd                        Eb,Gb       xadd
0F C1           xadd                        Ev,Gv       xadd
0F C7 mem /1    cmpxchg8b|cmpxchg8b|cmpxchg16b Mo       cmpxchg8b
0F C8 +r        bswap                       Zv          bswap
0F FF           ud0                         Gv,Ev       ud2

NP 0F 10        movups                      V,Wx        sse
66 0F 10        movupd                      V,Wx        sse2
F3 0F 10        movss                       V,Wd        sse
F2 0F 10        movsd                       V,Wq        sse2
NP 0F 11        movups                      Wx,V        sse
66 0F 11        movupd                      Wx,V        sse2
F3 0F 11        movss                       Wd,V        sse
F2 0F 11        movsd                       Wq,V        sse2
NP 0F 12 mem    movlps                      V,Mq        sse
NP 0F 12 reg    movhlps                     V,U         sse
66 0F 12 mem    movlpd                      V,Mq        sse2
F3 0F 12        movsldup                    V,Wx        sse3
F2 0F 12        movddup                     V,Wq        sse3
NP 0F 13 mem    movlps                      Mq,V        sse
66 0F 13 mem    movlpd                      Mq,V        sse2
NP 0F 14        unpcklps                    V,Wx        sse
66 0F 14        unpcklpd                    V,Wx        sse2
NP 0F 15        unpckhps                    V,Wx        sse
66 0F 15        unpckhpd                    V,Wx        sse2
NP 0F 16 mem    movhps                      V,Mq        sse
NP 0F 16 reg    movlhps                     V,U         sse
66 0F 16 mem    movhpd                      V,Mq        sse2
F3 0F 16        movshdup                    V,Wx        sse3
NP 0F 17 mem    movhps                      Mq,V        sse
66 0F 17 mem    movhpd                      Mq,V        sse2
NP 0F 28        movaps                      V,Wx        sse
66 0F 28        movapd                      V,Wx        sse2
NP 0F 29        movaps                      Wx,V        sse
66 0F 29        movapd                      Wx,V        sse2
NP 0F 2A        cvtpi2ps                    V,Qq        sse
66 0F 2A        cvtpi2pd                    V,Qq        sse2
F3 0F 2A        cvtsi2ss                    V,Ey        sse
F2 0F 2A        cvtsi2sd                    V,Ey        sse2
NP 0F 2B mem    movntps                     Mx,V        sse
66 0F 2B mem    movntpd                     Mx,V        sse2
NP 0F 2C        cvttps2pi                   P,Wq        sse
66 0F 2C        cvttpd2pi                   P,Wx        sse2
F3 0F 2C        cvttss2si                   Gy,Wd       sse
F2 0F 2C        cvttsd2si                   Gy,Wq       sse2
NP 0F 2D        cvtps2pi                    P,Wq        sse
66 0F 2D        cvtpd2pi                    P,Wx        sse2
F3 0F 2D        cvtss2si                    Gy,Wd       sse
F2 0F 2D        cvtsd2si                    Gy,Wq       sse2
NP 0F 2E        ucomiss                     V,Wd        sse
66 0F 2E        ucomisd                     V,Wq        sse2
NP 0F 2F        comiss                      V,Wd        sse
66 0F 2F        comisd                      V,Wq        sse2
NP 0F 50 reg    movmskps                    Gy,U        sse
66 0F 50 reg    movmskpd                    Gy,U        sse2
FP 0F 51        sqrt                        *
NP 0F 52        rsqrtps                     V,Wx        sse
F3 0F 52        rsqrtss                     V,Wd        sse
NP 0F 53        rcpps                       V,Wx        sse
F3 0F 53        rcpss                       V,Wd        sse
NP 0F 54        andps                       V,Wx        sse
66 0F 54        andpd                       V,Wx        sse2
NP 0F 55        andnps                      V,Wx        sse
66 0F 55        andnpd                      V,Wx        sse2
NP 0F 56        orps                        V,Wx        sse
66 0F 56        orpd                        V,Wx        sse2
NP 0F 57        xorps                       V,Wx        sse
66 0F 57        xorpd                       V,Wx        sse2
FP 0F 58        add                         *
FP 0F 59        mul                         *
NP 0F 5A        cvtps2pd                    V,Wq        sse2
66 0F 5A        cvtpd2ps                    V,Wx        sse2
F3 0F 5A        cvtss2sd                    V,Wd        sse2
F2 0F 5A        cvtsd2ss                    V,Wq        sse2
NP 0F 5B        cvtdq2ps                    V,Wx        sse2
66 0F 5B        cvtps2dq                    V,Wx        sse2
F3 0F 5B        cvttps2dq                   V,Wx        sse2
FP 0F 5C        sub                         *
FP 0F 5D        min                         *
FP 0F 5E        div                         *
FP 0F 5F        max                         *
NP 0F 60 +1     punpcklbw/punpcklwd/punpckldq P,Qd      mmx
66 0F 60 +1     punpcklbw/punpcklwd/punpckldq V,Wx      sse2
MX 0F 63 +1     packsswb/pcmpgtb/pcmpgtw/pcmpgtd/packuswb * mmx
MX 0F 68 +1     punpckhbw/punpckhwd/punpckhdq/packssdw  * mmx
66 0F 6C +1     punpcklqdq/punpckhqdq       V,Wx        sse2
NP 0F 6E        movd|movd|movq              P,Ey        mmx
66 0F 6E        movd|movd|movq              V,Ey        sse2
NP 0F 6F        movq                        P,Qq        mmx
66 0F 6F        movdqa                      V,Wx        sse2
F3 0F 6F        movdqu                      V,Wx        sse2
NP 0F 70        pshufw                      P,Qq,Ib     sse
66 0F 70        pshufd                      V,Wx,Ib     sse2
F3 0F 70        pshufhw                     V,Wx,Ib     sse2
F2 0F 70        pshuflw                     V,Wx,Ib     sse2
NP 0F 71 reg /2 psrlw                       N,Ib        mmx
66 0F 71 reg /2 psrlw                       U,Ib        sse2
NP 0F 71 reg /4 psraw                       N,Ib        mmx
66 0F 71 reg /4 psraw                       U,Ib        sse2
NP 0F 71 reg /6 psllw                       N,Ib        mmx
66 0F 71 reg /6 psllw                       U,Ib        sse2
NP 0F 72 reg /2 psrld                       N,Ib        mmx
66 0F 72 reg /2 psrld                       U,Ib        sse2
NP 0F 72 reg /4 psrad                       N,Ib        mmx
66 0F 72 reg /4 psrad                       U,Ib        sse2
NP 0F 72 reg /6 pslld                       N,Ib        mmx
66 0F 72 reg /6 pslld                       U,Ib        sse2
NP 0F 73 reg /2 psrlq                       N,Ib        mmx
66 0F 73 reg /2 psrlq                       U,Ib        sse2
66 0F 73 reg /3 psrldq                      U,Ib        sse2
NP 0F 73 reg /6 psllq                       N,Ib        mmx
66 0F 73 reg /6 psllq                       U,Ib        sse2
66 0F 73 reg /7 pslldq                      U,Ib        sse2
MX 0F 74 +1     pcmpeqb/pcmpeqw/pcmpeqd     *           mmx
NP 0F 77        emms                        -           mmx
66 0F 7C        haddpd                      V,Wx        sse3
F2 0F 7C        haddps                      V,Wx        sse3
66 0F 7D        hsubpd                      V,Wx        sse3
F2 0F 7D        hsubps                      V,Wx        sse3
NP 0F 7E        movd|movd|movq              Ey,P        mmx
66 0F 7E        movd|movd|movq              Ey,V        sse2
F3 0F 7E        movq                        V,Wq        sse2
NP 0F 7F        movq                        Qq,P        mmx
66 0F 7F        movdqa                      Wx,V        sse2
F3 0F 7F        movdqu                      Wx,V        sse2
FP 0F C2        cmp                         *,Ib
NP 0F C3 mem    movnti                      My,Gy       sse2
NP 0F C4 reg    pinsrw                      P,Rd,Ib     sse
NP 0F C4 mem    pinsrw                      P,Mw,Ib     sse
66 0F C4 reg    pinsrw                      V,Rd,Ib     sse2
66 0F C4 mem    pinsrw                      V,Mw,Ib     sse2
NP 0F C5 reg    pextrw                      Gd,N,Ib     sse
66 0F C5 reg    pextrw                      Gd,U,Ib     sse2
NP 0F C6        shufps                      V,Wx,Ib     sse
66 0F C6        shufpd                      V,Wx,Ib     sse2
66 0F D0        addsubpd                    V,Wx        sse3
F2 0F D0        addsubps                    V,Wx        sse3
MX 0F D1 +1     psrlw/psrld/psrlq           *           mmx
MX 0F D4        paddq                       *           sse2
MX 0F D5        pmullw                      *           mmx
66 0F D6        movq                        Wq,V        sse2
F3 0F D6 reg    movq2dq                     V,N         sse2
F2 0F D6 reg    movdq2q                     P,U         sse2
NP 0F D7 reg    pmovmskb                    Gy,N        sse
66 0F D7 reg    pmovmskb                    Gy,U        sse2
MX 0F D8 +1     psubusb/psubusw             *           mmx
MX 0F DA        pminub                      *           sse
MX 0F DB +1     pand/paddusb/paddusw        *           mmx
MX 0F DE        pmaxub                      *           sse
MX 0F DF        pandn                       *           mmx
MX 0F E0        pavgb                       *           sse
MX 0F E1 +1     psraw/psrad                 *           mmx
MX 0F E3 +1     pavgw/pmulhuw               *           sse
MX 0F E5        pmulhw                      *           mmx
66 0F E6        cvttpd2dq                   V,Wx        sse2
F3 0F E6        cvtdq2pd                    V,Wq        sse2
F2 0F E6        cvtpd2dq                    V,Wx        sse2
NP 0F E7 mem    movntq                      Mq,P        sse
66 0F E7 mem    movntdq                     Mx,V        sse2
MX 0F E8 +1     psubsb/psubsw               *           mmx
MX 0F EA        pminsw                      *           sse
MX 0F EB +1     por/paddsb/paddsw           *           mmx
MX 0F EE        pmaxsw                      *           sse
MX 0F EF        pxor                        *           mmx
F2 0F F0 mem    lddqu                       V,Mx        sse3
MX 0F F1 +1     psllw/pslld/psllq           *           mmx
MX 0F F4        pmuludq                     *           sse2
MX 0F F5        pmaddwd                     *           mmx
MX 0F F6        psadbw                      *           sse
NP 0F F7 reg    maskmovq                    P,N         sse
66 0F F7 reg    maskmovdqu                  V,U         sse2
MX 0F F8 +1     psubb/psubw/psubd           *           mmx
MX 0F FB        psubq                       *           sse2
MX 0F FC +1     paddb/paddw/paddd           *           mmx

MX 0F38 00 +1   pshufb/phaddw/phaddd/phaddsw/pmaddubsw/phsubw/phsubd/phsubsw * ssse3
MX 0F38 08 +1   psignb/psignw/psignd/pmulhrsw *         ssse3
66 0F38 10      pblendvb                    V,Wx,XMM0   sse4.1
66 0F38 14      blendvps                    V,Wx,XMM0   sse4.1
66 0F38 15      blendvpd                    V,Wx,XMM0   sse4.1
66 0F38 17      ptest                       V,Wx        sse4.1
MX 0F38 1C +1   pabsb/pabsw/pabsd           *           ssse3
66 0F38 20      pmovsxbw                    V,Wq        sse4.1
66 0F38 21      pmovsxbd                    V,Wd        sse4.1
66 0F38 22      pmovsxbq                    V,Ww        sse4.1
66 0F38 23      pmovsxwd                    V,Wq        sse4.1
66 0F38 24      pmovsxwq                    V,Wd        sse4.1
66 0F38 25      pmovsxdq                    V,Wq        sse4.1
66 0F38 28      pmuldq                      V,Wx        sse4.1
66 0F38 29      pcmpeqq                     V,Wx        sse4.1
66 0F38 2A mem  movntdqa                    V,Mx        sse4.1
66 0F38 2B      packusdw                    V,Wx        sse4.1
66 0F38 30      pmovzxbw                    V,Wq        sse4.1
66 0F38 31      pmovzxbd                    V,Wd        sse4.1
66 0F38 32      pmovzxbq                    V,Ww        sse4.1
66 0F38 33      pmovzxwd                    V,Wq        sse4.1
66 0F38 34      pmovzxwq                    V,Wd        sse4.1
66 0F38 35      pmovzxdq                    V,Wq        sse4.1
66 0F38 37      pcmpgtq                     V,Wx        sse4.2
66 0F38 38 +1   pminsb/pminsd/pminuw/pminud V,Wx        sse4.1
66 0F38 3C +1   pmaxsb/pmaxsd/pmaxuw/pmaxud V,Wx        sse4.1
66 0F38 40      pmulld                      V,Wx        sse4.1
66 0F38 41      phminposuw                  V,Wx        sse4.1
F2 0F38 F0      crc32                       Gy,Eb       sse4.2
F2 0F38 F1      crc32                       Gy,Ev       sse4.2
66 0F3A 08      roundps                     V,Wx,Ib     sse4.1
66 0F3A 09      roundpd                     V,Wx,Ib     sse4.1
66 0F3A 0A      roundss                     V,Wd,Ib     sse4.1
66 0F3A 0B      roundsd                     V,Wq,Ib     sse4.1
66 0F3A 0C      blendps                     V,Wx,Ib     sse4.1
66 0F3A 0D      blendpd                     V,Wx,Ib     sse4.1
66 0F3A 0E      pblendw                     V,Wx,Ib     sse4.1
MX 0F3A 0F      palignr                     *,Ib        ssse3
66 0F3A 14 reg  pextrb                      Rd,V,Ib     sse4.1
66 0F3A 14 mem  pextrb                      Mb,V,Ib     sse4.1
66 0F3A 15 reg  pextrw                      Rd,V,Ib     sse4.1
66 0F3A 15 mem  pextrw                      Mw,V,Ib     sse4.1
66 0F3A 16      pextrd|pextrd|pextrq        Ey,V,Ib     sse4.1
66 0F3A 17      extractps                   Ed,V,Ib     sse4.1
66 0F3A 20 reg  pinsrb                      V,Rd,Ib     sse4.1
66 0F3A 20 mem  pinsrb                      V,Mb,Ib     sse4.1
66 0F3A 21      insertps                    V,Wd,Ib     sse4.1
66 0F3A 22      pinsrd|pinsrd|pinsrq        V,Ey,Ib     sse4.1
66 0F3A 40      dpps                        V,Wx,Ib     sse4.1
66 0F3A 41      dppd                        V,Wx,Ib     sse4.1
66 0F3A 42      mpsadbw                     V,Wx,Ib     sse4.1
66 0F3A 60      pcmpestrm                   V,Wx,Ib     sse4.2
66 0F3A 61      pcmpestri                   V,Wx,Ib     sse4.2
66 0F3A 62      pcmpistrm                   V,Wx,Ib     sse4.2
66 0F3A 63      pcmpistri                   V,Wx,Ib     sse4.2

NP 0F0F 0C      pi2fw                       P,Qq        3dnow 3dnowext
NP 0F0F 0D      pi2fd                       P,Qq        3dnow
NP 0F0F 1C      pf2iw                       P,Qq        3dnow 3dnowext
NP 0F0F 1D      pf2id                       P,Qq        3dnow
NP 0F0F 8A      pfnacc                      P,Qq        3dnow 3dnowext
NP 0F0F 8E      pfpnacc                     P,Qq        3dnow 3dnowext
NP 0F0F 90      pfcmpge                     P,Qq        3dnow
NP 0F0F 94      pfmin                       P,Qq        3dnow
NP 0F0F 96      pfrcp                       P,Qq        3dnow
NP 0F0F 97      pfrsqrt                     P,Qq        3dnow
NP 0F0F 9A      pfsub                       P,Qq        3dnow
NP 0F0F 9E      pfadd                       P,Qq        3dnow
NP 0F0F A0      pfcmpgt                     P,Qq        3dnow
NP 0F0F A4      pfmax                       P,Qq        3dnow
NP 0F0F A6      pfrcpit1                    P,Qq        3dnow
NP 0F0F A7      pfrsqit1                    P,Qq        3dnow
NP 0F0F AA      pfsubr                      P,Qq        3dnow
NP 0F0F AE      pfacc                       P,Qq        3dnow
NP 0F0F B0      pfcmpeq                     P,Qq        3dnow
NP 0F0F B4      pfmul                       P,Qq        3dnow
NP 0F0F B6      pfrcpit2                    P,Qq        3dnow
NP 0F0F B7      pmulhrw                     P,Qq        3dnow
NP 0F0F BB      pswapd                      P,Qq        3dnow 3dnowext
NP 0F0F BF      pavgusb                     P,Qq        3dnow
";

/// The lists that `{name}` stands for in `TABLE`. Group 2 gives `/6` a second `shl`.
const NAME_LISTS: [(&str, &str); 5] = [
    ("{alu}", "add/or/adc/sbb/and/sub/xor/cmp"),
    ("{shift}", "rol/ror/rcl/rcr/shl/shr/shl/sar"),
    ("{farith}", "fadd/fmul/fcom/fcomp/fsub/fsubr/fdiv/fdivr"),
    (
        "{fiarith}",
        "fiadd/fimul/ficom/ficomp/fisub/fisubr/fidiv/fidivr",
    ),
    ("{cc}", "o/no/b/ae/e/ne/be/a/s/ns/p/np/l/ge/le/g"),
];

const MAPS: [&str; 5] = ["", "0F", "0F38", "0F3A", "0F0F"];
const ONE_BYTE: usize = 0;
const MAP_3DNOW: usize = 4;

/// The instructions a LOCK prefix is allowed on, and then only when the destination
/// is in memory.
const LOCKABLE: [&str; 19] = [
    "adc",
    "add",
    "and",
    "btc",
    "btr",
    "bts",
    "cmpxchg",
    "cmpxchg16b",
    "cmpxchg8b",
    "dec",
    "inc",
    "neg",
    "not",
    "or",
    "sbb",
    "sub",
    "xadd",
    "xchg",
    "xor",
];

/// The size of an operand, by the letter the manuals use. The last four have none
/// of their own: `Mo` is the operand of CMPXCHG8B, twice the size of a register.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Width {
    Fixed(u16),
    /// `v`: the operand size.
    Operand,
    /// `z`: the operand size, but at most 32 bits.
    Upto32,
    /// `y`: 64 bits with REX.W and 32 without, whatever `66` says.
    Rex,
    /// `n`: 64 bits in long mode and 32 elsewhere.
    Native,
    /// `p`: a selector and an offset of the operand size.
    Far,
    /// `a`: the two bounds of BOUND.
    Pair,
    /// `o`: 64 bits, or 128 with REX.W.
    Double,
}

/// One operand of a row, by the code the manuals use.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Arg {
    /// `E`: a general register or memory, from ModRM.
    Rm(Width),
    /// `R` and `M`: the same, when the row allows only one of the two.
    RmReg(Width),
    RmMem(Width),
    /// `G`: the general register in ModRM.reg.
    Reg(Width),
    /// `Z`: the general register in the opcode's low bits.
    OpcodeReg(Width),
    /// `P`, and `N` and `Q` for ModRM.rm: an MMX register, or memory for `Q`.
    Mm,
    MmRm(Width),
    /// `V`, and `U` and `W` for ModRM.rm: an XMM register, or memory for `W`.
    Xmm,
    XmmRm(Width),
    /// `S`, `C`, `D` and `T`: a segment, control, debug or test register.
    Special(RegClass),
    /// `I`: an immediate of its own size.
    Imm(Width),
    /// `Is`: a byte, sign-extended to the operand size.
    ImmSigned,
    /// `J`: a branch displacement.
    Rel(Width),
    /// `A`: a far address in the instruction.
    FarImm,
    /// `O`: memory at an address in the instruction.
    Moffs(Width),
    /// `X` and `Y`: the source and destination of a string instruction.
    Source(Width),
    Dest(Width),
    /// `B`: the table of XLAT.
    Table,
    /// `rAX` and `eAX`: the accumulator at `v` or `z`.
    Acc(Width),
    Fixed(Reg),
    One,
    /// `STi`: the x87 register in ModRM.rm.
    StRm,
}

impl Arg {
    fn parse(code: &str) -> Arg {
        let fixed = |class, index| Arg::Fixed(Reg { class, index });
        match code {
            "1" => return Arg::One,
            "AL" => return fixed(RegClass::Gpr8, 0),
            "CL" => return fixed(RegClass::Gpr8, 1),
            "AX" => return fixed(RegClass::Gpr16, 0),
            "DX" => return fixed(RegClass::Gpr16, 2),
            "rAX" => return Arg::Acc(Width::Operand),
            "eAX" => return Arg::Acc(Width::Upto32),
            "XMM0" => return fixed(RegClass::Xmm, 0),
            "ST" => return fixed(RegClass::St, 0),
            "STi" => return Arg::StRm,
            "Is" => return Arg::ImmSigned,
            _ => {}
        }
        if let Some(index) = SEGMENTS.iter().position(|s| s.eq_ignore_ascii_case(code)) {
            return fixed(RegClass::Seg, index as u8);
        }
        let width = match &code[1..] {
            "" | "s" => Width::Fixed(0),
            "b" => Width::Fixed(8),
            "w" => Width::Fixed(16),
            "d" => Width::Fixed(32),
            "q" => Width::Fixed(64),
            "t" => Width::Fixed(80),
            "x" => Width::Fixed(128),
            "v" => Width::Operand,
            "z" => Width::Upto32,
            "y" => Width::Rex,
            "n" => Width::Native,
            "p" => Width::Far,
            "a" => Width::Pair,
            "o" => Width::Double,
            other => panic!("decoder table: unknown size `{other}` in `{code}`"),
        };
        match &code[..1] {
            "E" => Arg::Rm(width),
            "R" => Arg::RmReg(width),
            "M" => Arg::RmMem(width),
            "G" => Arg::Reg(width),
            "Z" => Arg::OpcodeReg(width),
            "P" => Arg::Mm,
            "N" | "Q" => Arg::MmRm(width),
            "V" => Arg::Xmm,
            "U" | "W" => Arg::XmmRm(width),
            "S" => Arg::Special(RegClass::Seg),
            "C" => Arg::Special(RegClass::Control),
            "D" => Arg::Special(RegClass::Debug),
            "T" => Arg::Special(RegClass::Test),
            "I" => Arg::Imm(width),
            "J" => Arg::Rel(width),
            "A" => Arg::FarImm,
            "O" => Arg::Moffs(width),
            "X" => Arg::Source(width),
            "Y" => Arg::Dest(width),
            "B" => Arg::Table,
            other => panic!("decoder table: unknown operand `{other}`"),
        }
    }

    fn uses_modrm(self) -> bool {
        matches!(
            self,
            Arg::Rm(_)
                | Arg::RmReg(_)
                | Arg::RmMem(_)
                | Arg::Reg(_)
                | Arg::Mm
                | Arg::MmRm(_)
                | Arg::Xmm
                | Arg::XmmRm(_)
                | Arg::Special(_)
                | Arg::StRm
        )
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
enum Prefix {
    /// The row says nothing: `66` is the operand size, and `F2` and `F3` are repeat
    /// prefixes or reserved.
    Any,
    Exactly(Option<u8>),
}

/// One form of an instruction, from one row of `TABLE`.
#[derive(Clone, Debug)]
struct Form {
    prefix: Prefix,
    map: usize,
    opcode: u8,
    /// What ModRM must be: `byte & mask == value`, and whether it must name memory
    /// or a register.
    modrm_mask: u8,
    modrm_value: u8,
    memory: Option<bool>,
    uses_modrm: bool,
    names: Vec<&'static str>,
    args: Vec<Arg>,
    needs: Features,
    in_64: bool,
    in_32: bool,
    default_64: bool,
    branch: bool,
    name_by_address: bool,
}

impl Form {
    fn name(&self, bits: u8) -> &'static str {
        let index = usize::from(bits / 32).min(self.names.len() - 1);
        self.names[index]
    }

    fn accepts(&self, mode: Mode, modrm: u8) -> bool {
        (if mode == Mode::Bits64 {
            self.in_64
        } else {
            self.in_32
        }) && modrm & self.modrm_mask == self.modrm_value
            && self.memory.is_none_or(|memory| memory == (modrm < 0xC0))
    }

    fn accepts_prefix(&self, size_prefix: bool, repeat: Option<u8>) -> bool {
        match self.prefix {
            Prefix::Any => true,
            Prefix::Exactly(Some(0x66)) => size_prefix && repeat.is_none(),
            Prefix::Exactly(Some(byte)) => repeat == Some(byte),
            Prefix::Exactly(None) => !size_prefix && repeat.is_none(),
        }
    }
}

struct Table {
    /// The forms of each opcode of each map.
    forms: Vec<Vec<Form>>,
}

fn table() -> &'static Table {
    static BUILT: OnceLock<Table> = OnceLock::new();
    BUILT.get_or_init(|| {
        let mut forms = vec![Vec::new(); MAPS.len() * 256];
        for row in TABLE.lines().filter(|row| !row.is_empty()) {
            for form in expand(row) {
                forms[form.map * 256 + usize::from(form.opcode)].push(form);
            }
        }
        Table { forms }
    })
}

/// The forms of one row of `TABLE`.
fn expand(row: &str) -> Vec<Form> {
    let mut tokens = row.split_whitespace().peekable();
    let stands_for: &[(&str, &str, &str, &str)] = match tokens.peek() {
        Some(&"MX") => &[("NP", "", "P,Qq", ""), ("66", "", "V,Wx", "sse2")],
        Some(&"FP") => &[
            ("NP", "ps", "V,Wx", "sse"),
            ("66", "pd", "V,Wx", "sse2"),
            ("F3", "ss", "V,Wd", "sse"),
            ("F2", "sd", "V,Wq", "sse2"),
        ],
        _ => return expand_plain(&row.split_whitespace().collect::<Vec<_>>()),
    };
    let tokens: Vec<&str> = tokens.skip(1).collect();
    let name = tokens
        .iter()
        .position(|token| is_name(token))
        .expect("a row has a name");
    let mut forms = Vec::new();
    for &(prefix, suffix, operands, needs) in stands_for {
        let names = format!("{}{suffix}", tokens[name]);
        let operands = tokens[name + 1].replace('*', operands);
        let mut plain = vec![prefix];
        plain.extend(&tokens[..name]);
        plain.extend([names.as_str(), operands.as_str()]);
        // The XMM form of an MMX instruction came with SSE2, except in SSSE3, which
        // added both at once.
        match tokens.get(name + 2) {
            Some(&feature) if needs.is_empty() || feature == "ssse3" => plain.push(feature),
            _ => plain.push(needs),
        }
        forms.extend(expand_plain(&plain));
    }
    forms
}

fn is_name(token: &str) -> bool {
    token.starts_with(|c: char| c.is_ascii_lowercase() || c == '{')
        && !matches!(token, "mem" | "reg")
}

fn expand_plain(tokens: &[&str]) -> Vec<Form> {
    let hex = |text: &str| {
        u8::from_str_radix(text, 16).unwrap_or_else(|_| panic!("decoder table: `{text}`"))
    };
    let mut tokens = tokens.iter().copied().peekable();
    let prefix = match tokens.peek().copied() {
        Some("NP") => Prefix::Exactly(None),
        Some(byte @ ("66" | "F3" | "F2")) => Prefix::Exactly(Some(hex(byte))),
        _ => Prefix::Any,
    };
    if prefix != Prefix::Any {
        tokens.next();
    }
    let map = tokens
        .next_if(|token| MAPS[1..].contains(token))
        .and_then(|token| MAPS.iter().position(|&map| map == token))
        .unwrap_or(ONE_BYTE);
    let opcode = hex(tokens.next().expect("a row has an opcode"));

    let (mut memory, mut mask, mut value) = (None, 0, 0);
    let (mut opcode_step, mut modrm_step, mut in_opcode) = (0, 0, false);
    while let Some(token) = tokens.next_if(|token| !is_name(token)) {
        if let Some(extension) = token.strip_prefix('/') {
            (mask, value) = (mask | 0x38, hex(extension.trim_end_matches('+')) << 3);
            modrm_step = if extension.ends_with('+') { 8 } else { 0 };
        } else if let Some(byte) = token.strip_prefix('=') {
            (mask, value) = (0xFF, hex(byte.trim_end_matches('+')));
            modrm_step = u8::from(byte.ends_with('+'));
        } else {
            match token {
                "+r" => in_opcode = true,
                "+1" => opcode_step = 1,
                "+8" => opcode_step = 8,
                "mem" => memory = Some(true),
                "reg" => memory = Some(false),
                other => panic!("decoder table: unknown token `{other}`"),
            }
        }
    }

    let mut names = tokens.next().expect("a row has a name").to_owned();
    for (list, members) in NAME_LISTS {
        if let Some((before, _)) = names.split_once(list) {
            let expanded: Vec<_> = members.split('/').map(|m| format!("{before}{m}")).collect();
            names = expanded.join("/");
        }
    }
    let args: Vec<Arg> = match tokens.next().expect("a row has operands") {
        "-" => Vec::new(),
        list => list.split(',').map(Arg::parse).collect(),
    };
    let rest: Vec<&str> = tokens.collect();
    let (flags, features): (Vec<&str>, Vec<&str>) = rest
        .into_iter()
        .partition(|token| ["no64", "only64", "d64", "f64", "asz"].contains(token));
    let mut needs = Features::of(&features.join(" "));
    if map != ONE_BYTE {
        needs = needs.union(Features::of("ia32"));
    }
    if args.iter().any(|arg| matches!(arg, Arg::Mm | Arg::MmRm(_))) {
        needs = needs.union(Features::of("mmx"));
    }

    let form = Form {
        prefix,
        map,
        opcode,
        modrm_mask: mask,
        modrm_value: value,
        memory,
        uses_modrm: mask != 0 || memory.is_some() || args.iter().any(|arg| arg.uses_modrm()),
        names: Vec::new(),
        args,
        needs,
        in_64: !flags.contains(&"no64"),
        in_32: !flags.contains(&"only64"),
        default_64: flags.contains(&"d64"),
        branch: flags.contains(&"f64"),
        name_by_address: flags.contains(&"asz"),
    };
    let mut forms = Vec::new();
    for (index, name) in (0u8..).zip(names.split('/')) {
        for register in 0..if in_opcode { 8 } else { 1 } {
            forms.push(Form {
                opcode: opcode + index * opcode_step + register,
                modrm_value: value + index * modrm_step,
                // The table lives as long as the process, so leaking it once is no
                // leak, and it makes every mnemonic a `&'static str`.
                names: name.split('|').map(|n| &*n.to_owned().leak()).collect(),
                ..form.clone()
            });
        }
    }
    forms
}

/// Rows that claim the same bytes, as text. The table is right only if there are
/// none, since the first of two would hide the other.
pub fn table_conflicts() -> Vec<String> {
    let mut found = Vec::new();
    for (index, forms) in table().forms.iter().enumerate() {
        for (first, a) in forms.iter().enumerate() {
            for b in &forms[first + 1..] {
                let prefixes = [
                    (false, None),
                    (true, None),
                    (false, Some(0xF2)),
                    (true, Some(0xF3)),
                ];
                let clash = [Mode::Bits32, Mode::Bits64].iter().any(|&mode| {
                    (0..=255).any(|modrm| a.accepts(mode, modrm) && b.accepts(mode, modrm))
                }) && prefixes
                    .iter()
                    .any(|&(size, rep)| a.accepts_prefix(size, rep) && b.accepts_prefix(size, rep));
                if clash || (a.uses_modrm != b.uses_modrm && a.in_64 && b.in_64) {
                    found.push(format!(
                        "opcode {index:#x}: {} and {}",
                        a.names[0], b.names[0]
                    ));
                }
            }
        }
    }
    found
}

/// Every mnemonic the decoder can give.
pub fn mnemonics() -> BTreeSet<&'static str> {
    let forms = table().forms.iter().flatten();
    let mut names: BTreeSet<_> = forms.flat_map(|form| form.names.iter().copied()).collect();
    names.insert("pause");
    names
}

#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum RegClass {
    Gpr8,
    /// AH, CH, DH and BH, which take indices 4 to 7.
    Gpr8High,
    Gpr16,
    Gpr32,
    Gpr64,
    Seg,
    Control,
    Debug,
    Test,
    St,
    Mmx,
    Xmm,
    /// EIP and RIP, by their size in bits: only ever the base of a memory operand.
    Ip,
}

/// A register: its class and its number in the encoding.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct Reg {
    pub class: RegClass,
    pub index: u8,
}

const SEGMENTS: [&str; 6] = ["es", "cs", "ss", "ds", "fs", "gs"];
const LEGACY: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
const ES: u8 = 0;
const DS: u8 = 3;
const FS: u8 = 4;

impl Reg {
    fn gpr(bits: u16, index: u8) -> Reg {
        let class = match bits {
            8 => RegClass::Gpr8,
            16 => RegClass::Gpr16,
            32 => RegClass::Gpr32,
            _ => RegClass::Gpr64,
        };
        Reg { class, index }
    }
}

impl fmt::Display for Reg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let index = self.index;
        let legacy = LEGACY.get(usize::from(index));
        match (self.class, legacy) {
            (RegClass::Gpr8, Some(name)) if index < 4 => write!(f, "{}l", &name[..1]),
            (RegClass::Gpr8, Some(name)) => write!(f, "{name}l"),
            (RegClass::Gpr8, None) => write!(f, "r{index}b"),
            (RegClass::Gpr8High, _) => write!(f, "{}h", &LEGACY[usize::from(index & 3)][..1]),
            (RegClass::Gpr16, Some(name)) => f.write_str(name),
            (RegClass::Gpr16, None) => write!(f, "r{index}w"),
            (RegClass::Gpr32, Some(name)) => write!(f, "e{name}"),
            (RegClass::Gpr32, None) => write!(f, "r{index}d"),
            (RegClass::Gpr64, Some(name)) => write!(f, "r{name}"),
            (RegClass::Gpr64, None) => write!(f, "r{index}"),
            (RegClass::Seg, _) => f.write_str(SEGMENTS[usize::from(index)]),
            (RegClass::Control, _) => write!(f, "cr{index}"),
            (RegClass::Debug, _) => write!(f, "dr{index}"),
            (RegClass::Test, _) => write!(f, "tr{index}"),
            (RegClass::St, _) if index == 0 => f.write_str("st"),
            (RegClass::St, _) => write!(f, "st({index})"),
            (RegClass::Mmx, _) => write!(f, "mm{index}"),
            (RegClass::Xmm, _) => write!(f, "xmm{index}"),
            (RegClass::Ip, _) => f.write_str(if index == 64 { "rip" } else { "eip" }),
        }
    }
}

/// A memory operand.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct Mem {
    /// How much is accessed, in bits. 0 when the manuals name no size, as for LEA.
    pub bits: u16,
    /// The segment, when a prefix or a string instruction names one.
    pub segment: Option<Reg>,
    pub base: Option<Reg>,
    /// The index register and its scale: 1, 2, 4 or 8.
    pub index: Option<(Reg, u8)>,
    /// The displacement. With no base and no index it is the address, which is
    /// unsigned below 64-bit addressing.
    pub disp: i64,
}

impl fmt::Display for Mem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self.bits {
            0 => "",
            8 => "BYTE PTR ",
            16 => "WORD PTR ",
            32 => "DWORD PTR ",
            48 => "FWORD PTR ",
            64 => "QWORD PTR ",
            80 => "TBYTE PTR ",
            _ => "XMMWORD PTR ",
        })?;
        if let Some(segment) = self.segment {
            write!(f, "{segment}:")?;
        }
        if self.base.is_none() && self.index.is_none() {
            let segment = if self.segment.is_none() { "ds:" } else { "" };
            return write!(f, "{segment}{:#x}", self.disp);
        }
        f.write_char('[')?;
        if let Some(base) = self.base {
            write!(f, "{base}")?;
        }
        if let Some((index, scale)) = self.index {
            let plus = if self.base.is_some() { "+" } else { "" };
            write!(f, "{plus}{index}")?;
            // The pairs of 16-bit addressing have no scale.
            if index.class != RegClass::Gpr16 {
                write!(f, "*{scale}")?;
            }
        }
        let relative = self.base.is_some_and(|base| base.class == RegClass::Ip);
        match self.disp {
            0 if !relative => {}
            disp if disp < 0 => write!(f, "-{:#x}", disp.unsigned_abs())?,
            disp => write!(f, "+{disp:#x}")?,
        }
        f.write_char(']')
    }
}

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Operand {
    Reg(Reg),
    Mem(Mem),
    /// A constant, sign-extended from the encoding, and the size it is used at.
    Imm {
        value: i64,
        bits: u8,
    },
    /// The address a relative branch goes to.
    Target(u64),
    /// A far address in the instruction.
    Far {
        selector: u16,
        offset: u32,
    },
}

impl fmt::Display for Operand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Operand::Reg(reg) => write!(f, "{reg}"),
            Operand::Mem(mem) => write!(f, "{mem}"),
            Operand::Imm { value, bits } => {
                write!(f, "{:#x}", *value as u64 & (u64::MAX >> (64 - bits)))
            }
            Operand::Target(address) => write!(f, "{address:#x}"),
            Operand::Far { selector, offset } => write!(f, "{selector:#x}:{offset:#x}"),
        }
    }
}

/// A decoded instruction.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct Inst {
    pub address: u64,
    /// The length in bytes, prefixes included.
    pub len: usize,
    pub mode: Mode,
    /// `lock`, `rep`, `repz` or `repnz`, where it has a meaning.
    pub prefix: Option<&'static str>,
    /// The name in the Intel manual, in lower case, except that a string instruction
    /// has no size letter: `movs`, with the size in its operands.
    pub mnemonic: &'static str,
    pub operands: Vec<Operand>,
    /// The operand size, which is not always visible in the operands: 16, 32 or 64.
    pub operand_bits: u8,
    pub address_bits: u8,
    pub needs: Features,
}

impl Inst {
    /// The address of the byte after the instruction.
    pub fn end(&self) -> u64 {
        self.address.wrapping_add(self.len as u64)
    }

    /// Where a relative branch goes.
    pub fn target(&self) -> Option<u64> {
        self.operands.iter().find_map(|operand| match operand {
            Operand::Target(address) => Some(*address),
            _ => None,
        })
    }

    /// The instruction in the syntax `as` takes after `.intel_syntax noprefix`,
    /// without the prefixes that have no meaning. It is the text `objdump -M intel`
    /// prints wherever that text assembles.
    pub fn text(&self) -> String {
        let mut text = String::new();
        if let Some(prefix) = self.prefix {
            let _ = write!(text, "{prefix} ");
        }
        let (name, bits) = (self.mnemonic, self.operand_bits);
        let first = self.operands.first();
        let counted = name.starts_with("loop") || name.ends_with("cxz");
        let branch = matches!(first, Some(Operand::Target(_) | Operand::Far { .. }));
        // The address size shows in the registers of an address, and LOOP and an
        // absolute address have none.
        let absolute = self.operands.iter().any(|operand| match operand {
            Operand::Mem(mem) => mem.base.is_none() && mem.index.is_none(),
            _ => false,
        });
        if self.address_bits != self.mode.bits() && (absolute || name.starts_with("loop")) {
            let _ = write!(text, "addr{} ", self.address_bits);
        }
        // An operand size that is not the mode's own and that no operand shows has to
        // be in the name, or in a prefix for the jumps, which take no size letter.
        let letter = match (bits, self.mode) {
            (16, Mode::Bits32 | Mode::Bits64) => "w",
            (32, Mode::Bits16) => "d",
            _ => "",
        };
        let sized = ["pusha", "popa", "pushf", "popf", "iret"]
            .into_iter()
            .find(|base| name.strip_prefix(base).is_some_and(|rest| rest.len() <= 1));
        let hidden = match (name, first) {
            ("push" | "pop", Some(Operand::Imm { .. })) => true,
            ("push" | "pop", Some(Operand::Reg(reg))) => reg.class == RegClass::Seg,
            ("ret" | "retf" | "enter" | "leave", _) => true,
            _ => matches!(name, "fldenv" | "fnstenv" | "frstor" | "fnsave"),
        };
        let through = first.and_then(|operand| match operand {
            Operand::Mem(mem) if matches!(name, "call" | "jmp") => Some(mem),
            _ => None,
        });
        if let Some(mem) = through {
            // `as` reads a 32-bit operand as near or far by the mode alone, so the
            // other one has to be asked for by name, and then takes no size.
            let far = mem.bits != u16::from(bits);
            let other = match (self.mode, far, mem.bits) {
                (Mode::Bits16, false, 32) => format!("{name}d"),
                (Mode::Bits32 | Mode::Bits64, true, 32) => format!("l{name}w"),
                _ => return format!("{text}{name} {mem}"),
            };
            return format!("{text}{other} {}", Mem { bits: 0, ..*mem });
        }
        if branch && !letter.is_empty() {
            let _ = write!(text, "data{bits} {name}");
        } else if let (Some(base), false) = (sized, letter.is_empty()) {
            let _ = write!(text, "{base}{letter}");
        } else if hidden {
            let letter = if name == "retf" && bits == 64 {
                "q"
            } else {
                letter
            };
            let _ = write!(text, "{name}{letter}");
        } else if self.mode == Mode::Bits64 && matches!(name, "sysret" | "sysexit") {
            let _ = write!(text, "{name}{}", if bits == 64 { 'q' } else { 'd' });
        } else if bits == 64 && matches!(name, "pcmpestri" | "pcmpestrm") {
            // The lengths are in RAX and RDX rather than EAX and EDX.
            let _ = write!(text, "{name}q");
        } else if self.mode != Mode::Bits64 && matches!(name, "sgdt" | "sidt" | "lgdt" | "lidt") {
            let _ = write!(text, "{name}{}", if bits == 16 { 'w' } else { 'd' });
        } else {
            text.push_str(name);
        }
        for (index, operand) in self.operands.iter().enumerate() {
            text.push(if index == 0 { ' ' } else { ',' });
            let _ = match operand {
                // `as` refuses a numeric address here: "operand size mismatch".
                Operand::Target(to) if counted => {
                    write!(text, ".{:+}", to.wrapping_sub(self.address) as i64)
                }
                _ => write!(text, "{operand}"),
            };
        }
        text
    }
}

/// The text of [`Inst::text`].
impl fmt::Display for Inst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text())
    }
}

/// Why bytes are not an instruction.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub enum Fault {
    /// The bytes end inside the instruction.
    Truncated,
    /// Longer than the 15 bytes a processor accepts.
    TooLong,
    /// The opcode, or a register number in it, is not assigned in this mode, or
    /// belongs to an extension newer than the decoder covers.
    Undefined,
    /// A prefix that faults, or whose effect on this instruction is reserved.
    Prefix,
    /// Intel and AMD give these bytes different meanings.
    VendorDependent,
}

/// Bytes that are not an instruction, by the offset where one should start.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct DecodeError {
    pub offset: usize,
    pub fault: Fault,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let why = match self.fault {
            Fault::Truncated => "the bytes end inside an instruction",
            Fault::TooLong => "an instruction longer than 15 bytes",
            Fault::Undefined => "no instruction of the 80386 through SSE4.2",
            Fault::Prefix => "a prefix this instruction cannot take",
            Fault::VendorDependent => "an encoding that Intel and AMD execute differently",
        };
        write!(f, "offset {:#x}: {why}", self.offset)
    }
}

/// Decodes the instruction at the start of `bytes`, which is at `address`.
pub fn decode(bytes: &[u8], address: u64, mode: Mode) -> Result<Inst, DecodeError> {
    Decoder::new(bytes, address, mode)
        .run()
        .map_err(|fault| DecodeError { offset: 0, fault })
}

/// Decodes `bytes` from start to end. On an error it returns what came before.
pub fn decode_all(bytes: &[u8], address: u64, mode: Mode) -> (Vec<Inst>, Option<DecodeError>) {
    let (mut insts, mut offset) = (Vec::new(), 0);
    while offset < bytes.len() {
        match decode(&bytes[offset..], address.wrapping_add(offset as u64), mode) {
            Ok(inst) => {
                offset += inst.len;
                insts.push(inst);
            }
            Err(error) => return (insts, Some(DecodeError { offset, ..error })),
        }
    }
    (insts, None)
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
    address: u64,
    mode: Mode,
    rex: u8,
    modrm: u8,
    segment: Option<u8>,
    operand_bits: u8,
    address_bits: u8,
    memory: Option<Mem>,
}

impl<'a> Decoder<'a> {
    fn new(bytes: &'a [u8], address: u64, mode: Mode) -> Decoder<'a> {
        Decoder {
            bytes,
            pos: 0,
            address,
            mode,
            rex: 0,
            modrm: 0,
            segment: None,
            operand_bits: 0,
            address_bits: mode.bits(),
            memory: None,
        }
    }

    fn byte(&mut self) -> Result<u8, Fault> {
        if self.pos == 15 {
            return Err(Fault::TooLong);
        }
        let byte = *self.bytes.get(self.pos).ok_or(Fault::Truncated)?;
        self.pos += 1;
        Ok(byte)
    }

    /// A little-endian constant of `bits` bits, sign-extended.
    fn signed(&mut self, bits: u16) -> Result<i64, Fault> {
        let mut value = 0u64;
        for shift in (0..bits).step_by(8) {
            value |= u64::from(self.byte()?) << shift;
        }
        let unused = 64 - bits;
        Ok((value << unused) as i64 >> unused)
    }

    /// Bit `bit` of REX, moved to where it extends a register number.
    fn rex_bit(&self, bit: u8) -> u8 {
        (self.rex >> bit & 1) << 3
    }

    fn rex_w(&self) -> bool {
        self.rex & 8 != 0
    }

    fn run(mut self) -> Result<Inst, Fault> {
        let long = self.mode == Mode::Bits64;
        let (mut size_prefix, mut address_prefix, mut lock) = (false, false, false);
        let mut repeat = None;
        let mut opcode = loop {
            let byte = self.byte()?;
            let is_prefix = match byte {
                0x66 => {
                    size_prefix = true;
                    true
                }
                0x67 => {
                    address_prefix = true;
                    true
                }
                0xF0 => {
                    lock = true;
                    true
                }
                0xF2 | 0xF3 => {
                    if repeat.replace(byte).is_some() {
                        return Err(Fault::Prefix);
                    }
                    true
                }
                0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 => {
                    let index = match byte {
                        0x64 | 0x65 => FS + (byte & 1),
                        _ => byte >> 3 & 3,
                    };
                    // Long mode ignores the first four, so only two of the others
                    // can disagree there.
                    let counts = !long || index >= FS;
                    if counts && self.segment.is_some_and(|other| other != index) {
                        return Err(Fault::Prefix);
                    }
                    if counts {
                        self.segment = Some(index);
                    }
                    true
                }
                _ => false,
            };
            // A REX that something follows other than the opcode is ignored, so
            // whoever wrote it got something else than they asked for.
            if self.rex != 0 && (is_prefix || long && byte & 0xF0 == 0x40) {
                return Err(Fault::Prefix);
            }
            if long && byte & 0xF0 == 0x40 {
                self.rex = byte;
            } else if !is_prefix {
                break byte;
            }
        };
        if address_prefix {
            self.address_bits = if self.mode == Mode::Bits32 { 16 } else { 32 };
        }

        let mut map = ONE_BYTE;
        if opcode == 0x0F {
            opcode = self.byte()?;
            map = match opcode {
                0x38 => 2,
                0x3A => 3,
                0x0F => MAP_3DNOW,
                _ => 1,
            };
            if map == MAP_3DNOW {
                self.modrm = self.byte()?;
                self.read_memory()?;
            }
            if map != 1 {
                opcode = self.byte()?;
            }
        }
        let forms = &table().forms[map * 256 + usize::from(opcode)];
        let usable = |form: &&Form| if long { form.in_64 } else { form.in_32 };
        let uses_modrm = forms
            .iter()
            .find(usable)
            .ok_or(Fault::Undefined)?
            .uses_modrm;
        if uses_modrm && map != MAP_3DNOW {
            self.modrm = self.byte()?;
        }
        let form = forms
            .iter()
            .find(|form| {
                form.accepts(self.mode, self.modrm) && form.accepts_prefix(size_prefix, repeat)
            })
            .ok_or(Fault::Undefined)?;

        let mandatory = matches!(form.prefix, Prefix::Exactly(Some(0x66)));
        self.operand_bits = self.operand_size(form, size_prefix && !mandatory)?;
        // These name a register whatever the mod field says.
        if form.map == 1 && (0x20..=0x26).contains(&opcode) {
            self.modrm |= 0xC0;
        }
        if uses_modrm && map != MAP_3DNOW {
            self.read_memory()?;
        }

        let mut mnemonic = form.name(if form.name_by_address {
            self.address_bits
        } else {
            self.operand_bits
        });
        let mut operands = Vec::with_capacity(form.args.len());
        for &arg in &form.args {
            operands.push(self.operand(arg, opcode)?);
        }
        // 90 would exchange the accumulator with itself, and has names of its own.
        // 66 90 keeps the exchange, as in the assembler and `objdump`.
        let no_exchange = match repeat {
            _ if map != ONE_BYTE || opcode != 0x90 || self.rex_bit(0) != 0 => None,
            Some(0xF3) => Some("pause"),
            None if !size_prefix => Some("nop"),
            _ => None,
        };
        let mut prefix = None;
        if let Some(name) = no_exchange {
            mnemonic = name;
            operands.clear();
        } else if let (Some(repeat), Prefix::Any) = (repeat, form.prefix) {
            prefix = repeat_prefix(mnemonic, repeat, form.branch)?;
        }
        if lock {
            let locks = LOCKABLE.contains(&mnemonic);
            if !locks || !matches!(operands.first(), Some(Operand::Mem(_))) {
                return Err(Fault::Prefix);
            }
            prefix = Some("lock");
        }
        if mnemonic == "bswap" && self.operand_bits == 16 {
            return Err(Fault::Undefined);
        }

        let needs = self.needs(form, mnemonic, &operands);
        Ok(Inst {
            address: self.address,
            len: self.pos,
            mode: self.mode,
            prefix,
            mnemonic,
            operands,
            operand_bits: self.operand_bits,
            address_bits: self.address_bits,
            needs,
        })
    }

    fn operand_size(&self, form: &Form, size_prefix: bool) -> Result<u8, Fault> {
        if self.mode != Mode::Bits64 {
            return Ok(if size_prefix == (self.mode == Mode::Bits32) {
                16
            } else {
                32
            });
        }
        if self.rex_w() {
            // Intel reads a 64-bit offset through a far pointer, and AMD 32 bits.
            let far = form.args.contains(&Arg::RmMem(Width::Far));
            return if far {
                Err(Fault::VendorDependent)
            } else {
                Ok(64)
            };
        }
        // Intel ignores 66 on a near branch, and AMD cuts RIP to 16 bits. MOVSXD to a
        // 16-bit register reads 16 bits on Intel, and AMD has no such form.
        let differs = form.branch || form.args.contains(&Arg::Rm(Width::Upto32));
        match (size_prefix, form.branch) {
            (true, _) if differs => Err(Fault::VendorDependent),
            (true, _) => Ok(16),
            (false, true) => Ok(64),
            (false, false) => Ok(if form.default_64 { 64 } else { 32 }),
        }
    }

    fn width(&self, width: Width) -> u16 {
        let operand = u16::from(self.operand_bits);
        match width {
            Width::Fixed(bits) => bits,
            Width::Operand => operand,
            Width::Upto32 => operand.min(32),
            Width::Rex => 32 << u8::from(self.rex_w()),
            Width::Native if self.mode == Mode::Bits64 => 64,
            Width::Native => 32,
            Width::Far => 16 + operand,
            Width::Pair => 2 * operand,
            Width::Double => 64 << u8::from(self.rex_w()),
        }
    }

    fn gpr(&self, bits: u16, index: u8) -> Operand {
        // Without REX, byte registers 4 to 7 are the high halves of the first four.
        if bits == 8 && self.rex == 0 && index >= 4 {
            let class = RegClass::Gpr8High;
            return Operand::Reg(Reg { class, index });
        }
        Operand::Reg(Reg::gpr(bits, index))
    }

    fn sized_memory(&self, bits: u16) -> Option<Operand> {
        self.memory
            .map(|memory| Operand::Mem(Mem { bits, ..memory }))
    }

    fn operand(&mut self, arg: Arg, opcode: u8) -> Result<Operand, Fault> {
        let rm = self.modrm & 7;
        let reg = self.modrm >> 3 & 7;
        let (rm_full, reg_full) = (rm | self.rex_bit(0), reg | self.rex_bit(2));
        let plain = |class, index| Ok(Operand::Reg(Reg { class, index }));
        match arg {
            Arg::Rm(width) | Arg::RmReg(width) | Arg::RmMem(width) => {
                let bits = self.width(width);
                Ok(self.sized_memory(bits).unwrap_or(self.gpr(bits, rm_full)))
            }
            Arg::Reg(width) => Ok(self.gpr(self.width(width), reg_full)),
            Arg::OpcodeReg(width) => Ok(self.gpr(self.width(width), opcode & 7 | self.rex_bit(0))),
            Arg::Mm => plain(RegClass::Mmx, reg),
            Arg::MmRm(width) => match self.sized_memory(self.width(width)) {
                Some(memory) => Ok(memory),
                None => plain(RegClass::Mmx, rm),
            },
            Arg::Xmm => plain(RegClass::Xmm, reg_full),
            Arg::XmmRm(width) => match self.sized_memory(self.width(width)) {
                Some(memory) => Ok(memory),
                None => plain(RegClass::Xmm, rm_full),
            },
            Arg::StRm => plain(RegClass::St, rm),
            Arg::Special(class) => {
                let exists = match class {
                    // CS cannot be loaded, which is what 8E does.
                    RegClass::Seg => reg < 6 && (opcode != 0x8E || reg != 1),
                    RegClass::Control => matches!(reg_full, 0 | 2 | 3 | 4 | 8),
                    RegClass::Debug => reg_full < 8,
                    _ => reg >= 3,
                };
                let index = if class == RegClass::Seg {
                    reg
                } else {
                    reg_full
                };
                if exists {
                    plain(class, index)
                } else {
                    Err(Fault::Undefined)
                }
            }
            Arg::Fixed(reg) => Ok(Operand::Reg(reg)),
            Arg::Acc(width) => Ok(Operand::Reg(Reg::gpr(self.width(width), 0))),
            Arg::One => Ok(Operand::Imm { value: 1, bits: 8 }),
            Arg::Imm(width) => {
                // `Iz` stops at 32 bits and is sign-extended to a 64-bit operand.
                let bits = match width {
                    Width::Upto32 => self.operand_bits,
                    _ => self.width(width) as u8,
                };
                let value = self.signed(self.width(width))?;
                Ok(Operand::Imm { value, bits })
            }
            Arg::ImmSigned => Ok(Operand::Imm {
                value: self.signed(8)?,
                bits: self.operand_bits,
            }),
            Arg::Rel(width) => {
                let distance = self.signed(self.width(width))?;
                let end = self.address.wrapping_add(self.pos as u64);
                let target = end.wrapping_add(distance as u64);
                // A 16-bit IP wraps inside its segment. In 16-bit mode `address` is
                // the flat address, so what is above those 16 bits is the segment.
                Ok(Operand::Target(match (self.operand_bits, self.mode) {
                    (16, Mode::Bits16) => end & !0xFFFF | target & 0xFFFF,
                    (16, _) => target & 0xFFFF,
                    (32, _) => target & 0xFFFF_FFFF,
                    _ => target,
                }))
            }
            Arg::FarImm => {
                let offset = self.signed(u16::from(self.operand_bits))?;
                let mask = u32::MAX >> (32 - self.operand_bits);
                Ok(Operand::Far {
                    offset: offset as u32 & mask,
                    selector: self.signed(16)? as u16,
                })
            }
            Arg::Moffs(width) => {
                let disp = self.signed(u16::from(self.address_bits))?;
                Ok(Operand::Mem(Mem {
                    bits: self.width(width),
                    segment: self.segment_reg(),
                    base: None,
                    index: None,
                    disp: self.absolute(disp),
                }))
            }
            Arg::Source(width) => Ok(self.string(self.width(width), 6, self.segment)),
            Arg::Dest(width) => Ok(self.string(self.width(width), 7, Some(ES))),
            Arg::Table => Ok(self.string(8, 3, self.segment)),
        }
    }

    /// The implied memory operand of a string instruction or XLAT, whose segment is
    /// always written.
    fn string(&self, bits: u16, base: u8, segment: Option<u8>) -> Operand {
        Operand::Mem(Mem {
            bits,
            segment: Some(Reg {
                class: RegClass::Seg,
                index: segment.unwrap_or(DS),
            }),
            base: Some(Reg::gpr(u16::from(self.address_bits), base)),
            index: None,
            disp: 0,
        })
    }

    fn segment_reg(&self) -> Option<Reg> {
        let class = RegClass::Seg;
        self.segment.map(|index| Reg { class, index })
    }

    /// A displacement that is a whole address: unsigned, unless it is 64 bits.
    fn absolute(&self, disp: i64) -> i64 {
        match self.address_bits {
            16 => disp & 0xFFFF,
            32 => disp & 0xFFFF_FFFF,
            _ => disp,
        }
    }

    /// Reads what follows ModRM when it names memory.
    fn read_memory(&mut self) -> Result<(), Fault> {
        let (kind, rm) = (self.modrm >> 6, self.modrm & 7);
        if kind == 3 {
            return Ok(());
        }
        let bits = u16::from(self.address_bits);
        let (mut base, mut index) = (None, None);
        let mut disp_bits = [0, 8, bits.min(32)][usize::from(kind)];
        if bits == 16 {
            // BX+SI, BX+DI, BP+SI, BP+DI, SI, DI, BP, BX.
            let (b, i) = [
                (3, Some(6)),
                (3, Some(7)),
                (5, Some(6)),
                (5, Some(7)),
                (6, None),
                (7, None),
                (5, None),
                (3, None),
            ][usize::from(rm)];
            if kind == 0 && rm == 6 {
                disp_bits = 16;
            } else {
                base = Some(Reg::gpr(16, b));
                index = i.map(|i| (Reg::gpr(16, i), 1));
            }
        } else if rm == 4 {
            let sib = self.byte()?;
            let i = sib >> 3 & 7 | self.rex_bit(1);
            if i != 4 {
                index = Some((Reg::gpr(bits, i), 1 << (sib >> 6)));
            }
            if kind == 0 && sib & 7 == 5 {
                disp_bits = 32;
            } else {
                base = Some(Reg::gpr(bits, sib & 7 | self.rex_bit(0)));
            }
        } else if kind == 0 && rm == 5 {
            disp_bits = 32;
            if self.mode == Mode::Bits64 {
                base = Some(Reg {
                    class: RegClass::Ip,
                    index: self.address_bits,
                });
            }
        } else {
            base = Some(Reg::gpr(bits, rm | self.rex_bit(0)));
        }
        let disp = if disp_bits == 0 {
            0
        } else {
            self.signed(disp_bits)?
        };
        let whole = base.is_none() && index.is_none();
        self.memory = Some(Mem {
            bits: 0,
            segment: self.segment_reg(),
            base,
            index,
            disp: if whole { self.absolute(disp) } else { disp },
        });
        Ok(())
    }

    /// The features of the row, and those that come from the mode, the sizes and the
    /// registers used.
    fn needs(&self, form: &Form, mnemonic: &str, operands: &[Operand]) -> Features {
        let mut needs = form.needs;
        let mut add = |name| needs = needs.union(Features::of(name));
        let past_ds = |reg: Reg| reg.class == RegClass::Seg && reg.index >= FS;
        // An 8086 has no 32-bit operand or address, no FS, no GS, and one mode.
        let on_8086 = self.mode == Mode::Bits16
            && self.address_bits == 16
            && self.operand_bits == 16
            && !self.segment_reg().is_some_and(past_ds)
            && !operands
                .iter()
                .any(|operand| matches!(operand, Operand::Reg(reg) if past_ds(*reg)));
        if !on_8086 {
            add("ia32");
        }
        if self.mode == Mode::Bits64 {
            add("lm");
        }
        match mnemonic {
            "lahf" | "sahf" if self.mode == Mode::Bits64 => add("lahf_lm"),
            "cmpxchg16b" => add("cx16"),
            // Every processor with long mode has SYSCALL in it.
            "syscall" | "sysret" if self.mode == Mode::Bits64 => {
                return Features::of("ia32 lm");
            }
            "mov" => {
                let cr4 = Operand::Reg(Reg {
                    class: RegClass::Control,
                    index: 4,
                });
                if operands.contains(&cr4) {
                    add("cr4");
                }
            }
            _ => {}
        }
        needs
    }
}

/// What F2 or F3 means before an instruction whose row does not mention them.
/// `near` is whether it is a near branch.
fn repeat_prefix(name: &str, byte: u8, near: bool) -> Result<Option<&'static str>, Fault> {
    let counted = name.starts_with("loop") || name.ends_with("cxz");
    match (name, byte) {
        ("cmps" | "scas", 0xF3) => Ok(Some("repz")),
        ("cmps" | "scas", _) => Ok(Some("repnz")),
        ("movs" | "stos" | "lods" | "ins" | "outs", 0xF3) => Ok(Some("rep")),
        // Compilers write `rep ret` for old branch predictors, and F2 before a near
        // branch is the BND of MPX. Both run as the plain branch.
        ("ret", 0xF3) => Ok(None),
        (_, 0xF2) if near && !counted => Ok(None),
        _ => Err(Fault::Prefix),
    }
}
