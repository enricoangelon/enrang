//! The text form, which `parse` reads back.

use std::fmt::{self, Display, Formatter};

use enrang_target::{Cond, Width};

use crate::inst::*;

/// The names of conditions, by number.
pub(crate) const CONDS: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];

pub(crate) fn width(w: Width) -> &'static str {
    ["b", "w", "d", "q"][w as usize]
}

pub(crate) fn cond(cc: Cond) -> &'static str {
    CONDS[usize::from(cc.number())]
}

fn sign(signed: bool) -> &'static str {
    if signed { "i" } else { "u" }
}

fn fp(w: FpWidth) -> &'static str {
    match w {
        FpWidth::S => "s",
        FpWidth::D => "d",
    }
}

impl Display for VReg {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

impl Display for BlockId {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "b{}", self.0)
    }
}

impl Display for Val {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Val::V(v) => write!(f, "{v}"),
            Val::Imm(i) => write!(f, "{i}"),
        }
    }
}

/// Text in quotes, with `"`, `\` and control characters escaped.
fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' | '\\' => out.extend(['\\', c]),
            '\n' => out.push_str("\\n"),
            _ => out.push(c),
        }
    }
    out + "\""
}

/// A name as it is, or in quotes when it has unusual characters.
fn named(name: &str) -> String {
    if !name.is_empty() && name.chars().all(is_plain) {
        name.to_string()
    } else {
        quoted(name)
    }
}

pub(crate) fn is_plain(c: char) -> bool {
    c.is_ascii_alphanumeric() || "_.$".contains(c)
}

/// How symbols are called.
pub type Names<'a> = &'a dyn Fn(Sym) -> String;

struct Printer<'a> {
    names: Names<'a>,
}

impl Printer<'_> {
    fn sym(&self, s: Sym) -> String {
        format!("@{}", named(&(self.names)(s)))
    }

    fn mem(&self, m: &Mem) -> String {
        let mut out = match m.base {
            Base::V(v) => format!("[{v}"),
            Base::Slot(s) => format!("[s{}", s.0),
            Base::Sym(s) => format!("[{}", self.sym(s)),
        };
        if let Some((v, scale)) = m.index {
            out += &format!(" + {v}*{scale}");
        }
        match m.disp {
            0 => {}
            d if d < 0 => out += &format!(" - {}", d.unsigned_abs()),
            d => out += &format!(" + {d}"),
        }
        out + "]"
    }

    fn inst(&self, inst: &Inst) -> String {
        let mem = |m: &Mem| self.mem(m);
        match inst {
            Inst::Mov { dst, src } => format!("{dst} = {src}"),
            Inst::MovImm64 { dst, imm } => format!("{dst} = imm {imm:#x}"),
            Inst::MovBits { dst, src, w } => format!("{dst} = bits.{} {src}", fp(*w)),
            Inst::Ext {
                dst,
                src,
                from,
                signed,
            } => format!("{dst} = ext.{}.{} {src}", width(*from), sign(*signed)),
            Inst::Load { dst, mem: m, w } => format!("{dst} = load.{} {}", width(*w), mem(m)),
            Inst::LoadExt {
                dst,
                mem: m,
                from,
                signed,
            } => format!(
                "{dst} = loadext.{}.{} {}",
                width(*from),
                sign(*signed),
                mem(m)
            ),
            Inst::Store { mem: m, src, w } => format!("store.{} {}, {src}", width(*w), mem(m)),
            Inst::Lea { dst, mem: m } => format!("{dst} = lea {}", mem(m)),
            Inst::Alu { op, dst, a, b, w } => {
                format!("{dst} = {}.{} {a}, {b}", op.name(), width(*w))
            }
            Inst::Unary { op, dst, a, w } => format!("{dst} = {}.{} {a}", op.name(), width(*w)),
            Inst::Checked {
                op,
                dst,
                a,
                b,
                w,
                signed,
                site,
            } => format!(
                "{dst} = {}.{}.{} {a}, {b} !{}",
                op.name(),
                width(*w),
                sign(*signed),
                site.0
            ),
            Inst::Div {
                op,
                dst,
                a,
                b,
                w,
                signed,
            } => format!(
                "{dst} = {}.{}.{} {a}, {b}",
                op.name(),
                width(*w),
                sign(*signed)
            ),
            Inst::Shift {
                op,
                dst,
                a,
                count,
                w,
            } => format!("{dst} = {}.{} {a}, {count}", op.name(), width(*w)),
            Inst::Guard { cc, a, b, w, site } => {
                format!("guard.{}.{} {a}, {b} !{}", cond(*cc), width(*w), site.0)
            }
            Inst::Set { cc, dst, a, b, w } => {
                format!("{dst} = set.{}.{} {a}, {b}", cond(*cc), width(*w))
            }
            Inst::Fp { op, dst, a, b, w } => {
                format!("{dst} = {}.{} {a}, {b}", op.name(), fp(*w))
            }
            Inst::Sqrt { dst, a, w } => format!("{dst} = sqrt.{} {a}", fp(*w)),
            Inst::FpSet { cc, dst, a, b, w } => {
                format!("{dst} = fset.{}.{} {a}, {b}", cc.name(), fp(*w))
            }
            Inst::FpConv { dst, src, from } => format!("{dst} = fconv.{} {src}", fp(*from)),
            Inst::IntToFp {
                dst,
                src,
                signed,
                w,
            } => format!("{dst} = itof.{}.{} {src}", sign(*signed), fp(*w)),
            Inst::FpToInt {
                dst,
                src,
                from,
                to,
                signed,
                site,
            } => format!(
                "{dst} = ftoi.{}.{}.{} {src} !{}",
                fp(*from),
                width(*to),
                sign(*signed),
                site.0
            ),
            Inst::Copy { dst, src, bytes } => format!("copy {}, {}, {bytes}", mem(dst), mem(src)),
            Inst::CopyDyn {
                dst,
                src,
                bytes,
                overlap,
            } => {
                let op = if *overlap { "movedyn" } else { "copydyn" };
                format!("{op} {dst}, {src}, {bytes}")
            }
            Inst::Fill { dst, byte, bytes } => format!("fill {}, {byte}, {bytes}", mem(dst)),
            Inst::FillDyn { dst, byte, bytes } => format!("filldyn {dst}, {byte}, {bytes}"),
            Inst::Atomic {
                op,
                dst,
                mem: m,
                val,
                expected,
                w,
            } => {
                let dst = dst.map(|d| format!("{d} = ")).unwrap_or_default();
                let expected = expected.map(|e| format!(", {e}")).unwrap_or_default();
                format!(
                    "{dst}atomic.{}.{} {}, {val}{expected}",
                    op.name(),
                    width(*w),
                    mem(m)
                )
            }
            Inst::Fence => "fence".into(),
            Inst::Call {
                target,
                args,
                ret,
                loc,
            } => {
                let ret = ret.map(|d| format!("{d} = ")).unwrap_or_default();
                let target = match target {
                    Target::Sym(s) => self.sym(*s),
                    Target::Ptr(v) => v.to_string(),
                    Target::Mem(m) => mem(m),
                };
                let args: Vec<String> = (args.iter())
                    .map(|a| match a {
                        Arg::Val(v) => v.to_string(),
                        Arg::None(Class::G) => "?g".into(),
                        Arg::None(Class::X) => "?x".into(),
                    })
                    .collect();
                format!("{ret}call {target}({}){}", args.join(", "), at(*loc))
            }
            Inst::Asm(asm) => {
                let bound = |list: &[(Phys, VReg)]| {
                    let list: Vec<String> = (list.iter())
                        .map(|(p, v)| format!("{}: {v}", p.name()))
                        .collect();
                    list.join(", ")
                };
                let clobbers: Vec<String> = asm.clobbers.iter().map(|p| p.name()).collect();
                format!(
                    "asm {} in({}) out({}) clobber({})",
                    quoted(&asm.text),
                    bound(&asm.ins),
                    bound(&asm.outs),
                    clobbers.join(", ")
                )
            }
            Inst::Jmp(b) => format!("jmp {b}"),
            Inst::Branch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => format!(
                "br.{}.{} {a}, {b} ? {then_} : {else_}",
                cond(*cc),
                width(*w)
            ),
            Inst::FpBranch {
                cc,
                a,
                b,
                w,
                then_,
                else_,
            } => format!("fbr.{}.{} {a}, {b} ? {then_} : {else_}", cc.name(), fp(*w)),
            Inst::Ret(None) => "ret".into(),
            Inst::Ret(Some(v)) => format!("ret {v}"),
            Inst::Trap => "trap".into(),
        }
    }

    fn site(&self, site: &Site) -> String {
        let args: Vec<String> = (site.args.iter())
            .map(|a| match a {
                SiteArg::Int(v, w, signed) => {
                    format!("{}.{} {v}", width(*w), sign(*signed))
                }
                SiteArg::Fp(v) => format!("fp {v}"),
                SiteArg::Wide(i) => format!("imm {i:#x}"),
                SiteArg::Addr(s) => self.sym(*s),
            })
            .collect();
        format!(
            "{}({}){}",
            self.sym(site.target),
            args.join(", "),
            at(site.loc)
        )
    }
}

fn at(loc: Option<SrcLoc>) -> String {
    loc.map(|l| format!(" #{}", l.0)).unwrap_or_default()
}

/// Writes a function with its symbols by name.
pub fn print(f: &LirFn, names: Names) -> String {
    let p = Printer { names };
    let params: Vec<String> = f.params.iter().map(VReg::to_string).collect();
    let classes: String = (f.vregs.iter())
        .map(|c| if *c == Class::G { 'g' } else { 'x' })
        .collect();
    let mut out = format!("fn {}({}) {{\n", named(&f.name), params.join(", "));
    if !classes.is_empty() {
        out += &format!("  regs {classes}\n");
    }
    for (i, s) in f.slots.iter().enumerate() {
        out += &format!("  slot s{i}: {}, {}\n", s.size, s.align);
    }
    for (i, block) in f.blocks.iter().enumerate() {
        out += &format!("b{i}:\n");
        for inst in block {
            out += &format!("  {}\n", p.inst(inst));
        }
    }
    for (i, site) in f.sites.iter().enumerate() {
        out += &format!("site {i}: {}\n", p.site(site));
    }
    out + "}\n"
}
