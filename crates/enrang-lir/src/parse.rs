//! Reads what `print` writes.

use enrang_target::{Cond, Width};

use crate::inst::*;
use crate::print::{CONDS, is_plain};

/// Reads functions, numbering each symbol through `sym`.
pub fn parse(text: &str, sym: &mut dyn FnMut(&str) -> Sym) -> Result<Vec<LirFn>, String> {
    let mut p = Parser {
        text,
        at: 0,
        sym,
        x: Vec::new(),
    };
    let mut out = Vec::new();
    while !p.rest().is_empty() {
        out.push(p.function()?);
    }
    Ok(out)
}

struct Parser<'a> {
    text: &'a str,
    at: usize,
    sym: &'a mut dyn FnMut(&str) -> Sym,
    x: Vec<Class>,
}

type Res<T> = Result<T, String>;

impl<'a> Parser<'a> {
    /// What is left after spaces and `;` comments.
    fn rest(&mut self) -> &'a str {
        loop {
            let rest = self.text[self.at..].trim_start();
            self.at = self.text.len() - rest.len();
            if !rest.starts_with(';') {
                return rest;
            }
            self.at += rest.find('\n').unwrap_or(rest.len());
        }
    }

    fn fail<T>(&mut self, wanted: &str) -> Res<T> {
        let rest = self.rest();
        let line = self.text[..self.at].matches('\n').count() + 1;
        let found: String = rest.chars().take(20).collect();
        Err(format!("line {line}: expected {wanted}, found `{found}`"))
    }

    fn eat(&mut self, token: &str) -> bool {
        let found = self.rest().starts_with(token);
        if found {
            self.at += token.len();
        }
        found
    }

    fn expect(&mut self, token: &str) -> Res<()> {
        if self.eat(token) {
            Ok(())
        } else {
            self.fail(&format!("`{token}`"))
        }
    }

    /// Letters, digits, `_`, `.` and `$`.
    fn word(&mut self) -> Res<&'a str> {
        let rest = self.rest();
        let len = rest.find(|c| !is_plain(c)).unwrap_or(rest.len());
        if len == 0 {
            return self.fail("a word");
        }
        self.at += len;
        Ok(&rest[..len])
    }

    fn peek_word(&mut self) -> &'a str {
        let at = self.at;
        let word = self.word().unwrap_or_default();
        self.at = at;
        word
    }

    fn quoted(&mut self) -> Res<String> {
        self.expect("\"")?;
        let mut out = String::new();
        let mut chars = self.text[self.at..].char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => {
                    self.at += i + 1;
                    return Ok(out);
                }
                '\\' => match chars.next() {
                    Some((_, 'n')) => out.push('\n'),
                    Some((_, c)) => out.push(c),
                    None => break,
                },
                _ => out.push(c),
            }
        }
        self.fail("a closing quote")
    }

    fn name(&mut self) -> Res<String> {
        if self.rest().starts_with('"') {
            self.quoted()
        } else {
            self.word().map(str::to_string)
        }
    }

    fn symbol(&mut self) -> Res<Sym> {
        self.expect("@")?;
        let name = self.name()?;
        Ok((self.sym)(&name))
    }

    fn uint(&mut self) -> Res<u64> {
        let at = self.at;
        let word = self.word()?;
        let parsed = match word.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => word.parse(),
        };
        parsed.or_else(|_| {
            self.at = at;
            self.fail("a number")
        })
    }

    fn u32(&mut self) -> Res<u32> {
        let n = self.uint()?;
        u32::try_from(n).or_else(|_| self.fail("a 32-bit number"))
    }

    fn i32(&mut self) -> Res<i32> {
        let negative = self.eat("-");
        let n = i64::from(self.u32()?);
        i32::try_from(if negative { -n } else { n }).or_else(|_| self.fail("a 32-bit number"))
    }

    /// `prefix` and a number, as `v3`.
    fn numbered(&mut self, prefix: char) -> Res<u32> {
        let at = self.at;
        let word = self.word()?;
        match word.strip_prefix(prefix).map(str::parse) {
            Some(Ok(n)) => Ok(n),
            _ => {
                self.at = at;
                self.fail(&format!("`{prefix}` and a number"))
            }
        }
    }

    fn vreg(&mut self) -> Res<VReg> {
        let v = VReg(self.numbered('v')?);
        if v.index() < self.x.len() {
            Ok(v)
        } else {
            self.fail("a register that `regs` lists")
        }
    }

    fn block(&mut self) -> Res<BlockId> {
        self.numbered('b').map(BlockId)
    }

    fn is_vreg(&mut self) -> bool {
        self.peek_word().starts_with('v')
    }

    fn val(&mut self) -> Res<Val> {
        if self.is_vreg() {
            self.vreg().map(Val::V)
        } else {
            self.i32().map(Val::Imm)
        }
    }

    fn mem(&mut self) -> Res<Mem> {
        self.expect("[")?;
        let base = if self.rest().starts_with('@') {
            Base::Sym(self.symbol()?)
        } else if self.is_vreg() {
            Base::V(self.vreg()?)
        } else {
            Base::Slot(SlotId(self.numbered('s')?))
        };
        let mut mem = Mem::at(base, 0);
        while !self.eat("]") {
            let negative = self.eat("-");
            if !negative {
                self.expect("+")?;
            }
            if self.is_vreg() {
                let index = self.vreg()?;
                self.expect("*")?;
                mem.index = Some((index, self.u32()? as u8));
            } else {
                let n = i64::from(self.u32()?);
                let Ok(n) = i32::try_from(if negative { -n } else { n }) else {
                    return self.fail("a 32-bit number");
                };
                mem.disp = n;
            }
        }
        Ok(mem)
    }

    fn site_ref(&mut self) -> Res<SiteId> {
        self.expect("!")?;
        self.u32().map(SiteId)
    }

    fn loc(&mut self) -> Res<Option<SrcLoc>> {
        if self.eat("#") {
            self.u32().map(|n| Some(SrcLoc(n)))
        } else {
            Ok(None)
        }
    }

    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        self.expect("(")?;
        let mut out = Vec::new();
        while !self.eat(")") {
            if !out.is_empty() {
                self.expect(",")?;
            }
            out.push(item(self)?);
        }
        Ok(out)
    }

    fn function(&mut self) -> Res<LirFn> {
        self.expect("fn")?;
        let mut f = LirFn {
            name: self.name()?,
            ..LirFn::default()
        };
        let params = self.list(|p| p.numbered('v').map(VReg))?;
        self.expect("{")?;
        if self.eat("regs") {
            for c in self.word()?.chars() {
                f.vregs.push(match c {
                    'g' => Class::G,
                    'x' => Class::X,
                    _ => return self.fail("`g` or `x` for each register"),
                });
            }
        }
        if params.iter().any(|p| p.index() >= f.vregs.len()) {
            return self.fail("parameters that `regs` lists");
        }
        f.params = params;
        self.x.clone_from(&f.vregs);
        while self.eat("slot") {
            self.numbered('s')?;
            self.expect(":")?;
            let size = self.u32()?;
            self.expect(",")?;
            let align = self.u32()?;
            f.slot(size, align);
        }
        while !self.eat("}") {
            if self.eat("site") {
                self.u32()?;
                self.expect(":")?;
                let site = Site {
                    target: self.symbol()?,
                    args: self.list(Parser::site_arg)?,
                    loc: self.loc()?,
                };
                f.sites.push(site);
                continue;
            }
            self.block()?;
            self.expect(":")?;
            let mut insts = Vec::new();
            while !insts.last().is_some_and(Inst::ends_block) {
                insts.push(self.inst()?);
            }
            f.blocks.push(insts);
        }
        Ok(f)
    }

    fn site_arg(&mut self) -> Res<SiteArg> {
        if self.rest().starts_with('@') {
            return self.symbol().map(SiteArg::Addr);
        }
        let mut op = self.op()?;
        Ok(match op.name {
            "fp" => SiteArg::Fp(self.vreg()?),
            "imm" => SiteArg::Wide(self.uint()?),
            _ => {
                op.back();
                let (w, signed) = (op.width()?, op.signed()?);
                SiteArg::Int(self.val()?, w, signed)
            }
        })
    }

    /// An operation's name and its suffixes.
    fn op(&mut self) -> Res<Op<'a>> {
        let word = self.word()?;
        let mut parts = word.split('.');
        let name = parts.next().unwrap_or_default();
        Ok(Op {
            word,
            name,
            parts: parts.collect::<Vec<_>>().into_iter(),
        })
    }

    fn inst(&mut self) -> Res<Inst> {
        if !self.is_vreg() {
            return self.effect(None);
        }
        let dst = self.vreg()?;
        self.expect("=")?;
        let rest = self.rest();
        if self.is_vreg() || rest.starts_with(|c: char| c == '-' || c.is_ascii_digit()) {
            let src = self.val()?;
            return Ok(Inst::Mov { dst, src });
        }
        let at = self.at;
        let mut op = self.op()?;
        if let Some(inst) = self.value(dst, &mut op)? {
            return Ok(inst);
        }
        self.at = at;
        self.effect(Some(dst))
    }

    /// Something whose point is its result.
    fn value(&mut self, dst: VReg, op: &mut Op) -> Res<Option<Inst>> {
        if let Some(&alu) = AluOp::ALL.iter().find(|o| o.name() == op.name) {
            let w = op.width()?;
            let signed = op.signed().ok();
            let a = self.val()?;
            self.expect(",")?;
            let b = self.val()?;
            return Ok(Some(match signed {
                None => Inst::Alu {
                    op: alu,
                    dst,
                    a,
                    b,
                    w,
                },
                Some(signed) => Inst::Checked {
                    op: alu,
                    dst,
                    a,
                    b,
                    w,
                    signed,
                    site: self.site_ref()?,
                },
            }));
        }
        if let Some(&unary) = UnaryOp::ALL.iter().find(|o| o.name() == op.name) {
            let (w, a) = (op.width()?, self.vreg()?);
            return Ok(Some(Inst::Unary {
                op: unary,
                dst,
                a,
                w,
            }));
        }
        if let Some(&div) = DivOp::ALL.iter().find(|o| o.name() == op.name) {
            let (w, signed) = (op.width()?, op.signed()?);
            let a = self.val()?;
            self.expect(",")?;
            let b = self.val()?;
            return Ok(Some(Inst::Div {
                op: div,
                dst,
                a,
                b,
                w,
                signed,
            }));
        }
        if let Some(&shift) = ShiftOp::ALL.iter().find(|o| o.name() == op.name) {
            let (w, a) = (op.width()?, self.val()?);
            self.expect(",")?;
            let count = self.val()?;
            return Ok(Some(Inst::Shift {
                op: shift,
                dst,
                a,
                count,
                w,
            }));
        }
        if let Some(&fp) = FpOp::ALL.iter().find(|o| o.name() == op.name) {
            let (w, a) = (op.fp()?, self.vreg()?);
            self.expect(",")?;
            let b = self.vreg()?;
            return Ok(Some(Inst::Fp {
                op: fp,
                dst,
                a,
                b,
                w,
            }));
        }
        Ok(Some(match op.name {
            "imm" => Inst::MovImm64 {
                dst,
                imm: self.uint()?,
            },
            "bits" => Inst::MovBits {
                dst,
                w: op.fp()?,
                src: self.vreg()?,
            },
            "ext" => Inst::Ext {
                dst,
                from: op.width()?,
                signed: op.signed()?,
                src: self.vreg()?,
            },
            "load" => Inst::Load {
                dst,
                w: op.width()?,
                mem: self.mem()?,
            },
            "loadext" => Inst::LoadExt {
                dst,
                from: op.width()?,
                signed: op.signed()?,
                mem: self.mem()?,
            },
            "lea" => Inst::Lea {
                dst,
                mem: self.mem()?,
            },
            "set" => {
                let (cc, w, a) = (op.cond()?, op.width()?, self.val()?);
                self.expect(",")?;
                let b = self.val()?;
                Inst::Set { cc, dst, a, b, w }
            }
            "sqrt" => Inst::Sqrt {
                dst,
                w: op.fp()?,
                a: self.vreg()?,
            },
            "fset" => {
                let (cc, w, a) = (op.fp_cond()?, op.fp()?, self.vreg()?);
                self.expect(",")?;
                let b = self.vreg()?;
                Inst::FpSet { cc, dst, a, b, w }
            }
            "fconv" => Inst::FpConv {
                dst,
                from: op.fp()?,
                src: self.vreg()?,
            },
            "itof" => Inst::IntToFp {
                dst,
                signed: op.signed()?,
                w: op.fp()?,
                src: self.vreg()?,
            },
            "ftoi" => Inst::FpToInt {
                dst,
                from: op.fp()?,
                to: op.width()?,
                signed: op.signed()?,
                src: self.vreg()?,
                site: self.site_ref()?,
            },
            _ => return Ok(None),
        }))
    }

    /// Something that has a result only at times, or never.
    fn effect(&mut self, dst: Option<VReg>) -> Res<Inst> {
        let at = self.at;
        let mut op = self.op()?;
        Ok(match op.name {
            "store" => {
                let (w, mem) = (op.width()?, self.mem()?);
                self.expect(",")?;
                let src = self.val()?;
                Inst::Store { mem, src, w }
            }
            "guard" => {
                let (cc, w, a) = (op.cond()?, op.width()?, self.val()?);
                self.expect(",")?;
                let b = self.val()?;
                let site = self.site_ref()?;
                Inst::Guard { cc, a, b, w, site }
            }
            "copy" => {
                let dst = self.mem()?;
                self.expect(",")?;
                let src = self.mem()?;
                self.expect(",")?;
                let bytes = self.u32()?;
                Inst::Copy { dst, src, bytes }
            }
            "copydyn" | "movedyn" => {
                let overlap = op.name == "movedyn";
                let dst = self.vreg()?;
                self.expect(",")?;
                let src = self.vreg()?;
                self.expect(",")?;
                let bytes = self.vreg()?;
                Inst::CopyDyn {
                    dst,
                    src,
                    bytes,
                    overlap,
                }
            }
            "fill" => {
                let dst = self.mem()?;
                self.expect(",")?;
                let byte = self.u32()? as u8;
                self.expect(",")?;
                let bytes = self.u32()?;
                Inst::Fill { dst, byte, bytes }
            }
            "filldyn" => {
                let dst = self.vreg()?;
                self.expect(",")?;
                let byte = self.val()?;
                self.expect(",")?;
                let bytes = self.vreg()?;
                Inst::FillDyn { dst, byte, bytes }
            }
            "atomic" => {
                let name = op.part();
                let Some(&kind) = AtomicOp::ALL.iter().find(|o| o.name() == name) else {
                    return self.fail("an atomic operation");
                };
                let (w, mem) = (op.width()?, self.mem()?);
                self.expect(",")?;
                let val = self.val()?;
                let expected = match self.eat(",") {
                    true => Some(self.vreg()?),
                    false => None,
                };
                Inst::Atomic {
                    op: kind,
                    dst,
                    mem,
                    val,
                    expected,
                    w,
                }
            }
            "fence" => Inst::Fence,
            "call" => {
                let rest = self.rest();
                let target = if rest.starts_with('@') {
                    Target::Sym(self.symbol()?)
                } else if rest.starts_with('[') {
                    Target::Mem(self.mem()?)
                } else {
                    Target::Ptr(self.vreg()?)
                };
                let args = self.list(|p| {
                    if p.eat("?g") {
                        Ok(Arg::None(Class::G))
                    } else if p.eat("?x") {
                        Ok(Arg::None(Class::X))
                    } else {
                        p.val().map(Arg::Val)
                    }
                })?;
                Inst::Call {
                    target,
                    args,
                    ret: dst,
                    loc: self.loc()?,
                }
            }
            "asm" => {
                let text = self.quoted()?;
                let bound = |p: &mut Self| {
                    let reg = p.phys()?;
                    p.expect(":")?;
                    Ok((reg, p.vreg()?))
                };
                self.expect("in")?;
                let ins = self.list(bound)?;
                self.expect("out")?;
                let outs = self.list(bound)?;
                self.expect("clobber")?;
                let clobbers = self.list(Parser::phys)?;
                Inst::Asm(Box::new(Asm {
                    text,
                    ins,
                    outs,
                    clobbers,
                }))
            }
            "jmp" => Inst::Jmp(self.block()?),
            "br" => {
                let (cc, w, a) = (op.cond()?, op.width()?, self.val()?);
                self.expect(",")?;
                let b = self.val()?;
                let (then_, else_) = self.arms()?;
                Inst::Branch {
                    cc,
                    a,
                    b,
                    w,
                    then_,
                    else_,
                }
            }
            "fbr" => {
                let (cc, w, a) = (op.fp_cond()?, op.fp()?, self.vreg()?);
                self.expect(",")?;
                let b = self.vreg()?;
                let (then_, else_) = self.arms()?;
                Inst::FpBranch {
                    cc,
                    a,
                    b,
                    w,
                    then_,
                    else_,
                }
            }
            "ret" => Inst::Ret(match self.is_vreg() {
                true => Some(self.vreg()?),
                false => None,
            }),
            "trap" => Inst::Trap,
            _ => {
                self.at = at;
                return self.fail("an instruction");
            }
        })
    }

    fn arms(&mut self) -> Res<(BlockId, BlockId)> {
        self.expect("?")?;
        let then_ = self.block()?;
        self.expect(":")?;
        Ok((then_, self.block()?))
    }

    fn phys(&mut self) -> Res<Phys> {
        let name = self.word()?;
        match Phys::parse(name) {
            Some(p) => Ok(p),
            None => self.fail("a register before this"),
        }
    }
}

/// An operation as written, `add.q.i`.
struct Op<'a> {
    word: &'a str,
    name: &'a str,
    parts: std::vec::IntoIter<&'a str>,
}

impl<'a> Op<'a> {
    fn part(&mut self) -> &'a str {
        self.parts.next().unwrap_or_default()
    }

    /// Takes the name as the first suffix.
    fn back(&mut self) {
        self.parts = self.word.split('.').collect::<Vec<_>>().into_iter();
    }

    fn width(&mut self) -> Res<Width> {
        Ok(match self.part() {
            "b" => Width::B,
            "w" => Width::W,
            "d" => Width::D,
            "q" => Width::Q,
            _ => return Err(format!("`{}` lacks a width", self.word)),
        })
    }

    fn signed(&mut self) -> Res<bool> {
        match self.part() {
            "i" => Ok(true),
            "u" => Ok(false),
            _ => Err(format!("`{}` lacks `i` or `u`", self.word)),
        }
    }

    fn fp(&mut self) -> Res<FpWidth> {
        match self.part() {
            "s" => Ok(FpWidth::S),
            "d" => Ok(FpWidth::D),
            _ => Err(format!("`{}` lacks `s` or `d`", self.word)),
        }
    }

    fn cond(&mut self) -> Res<Cond> {
        let part = self.part();
        match CONDS.iter().position(|c| *c == part) {
            Some(n) => Ok(Cond::ALL[n]),
            None => Err(format!("`{}` lacks a condition", self.word)),
        }
    }

    fn fp_cond(&mut self) -> Res<FpCond> {
        let part = self.part();
        let found = FpCond::ALL.iter().find(|c| c.name() == part);
        found
            .copied()
            .ok_or_else(|| format!("`{}` lacks a condition", self.word))
    }
}
