//! Statements and operands.

use std::collections::BTreeMap;
use std::ops::Range;

use enrang_target::Reg;

use super::names::{self, Named};
use super::tokens::{Spanned, Token, statements};
use super::{Inline, InlineError, InlineErrorKind, InlineOptions, Item, Labels};
use crate::assembler::{Assembler, Count, FixupKind, LayoutError, Prefix};
use crate::encode::Refusal;
use crate::form::{Form, Kind, forms_of};
use crate::mnemonic::Mnemonic;
use crate::operand::{Label, Mem, MemSize, Operand, SegReg, SymbolRef, Width};

/// Reads a template, or gives everything that is wrong with it, in the order of the text.
pub fn parse_inline(src: &str, options: &InlineOptions) -> Result<Inline, Vec<InlineError>> {
    let mut errors = Vec::new();
    let statements = statements(src, &mut errors);

    let mut labels = BTreeMap::new();
    for (name, range) in statements.iter().flat_map(|statement| labels_of(statement)) {
        let kind = if names::register(&name.to_ascii_lowercase()).is_some() {
            InlineErrorKind::Syntax("a register cannot name a label")
        } else if labels.contains_key(name) {
            InlineErrorKind::DuplicateLabel {
                name: name.to_owned(),
            }
        } else {
            labels.insert(name, (Label(labels.len() as u32), range.start));
            continue;
        };
        errors.push(InlineError {
            range: range.clone(),
            kind,
        });
    }

    let mut code = Assembler::new(options.mode, options.allowed);
    let mut reader = Reader {
        src,
        options,
        out: Inline {
            labels: labels.len() as u32,
            align: 1,
            ..Inline::default()
        },
        placed: Labels::new(&mut code, labels.len() as u32),
        code,
        labels,
        pieces: Vec::new(),
        errors,
    };
    for statement in &statements {
        reader.statement(statement);
    }
    let (_, unfit) = reader.code.layout();
    for (piece, error) in unfit {
        let (range, name) = reader.pieces[piece].clone();
        let kind = match error {
            LayoutError::TooFar => InlineErrorKind::TooFar,
            LayoutError::Level(missing) => InlineErrorKind::Level {
                form: name.clone(),
                name,
                missing,
            },
            LayoutError::Times(count) => InlineErrorKind::Times(count),
        };
        reader.errors.push(InlineError { range, kind });
    }
    let mut errors = reader.errors;
    if errors.is_empty() {
        return Ok(reader.out);
    }
    errors.sort_by_key(|error| error.range.start);
    Err(errors)
}

/// The labels a statement starts with.
fn labels_of<'t, 'a>(
    statement: &'t [Spanned<'a>],
) -> impl Iterator<Item = (&'a str, &'t Range<usize>)> {
    statement.chunks_exact(2).map_while(|pair| match pair {
        [(Token::Word(name), range), (Token::Sign(':'), _)] => Some((*name, range)),
        _ => None,
    })
}

/// `Err` once the error has been noted, which ends the statement.
type Read<T> = Result<T, Noted>;

struct Noted;

/// What a name that is no register stands for.
#[derive(Copy, Clone)]
enum Target {
    Label(Label),
    Symbol(SymbolRef),
}

struct Reader<'o, 'a> {
    src: &'a str,
    options: &'o InlineOptions<'o>,
    /// Each label, and where it is bound.
    labels: BTreeMap<&'a str, (Label, usize)>,
    out: Inline,
    /// The code as it will be, to find out whether it can be.
    code: Assembler,
    placed: Labels,
    /// The statement each piece of unsettled size comes from, and its mnemonic.
    pieces: Vec<(Range<usize>, String)>,
    errors: Vec<InlineError>,
}

/// The tokens of one statement still to be read.
struct Cursor<'t, 'a> {
    tokens: &'t [Spanned<'a>],
    /// Where the statement ends.
    end: usize,
}

impl<'t, 'a> Cursor<'t, 'a> {
    fn peek(&self) -> Option<Token<'a>> {
        self.tokens.first().map(|&(token, _)| token)
    }

    /// The range of the next token, or the end of the statement.
    fn range(&self) -> Range<usize> {
        (self.tokens.first()).map_or(self.end..self.end, |(_, range)| range.clone())
    }

    fn next(&mut self) -> Option<Token<'a>> {
        let token = self.peek()?;
        self.tokens = &self.tokens[1..];
        Some(token)
    }

    fn eat(&mut self, sign: char) -> bool {
        let there = self.peek() == Some(Token::Sign(sign));
        if there {
            self.next();
        }
        there
    }

    /// The word at the front, in lower case.
    fn word(&self) -> Option<String> {
        match self.peek()? {
            Token::Word(word) => Some(word.to_ascii_lowercase()),
            _ => None,
        }
    }

    fn sign_after_next(&self) -> Option<char> {
        match self.tokens.get(1)? {
            (Token::Sign(sign), _) => Some(*sign),
            _ => None,
        }
    }
}

/// The sum of an address or a constant expression.
#[derive(Default)]
struct Sum<'a> {
    constant: i128,
    /// How many times `$` and `$$` are in it.
    here: i64,
    start: i64,
    registers: Vec<(Named, Option<u8>)>,
    name: Option<(&'a str, Range<usize>)>,
    rip: bool,
}

const TOO_DEEP: u32 = 32;

impl<'a> Reader<'_, 'a> {
    fn error<T>(&mut self, range: Range<usize>, kind: InlineErrorKind) -> Read<T> {
        self.errors.push(InlineError { range, kind });
        Err(Noted)
    }

    fn syntax<T>(&mut self, range: Range<usize>, why: &'static str) -> Read<T> {
        self.error(range, InlineErrorKind::Syntax(why))
    }

    /// Adds an item, or notes why it cannot be.
    fn add(&mut self, item: Item, range: &Range<usize>, name: &str) -> Read<()> {
        let done = self.code.item(&item, &self.placed);
        (self.pieces).resize(self.code.pieces(), (range.clone(), name.to_owned()));
        let form = |name: &str| match &item {
            Item::Instruction { ops, .. } => {
                let kinds: Vec<String> = ops.iter().map(Operand::kind).collect();
                let form = format!("{} {}", name.to_ascii_lowercase(), kinds.join(", "));
                form.trim_end().to_owned()
            }
            _ => name.to_owned(),
        };
        let Err(refusal) = done else {
            self.out.items.push(item);
            return Ok(());
        };
        let name = name.to_owned();
        let kind = match refusal {
            Refusal::Mode => InlineErrorKind::InstructionMode { name },
            Refusal::Operands => InlineErrorKind::Operands { name },
            Refusal::MemorySize => InlineErrorKind::MemorySize { name },
            Refusal::Prefix => InlineErrorKind::Prefix { name },
            Refusal::Level(missing) => InlineErrorKind::Level {
                form: form(&name),
                name,
                missing,
            },
        };
        self.out.items.push(item);
        self.error(range.clone(), kind)
    }

    fn statement(&mut self, tokens: &[Spanned<'a>]) {
        let mut rest = tokens;
        for (name, range) in labels_of(tokens) {
            rest = &rest[2..];
            // The second of two labels of one name is an error already.
            match self.labels.get(name) {
                Some(&(label, at)) if at == range.start => {
                    let _ = self.add(Item::Label(label), range, name);
                }
                _ => {}
            }
        }
        let (Some((_, first)), Some((_, last))) = (rest.first(), rest.last()) else {
            return;
        };
        let range = first.start..last.end;
        let mut cursor = Cursor {
            tokens: rest,
            end: last.end,
        };
        let _ = self.after_labels(&mut cursor, range);
    }

    fn after_labels(&mut self, cursor: &mut Cursor<'_, 'a>, range: Range<usize>) -> Read<()> {
        let Some(mut word) = cursor.word() else {
            return self.syntax(cursor.range(), "an instruction starts with its name");
        };
        if let "db" | "dw" | "dd" | "dq" | "align" | "times" = word.as_str() {
            if !self.options.naked {
                let name = self.written(&cursor.range());
                return self.error(range, InlineErrorKind::Data { name });
            }
            return self.directive(cursor, &word, range);
        }
        let prefix = match word.as_str() {
            "lock" => Some(Prefix::Lock),
            "rep" | "repe" | "repz" => Some(Prefix::Rep),
            "repne" | "repnz" => Some(Prefix::Repne),
            _ => None,
        };
        if prefix.is_some() {
            cursor.next();
            word = match cursor.word() {
                Some(word) => word,
                None => {
                    return self.syntax(
                        cursor.range(),
                        "a prefix goes before an instruction on its line",
                    );
                }
            };
        }
        let name_range = cursor.range();
        let name = self.written(&name_range);
        cursor.next();
        let operands = usize::from(cursor.peek().is_some());
        let Some(m) = Mnemonic::from_name(&word, operands) else {
            let kind = if names::is_vector(&word) {
                InlineErrorKind::Vector { name }
            } else {
                let mut candidates: Vec<&'static str> = Mnemonic::names().collect();
                if self.options.naked {
                    candidates.extend(["db", "dw", "dd", "dq", "align", "times"]);
                }
                InlineErrorKind::UnknownMnemonic { name, candidates }
            };
            return self.error(name_range, kind);
        };
        if forms_of(m).iter().all(Form::compiler_only) {
            return self.error(name_range, InlineErrorKind::X87 { name });
        }

        let branches = (forms_of(m).iter()).any(|f| matches!(f.kinds(), [Kind::Rel8 | Kind::Rel]));
        if branches && cursor.word().as_deref() == Some("short") {
            cursor.next();
            let Some(Token::Word(target)) = cursor.peek() else {
                return self.syntax(cursor.range(), "`short` goes before a label");
            };
            let Target::Label(target) = self.target(target, cursor.range())? else {
                return self.syntax(
                    cursor.range(),
                    "only a label of this `asm` is known to be near",
                );
            };
            cursor.next();
            self.end(cursor)?;
            return self.add(Item::ShortBranch { m, target }, &range, &name);
        }

        let mut ops = Vec::new();
        let mut label = None;
        // Every operand gets its say, but an error in one ends the statement.
        let mut failed = false;
        while cursor.peek().is_some() {
            match self.operand(cursor, branches, &mut label) {
                Ok(op) => ops.push(op),
                Err(Noted) => {
                    failed = true;
                    while !matches!(cursor.peek(), None | Some(Token::Sign(','))) {
                        cursor.next();
                    }
                }
            }
            if cursor.peek().is_none() {
                break;
            }
            if !cursor.eat(',') {
                return self.syntax(cursor.range(), "a comma goes between operands");
            }
            if cursor.peek().is_none() {
                return self.syntax(cursor.range(), "an operand is missing after the comma");
            }
        }
        if failed {
            return Err(Noted);
        }
        if m == Mnemonic::Cmpxchg8b && matches!(ops[..], [Operand::Reg(..)]) {
            return self.error(range, InlineErrorKind::Cmpxchg8bRegister);
        }
        let symbols = ops.iter().filter(|op| match op {
            Operand::Mem(mem) => mem.sym.is_some(),
            op => matches!(op, Operand::SymImm(..) | Operand::FarSym(..)),
        });
        if label.is_some() && symbols.count() > 1 {
            return self.syntax(
                range,
                "an instruction with the address of a label has no other symbol",
            );
        }
        let item = Item::Instruction {
            prefix,
            m,
            ops,
            label,
        };
        self.add(item, &range, &name)?;
        if matches!(m, Mnemonic::Popa | Mnemonic::Popad) {
            self.out.popa.push(range.clone());
            if self.options.nop_after_popa {
                let nop = Item::Instruction {
                    prefix: None,
                    m: Mnemonic::Nop,
                    ops: Vec::new(),
                    label: None,
                };
                self.add(nop, &range, &name)?;
            }
        }
        Ok(())
    }

    fn written(&self, range: &Range<usize>) -> String {
        self.src[range.clone()].to_owned()
    }

    fn end(&mut self, cursor: &Cursor<'_, 'a>) -> Read<()> {
        match cursor.peek() {
            None => Ok(()),
            Some(_) => self.syntax(cursor.range(), "the statement should end here"),
        }
    }

    fn operand(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        branches: bool,
        label: &mut Option<Label>,
    ) -> Read<Operand> {
        let start = cursor.range();
        if let Some(Token::Text(text)) = cursor.peek() {
            let &[byte] = text.as_bytes() else {
                return self.syntax(
                    start,
                    "a text is an operand only if it is one ASCII character",
                );
            };
            cursor.next();
            return Ok(Operand::Imm(byte.into()));
        }
        if cursor.peek() == Some(Token::Sign('[')) {
            return self.memory(cursor, None, None, label);
        }
        if let Some(word) = cursor.word() {
            if let Some(size) = names::memory_size(&word) {
                cursor.next();
                if cursor.word().as_deref() != Some("ptr") {
                    return self.syntax(
                        cursor.range(),
                        "`ptr` goes after the size of a memory operand",
                    );
                }
                cursor.next();
                let seg = self.segment(cursor)?;
                return self.memory(cursor, Some(size), seg, label);
            }
            if word == "offset" {
                cursor.next();
                let sum = self.sum(cursor)?;
                let Some((name, range)) = sum.name.clone() else {
                    return self.syntax(cursor.range(), "`offset` goes before a symbol");
                };
                let addend = self.constant(&sum, start)?;
                let sym = self.address_of(name, range, label)?;
                return Ok(Operand::SymImm(sym, addend));
            }
            if let Some(seg) = self.segment(cursor)? {
                return self.memory(cursor, None, Some(seg), label);
            }
            if let Some(named) = names::register(&word) {
                cursor.next();
                return self.register(cursor, named, start);
            }
            if let (true, Some(Token::Word(name))) = (branches, cursor.peek()) {
                let target = self.target(name, start)?;
                cursor.next();
                return Ok(match target {
                    Target::Label(label) => Operand::Label(label),
                    Target::Symbol(sym) => Operand::Sym(sym),
                });
            }
        }

        let sum = self.sum(cursor)?;
        if let Some((name, range)) = sum.name.clone() {
            self.target(name, range.clone())?;
            return self.syntax(
                range,
                "write `[name]` for the memory at a symbol, and `offset name` for its address",
            );
        }
        let value = self.constant(&sum, start.clone())?;
        if !cursor.eat(':') {
            return Ok(Operand::Imm(value));
        }
        let Ok(selector) = u16::try_from(value) else {
            return self.syntax(start, "a selector has 16 bits");
        };
        let start = cursor.range();
        let sum = self.sum(cursor)?;
        let offset = self.constant(&sum, start.clone())?;
        if let Some((name, range)) = sum.name.clone() {
            let sym = self.address_of(name, range, label)?;
            return Ok(Operand::FarSym(selector, sym, offset));
        }
        match u32::try_from(offset) {
            Ok(offset) => Ok(Operand::Far(selector, offset)),
            Err(_) => self.syntax(start, "an offset has at most 32 bits"),
        }
    }

    /// `es:` and the like, if that is what comes next.
    fn segment(&mut self, cursor: &mut Cursor<'_, 'a>) -> Read<Option<SegReg>> {
        let named = cursor.word().and_then(|word| names::register(&word));
        let (Some(Named::Seg(seg)), Some(':')) = (named, cursor.sign_after_next()) else {
            return Ok(None);
        };
        cursor.next();
        cursor.next();
        Ok(Some(seg))
    }

    fn register(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        named: Named,
        range: Range<usize>,
    ) -> Read<Operand> {
        self.available(named, range.clone())?;
        Ok(match named {
            Named::General(reg, width) => Operand::Reg(reg, width),
            Named::High(reg) => Operand::High(reg),
            Named::Seg(seg) => Operand::Seg(seg),
            Named::Cr(n) => Operand::Cr(n),
            Named::Dr(n) => Operand::Dr(n),
            Named::Xmm(x) => Operand::Xmm(x),
            Named::St => {
                if !cursor.eat('(') {
                    return Ok(Operand::St(0));
                }
                match (cursor.next(), cursor.eat(')')) {
                    (Some(Token::Number(n @ 0..8)), true) => Operand::St(n as u8),
                    _ => {
                        return self
                            .syntax(range, "the registers of the x87 are `st(0)` to `st(7)`");
                    }
                }
            }
            Named::Ip | Named::Mmx => {
                return self.syntax(range, "`rip` is only part of an address");
            }
        })
    }

    /// Notes an error if this mode does not have the register.
    fn available(&mut self, named: Named, range: Range<usize>) -> Read<()> {
        let name = self.written(&range);
        if named == Named::Mmx {
            self.error(range, InlineErrorKind::Vector { name })
        } else if named.exists_in(self.options.mode) {
            Ok(())
        } else {
            self.error(range, InlineErrorKind::RegisterMode { name })
        }
    }

    /// `[sum]`, or a sum alone after a segment.
    fn memory(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        size: Option<MemSize>,
        seg: Option<SegReg>,
        label: &mut Option<Label>,
    ) -> Read<Operand> {
        let start = cursor.range();
        let brackets = cursor.eat('[');
        if !brackets && seg.is_none() {
            return self.syntax(start, "a memory operand is in brackets");
        }
        let sum = self.sum(cursor)?;
        if brackets && !cursor.eat(']') {
            return self.syntax(cursor.range(), "the address should end here, with `]`");
        }
        let mode = self.options.mode;
        let mut mem = Mem {
            size,
            seg,
            ..Mem::absolute(mode)
        };
        let mut unscaled = Vec::new();
        let mut width = None;
        for &(named, scale) in &sum.registers {
            let Named::General(reg, w @ (Width::W | Width::D | Width::Q)) = named else {
                return self.syntax(start, "an address is made of 16-, 32- or 64-bit registers");
            };
            if width.is_some_and(|other| other != w) {
                return self.syntax(start, "the registers of an address have one size");
            }
            width = Some(w);
            match scale {
                None => unscaled.push(reg),
                Some(_) if mem.index.is_some() => {
                    return self.syntax(start, "an address has one scaled register");
                }
                Some(scale) => mem.index = Some((reg, scale)),
            }
        }
        mem.addr = width.unwrap_or(mem.addr);
        match (unscaled[..].as_ref(), mem.index) {
            ([], _) => {}
            ([base], _) => mem.base = Some(*base),
            // `esp` cannot be the index, and at a scale of 1 either will do.
            ([index, base @ Reg::Sp], None) | ([base, index], None) => {
                (mem.base, mem.index) = (Some(*base), Some((*index, 1)));
            }
            _ => return self.syntax(start, "an address has at most a base and an index"),
        }
        if sum.rip && (sum.name.is_none() || !sum.registers.is_empty()) {
            return self.syntax(start, "`rip` goes with a symbol alone");
        }
        let disp = self.value(&sum, start.clone())?;
        let fits = match mem.addr {
            Width::Q => i32::try_from(disp).is_ok(),
            _ => i32::try_from(disp).is_ok() || u32::try_from(disp).is_ok(),
        };
        if !fits {
            return self.syntax(start, "the displacement does not fit the address");
        }
        mem.disp = disp as i32;
        if let Some((name, range)) = sum.name {
            mem.sym = Some(self.address_of(name, range, label)?);
        }
        Ok(Operand::Mem(mem))
    }

    /// What `name` stands for, or an error if it is neither a label nor a symbol.
    fn target(&mut self, name: &str, range: Range<usize>) -> Read<Target> {
        if let Some(&(label, _)) = self.labels.get(name) {
            return Ok(Target::Label(label));
        }
        if let Some(sym) = self.options.symbols.and_then(|symbols| symbols(name)) {
            return Ok(Target::Symbol(sym));
        }
        let kind = if names::looks_like_register(&name.to_ascii_lowercase()) {
            InlineErrorKind::UnknownRegister {
                name: name.to_owned(),
                candidates: names::registers(self.options.mode),
            }
        } else {
            InlineErrorKind::Symbol {
                name: name.to_owned(),
            }
        };
        self.error(range, kind)
    }

    /// The symbol whose address `name` stands for. A label is so far from the symbol at the
    /// start of the code, and `label` is set to it.
    fn address_of(
        &mut self,
        name: &str,
        range: Range<usize>,
        label: &mut Option<Label>,
    ) -> Read<SymbolRef> {
        match (self.target(name, range.clone())?, self.options.origin) {
            (Target::Symbol(sym), _) => Ok(sym),
            (Target::Label(target), Some(origin)) => {
                *label = Some(target);
                Ok(origin)
            }
            (Target::Label(_), None) => {
                let name = name.to_owned();
                self.error(range, InlineErrorKind::LabelAddress { name })
            }
        }
    }

    fn sum(&mut self, cursor: &mut Cursor<'_, 'a>) -> Read<Sum<'a>> {
        let mut sum = Sum::default();
        self.terms(cursor, 1, &mut sum, 0)?;
        Ok(sum)
    }

    /// Terms with `+` and `-` between them, all times `sign`.
    fn terms(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        sign: i64,
        sum: &mut Sum<'a>,
        depth: u32,
    ) -> Read<()> {
        let mut first = true;
        loop {
            let sign = match cursor.peek() {
                Some(Token::Sign('+')) => sign,
                Some(Token::Sign('-')) => -sign,
                _ if first => {
                    self.term(cursor, sign, sum, depth)?;
                    first = false;
                    continue;
                }
                _ => return Ok(()),
            };
            cursor.next();
            self.term(cursor, sign, sum, depth)?;
            first = false;
        }
    }

    fn term(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        sign: i64,
        sum: &mut Sum<'a>,
        depth: u32,
    ) -> Read<()> {
        let range = cursor.range();
        match cursor.next() {
            Some(Token::Number(n)) => {
                if !cursor.eat('*') {
                    sum.constant += i128::from(sign) * i128::from(n);
                    return Ok(());
                }
                let range = cursor.range();
                let named = cursor.word().and_then(|word| names::register(&word));
                let Some(named) = named else {
                    return self.syntax(range, "only a register is multiplied");
                };
                cursor.next();
                self.address_register(named, Some(n), sign, sum, range)
            }
            Some(Token::Here) => {
                sum.here += sign;
                Ok(())
            }
            Some(Token::Start) => {
                sum.start += sign;
                Ok(())
            }
            Some(Token::Sign('(')) if depth < TOO_DEEP => {
                self.terms(cursor, sign, sum, depth + 1)?;
                if !cursor.eat(')') {
                    return self.syntax(cursor.range(), "a `)` is missing");
                }
                Ok(())
            }
            Some(Token::Word(word)) => match names::register(&word.to_ascii_lowercase()) {
                Some(named) => {
                    let mut scale = None;
                    if cursor.eat('*') {
                        let Some(Token::Number(n)) = cursor.next() else {
                            return self.syntax(range, "a register is multiplied by 1, 2, 4 or 8");
                        };
                        scale = Some(n);
                    }
                    self.address_register(named, scale, sign, sum, range)
                }
                None if sign < 0 || sum.name.is_some() => {
                    self.target(word, range.clone())?;
                    self.syntax(range, "one symbol can be added, and none subtracted")
                }
                None => {
                    sum.name = Some((word, range));
                    Ok(())
                }
            },
            _ => self.syntax(range, "a number, a register or a symbol is missing here"),
        }
    }

    fn address_register(
        &mut self,
        named: Named,
        scale: Option<u64>,
        sign: i64,
        sum: &mut Sum<'a>,
        range: Range<usize>,
    ) -> Read<()> {
        self.available(named, range.clone())?;
        let scale = match scale {
            None => None,
            Some(n @ (1 | 2 | 4 | 8)) => Some(n as u8),
            Some(_) => return self.syntax(range, "a register is multiplied by 1, 2, 4 or 8"),
        };
        if sign < 0 {
            return self.syntax(range, "a register cannot be subtracted");
        }
        if named == Named::Ip && scale.is_none() {
            sum.rip = true;
        } else {
            sum.registers.push((named, scale));
        }
        Ok(())
    }

    /// The constant part of a sum with no register in it.
    fn constant(&mut self, sum: &Sum<'a>, range: Range<usize>) -> Read<i64> {
        if !sum.registers.is_empty() || sum.rip {
            return self.syntax(range, "a register can only be added to inside `[` and `]`");
        }
        self.value(sum, range)
    }

    /// The constant part of a sum.
    fn value(&mut self, sum: &Sum<'a>, range: Range<usize>) -> Read<i64> {
        if sum.here != 0 || sum.start != 0 {
            return self.syntax(range, "`$` and `$$` are for the count of `times`");
        }
        // Up to 64 bits, signed or not.
        match (i64::try_from(sum.constant), u64::try_from(sum.constant)) {
            (Ok(n), _) => Ok(n),
            (_, Ok(n)) => Ok(n as i64),
            _ => self.syntax(range, "the number has more than 64 bits"),
        }
    }

    fn directive(
        &mut self,
        cursor: &mut Cursor<'_, 'a>,
        word: &str,
        range: Range<usize>,
    ) -> Read<()> {
        cursor.next();
        let start = cursor.range();
        match word {
            "align" => {
                let sum = self.sum(cursor)?;
                let to = self.constant(&sum, start.clone())?;
                self.end(cursor)?;
                match u32::try_from(to) {
                    Ok(to) if to.is_power_of_two() && to <= 4096 && sum.name.is_none() => {
                        self.out.align = self.out.align.max(to);
                        self.add(Item::Align(to), &range, word)
                    }
                    _ => self.syntax(start, "`align` takes a power of two up to 4096"),
                }
            }
            "times" => {
                let mut sum = self.sum(cursor)?;
                if sum.here + sum.start != 0 || sum.name.is_some() {
                    return self.syntax(
                        start,
                        "the count of `times` is a number, or has `$ - $$` in it",
                    );
                }
                let per_byte = std::mem::take(&mut sum.here);
                sum.start = 0;
                let constant = self.constant(&sum, start)?;
                let width = cursor.word().and_then(|word| data_width(&word));
                let Some(width) = width else {
                    return self.syntax(cursor.range(), "`times` repeats `db`, `dw`, `dd` or `dq`");
                };
                cursor.next();
                let data = cursor.range();
                let unit = match &self.data(cursor, width)?[..] {
                    [Item::Bytes(unit)] => unit.clone(),
                    _ => return self.syntax(data, "`times` repeats numbers"),
                };
                let count = Count { constant, per_byte };
                self.add(Item::Times { unit, count }, &range, word)
            }
            _ => {
                let width = data_width(word).expect("the other directives are data");
                for item in self.data(cursor, width)? {
                    self.add(item, &range, word)?;
                }
                Ok(())
            }
        }
    }

    /// The values after `db` and the others, as items: numbers and texts next to one another
    /// make one.
    fn data(&mut self, cursor: &mut Cursor<'_, 'a>, width: Width) -> Read<Vec<Item>> {
        let mut items = Vec::new();
        let mut bytes = Vec::new();
        loop {
            let start = cursor.range();
            if let (Some(Token::Text(text)), Width::B) = (cursor.peek(), width) {
                cursor.next();
                bytes.extend_from_slice(text.as_bytes());
            } else {
                let sum = self.sum(cursor)?;
                let value = self.constant(&sum, start.clone())?;
                if let Some((name, range)) = sum.name {
                    let kind = match width {
                        Width::B => return self.syntax(range, "an address does not fit a byte"),
                        Width::W => FixupKind::Abs16,
                        Width::D => FixupKind::Abs32,
                        Width::Q => FixupKind::Abs64,
                    };
                    let mut label = None;
                    let sym = self.address_of(name, range, &mut label)?;
                    if !bytes.is_empty() {
                        items.push(Item::Bytes(std::mem::take(&mut bytes)));
                    }
                    items.push(Item::Address {
                        kind,
                        sym,
                        addend: value,
                        label,
                    });
                } else {
                    let bits = width.bits();
                    if bits < 64 && !(-(1 << (bits - 1))..1 << bits).contains(&value) {
                        return self.syntax(start, "the value does not fit");
                    }
                    bytes.extend_from_slice(&value.to_le_bytes()[..width.bytes() as usize]);
                }
            }
            if !cursor.eat(',') {
                break;
            }
        }
        self.end(cursor)?;
        if !bytes.is_empty() {
            items.push(Item::Bytes(bytes));
        }
        Ok(items)
    }
}

fn data_width(directive: &str) -> Option<Width> {
    Some(match directive {
        "db" => Width::B,
        "dw" => Width::W,
        "dd" => Width::D,
        "dq" => Width::Q,
        _ => return None,
    })
}
