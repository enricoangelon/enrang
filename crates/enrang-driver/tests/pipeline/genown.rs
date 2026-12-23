//! TESTING 14's `GenOwn` (M4 plan g.3): random programs of moves, borrows, reborrows,
//! writable results, borrowing classes and tuples, and loops that change their source.
//! What `check` accepts must run on the VM, the borrow oracle on, with no fault and no
//! leak, and print the same on both layouts.
//!
//! Most random programs break a rule. So the statements a refused one is refused for are
//! taken out, now where the error points and now where a value is used again, until it
//! passes: what is left is as close to the rules' edge as a program can be. A failure
//! prints its program, shrunk.

use std::path::Path;
use std::sync::Arc;

use enrang_base::Span;
use enrang_driver::vm::{Io, Limits, RunUntil, Vm, VmConfig, VmEvent, prepare};
use enrang_driver::{CheckError, CheckOptions, Root, Session, build, check_with};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, Rng, Shrink, TempDir, Xoshiro256, rng_for, scaled, shrink_within};

/// Programs a case makes.
const BATCH: usize = 10;
/// Times a refused program is cut before it is given up.
const ROUNDS: usize = 16;
const SHRINK_LIMIT: usize = 400;

/// What every program may use, after its own statements.
const PRELUDE: &str = r#"
private function same(xs: &i64[]): &i64[] { return xs; }
private function either(a: &i64[], b: &i64[]): &i64[] {
  if (a.length() > b.length()) { return a; }
  return b;
}
private function first(xs: &i64[]): &i64 { return &xs[0]; }
private function least(a: &i64, b: &i64): &i64 {
  if (*a < *b) { return a; }
  return b;
}
private function grow(let xs: &i64[]): &i64 {
  xs.push(7);
  return &xs[0];
}
private function longer(a: &string, b: &string): &string {
  if (a.length() > b.length()) { return a; }
  return b;
}
private function child(it: &Item): &Item {
  if (it.next.length() > 0) { return &it.next[0]; }
  return it;
}
private function aim(let t: &[&i64[], &i64], xs: &i64[]): void { t[0] = xs; }
private function exchange(let a: &i64[], let b: &i64[]): void {
  const old = a.clone();
  *a = b.clone();
  *b = old;
}
private function eat(xs: i64[]): i64 { return xs.length() as i64; }

private function pick<T>(a: &T, b: &T): &T { return b; }
private function name(let t: &[&string, i64], s: &string): void { t[0] = s; }

private class Item {
  public xs: i64[];
  public name: string = "item";
  public next: Item[] = [];
  public constructor(xs: i64[]) { this.xs = xs; }
  public destructor() { console.log("-", this.xs.length()); }
}

private class Pen {
  private to: &i64[];
  public constructor(to: &i64[]) { this.to = to; }
  public let set(to: &i64[]): void { this.to = to; }
  public let add(n: i64): void { this.to.push(n); }
  public list(): &i64[] { return this.to; }
  public at(): &i64 { return &this.to[0]; }
  public sum(): i64 {
    let sum: i64 = 0;
    for (const x of this.to) { sum = sum.wrappingAdd(*x); }
    return sum;
  }
  public static put(let pen: &Pen, to: &i64[]): void { pen.to = to; }
}

private class Tag {
  private text: &string;
  public constructor(text: &string) { this.text = text; }
  public let set(text: &string): void { this.text = text; }
  public let add(): void { *this.text += "+"; }
  public get(): &string { return this.text; }
}

private class Label {
  private text: &string;
  public constructor(text: &string) { this.text = text; }
  public let set(text: &string): void { this.text = text; }
  public get(): &string { return this.text; }
}
"#;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Kind {
    Num,
    List,
    Text,
    Item,
    Hold,
    RNum,
    RList,
    RText,
    RItem,
    View,
    MaybeNum,
    Pair,
    RPair,
    Pen,
    RPen,
    Named,
    RNamed,
    MaybeText,
    Tag,
    Label,
    Act,
}

const KINDS: [Kind; 27] = [
    Kind::Num,
    Kind::List,
    Kind::List,
    Kind::Text,
    Kind::Item,
    Kind::Hold,
    Kind::RNum,
    Kind::RNum,
    Kind::RList,
    Kind::RList,
    Kind::RList,
    Kind::RText,
    Kind::RItem,
    Kind::RItem,
    Kind::View,
    Kind::MaybeNum,
    Kind::Pair,
    Kind::RPair,
    Kind::Pen,
    Kind::RPen,
    Kind::RText,
    Kind::RText,
    Kind::Named,
    Kind::RNamed,
    Kind::MaybeText,
    Kind::Tag,
    Kind::Label,
];

impl Kind {
    fn text(self) -> &'static str {
        match self {
            Kind::Num => "i64",
            Kind::List => "i64[]",
            Kind::Text => "string",
            Kind::Item => "Item",
            Kind::Hold => "Box<i64[]>",
            Kind::RNum => "&i64",
            Kind::RList => "&i64[]",
            Kind::RText => "&string",
            Kind::RItem => "&Item",
            Kind::View => "&Slice<i64>",
            Kind::MaybeNum => "&i64 | null",
            Kind::Pair => "[&i64[], &i64]",
            Kind::RPair => "&[&i64[], &i64]",
            Kind::Pen => "Pen",
            Kind::RPen => "&Pen",
            Kind::Named => "[&string, i64]",
            Kind::RNamed => "&[&string, i64]",
            Kind::MaybeText => "&string | null",
            Kind::Tag => "Tag",
            Kind::Label => "Label",
            Kind::Act => "() => void",
        }
    }

    /// What a function may give back.
    fn borrowed(self) -> bool {
        use Kind::*;
        !matches!(self, Num | List | Text | Item | Hold | Act)
    }
}

/// A line, with what it holds when it opens a block, and what its `else` does.
#[derive(Clone, Debug)]
struct Line {
    text: String,
    inner: Option<Vec<Line>>,
    other: Option<Vec<Line>>,
}

impl Line {
    fn plain(text: String) -> Line {
        Line {
            text,
            inner: None,
            other: None,
        }
    }

    fn block(text: String, inner: Vec<Line>) -> Line {
        Line {
            text,
            inner: Some(inner),
            other: None,
        }
    }
}

#[derive(Clone, Debug)]
struct Program(Vec<Line>);

fn write(lines: &[Line], depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    for line in lines {
        out.push_str(&format!("{pad}{}\n", line.text));
        for (inner, end) in [(&line.inner, &line.other), (&line.other, &None)] {
            if let Some(inner) = inner {
                write(inner, depth + 1, out);
                let end = if end.is_some() { "} else {" } else { "}" };
                out.push_str(&format!("{pad}{end}\n"));
            }
        }
    }
}

/// `lines` without the ones whose numbers `cut` has, counting from `at`: the line that
/// ends a block stands for all of it.
fn without(lines: &[Line], cut: &[usize], at: &mut usize) -> Vec<Line> {
    let mut kept = Vec::new();
    for line in lines {
        let mut gone = cut.contains(at);
        *at += 1;
        let mut part = |inner: &Option<Vec<Line>>| {
            let inner = without(inner.as_ref()?, cut, at);
            gone |= cut.contains(at);
            *at += 1;
            Some(inner)
        };
        let (inner, other) = (part(&line.inner), part(&line.other));
        if !gone {
            let text = line.text.clone();
            kept.push(Line { text, inner, other });
        }
    }
    kept
}

impl Program {
    fn own_text(&self) -> String {
        let mut out = String::new();
        write(&self.0, 0, &mut out);
        out
    }

    fn text(&self) -> String {
        self.own_text() + PRELUDE
    }

    fn len(&self) -> usize {
        self.own_text().lines().count()
    }

    fn cut(&self, lines: &[usize]) -> Program {
        Program(without(&self.0, lines, &mut 0))
    }
}

impl Shrink for Program {
    fn candidates(&self) -> Box<dyn Iterator<Item = Self> + '_> {
        let n = self.len();
        let halves = (1..4).flat_map(move |k| {
            let size = n >> k;
            (0..n / size.max(1)).map(move |i| (i * size..(i + 1) * size).collect::<Vec<_>>())
        });
        let all = halves.chain((0..n).rev().map(|i| vec![i]));
        Box::new(all.map(|cut| self.cut(&cut)).filter(move |p| p.len() < n))
    }
}

struct Var {
    name: String,
    kind: Kind,
    /// Whether it can hold another value.
    rebinds: bool,
}

struct Fun {
    name: String,
    params: Vec<Kind>,
    result: Option<Kind>,
}

struct Gen<'r> {
    rng: &'r mut Xoshiro256,
    /// The kinds this program is about, few enough for its values to meet.
    kinds: Vec<Kind>,
    vars: Vec<Var>,
    funs: Vec<Fun>,
    names: usize,
    loops: usize,
}

impl Gen<'_> {
    fn one(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn kind(&mut self) -> Kind {
        let i = self.one(self.kinds.len());
        self.kinds[i]
    }

    fn name(&mut self, prefix: char) -> String {
        self.names += 1;
        format!("{prefix}{}", self.names)
    }

    /// A variable of `kind`, more often a late one.
    fn var(&mut self, kind: Kind) -> Option<String> {
        self.var_that(kind, false)
    }

    fn var_that(&mut self, kind: Kind, rebinds: bool) -> Option<String> {
        let of: Vec<usize> = (0..self.vars.len())
            .filter(|&i| self.vars[i].kind == kind && (self.vars[i].rebinds || !rebinds))
            .collect();
        if of.is_empty() {
            return None;
        }
        let i = self.one(of.len()).max(self.one(of.len()));
        Some(self.vars[of[i]].name.clone())
    }

    /// The first of some random choices that has what it needs.
    fn pick(
        &mut self,
        n: usize,
        mut choice: impl FnMut(&mut Self, usize) -> Option<String>,
    ) -> Option<String> {
        (0..12).find_map(|_| {
            let i = self.one(n);
            choice(self, i)
        })
    }

    /// A call of one of the program's own functions that gives `kind`.
    fn call(&mut self, kind: Option<Kind>, depth: usize) -> Option<String> {
        let of: Vec<usize> = (0..self.funs.len())
            .filter(|&i| kind.is_none() || self.funs[i].result == kind)
            .collect();
        if of.is_empty() || depth == 0 {
            return None;
        }
        let f = of[self.one(of.len())];
        let params = self.funs[f].params.clone();
        let args: Option<Vec<String>> = params.iter().map(|k| self.expr(*k, depth - 1)).collect();
        Some(format!("{}({})", self.funs[f].name, args?.join(", ")))
    }

    /// A list, an item, a pair, a pen or a text, to call a method of or go into.
    fn list(&mut self, d: usize) -> Option<String> {
        self.pick(7, |g, i| match i {
            0 | 1 => g.var(Kind::List),
            2 | 3 => g.var(Kind::RList),
            4 => Some(format!("{}.xs", g.item(d)?)),
            5 => Some(format!("{}[0]", g.pair()?)),
            _ if d > 0 => match g.one(3) {
                0 => Some(format!("{}.list()", g.pen()?)),
                1 => Some(format!("same({})", g.expr(Kind::RList, d - 1)?)),
                _ => g.var(Kind::Hold),
            },
            _ => None,
        })
    }

    fn item(&mut self, d: usize) -> Option<String> {
        self.pick(4, |g, i| match i {
            0 => g.var(Kind::Item),
            1 => g.var(Kind::RItem),
            2 if d > 0 && g.one(3) == 0 => Some(format!("{}.next[0]", g.item(d - 1)?)),
            _ if d > 0 => Some(format!("child({})", g.expr(Kind::RItem, d - 1)?)),
            _ => None,
        })
    }

    fn pair(&mut self) -> Option<String> {
        let kind = [Kind::Pair, Kind::RPair][self.one(2)];
        self.var(kind)
    }

    fn pen(&mut self) -> Option<String> {
        let kind = [Kind::Pen, Kind::RPen][self.one(2)];
        self.var(kind)
    }

    fn named(&mut self) -> Option<String> {
        let kind = [Kind::Named, Kind::RNamed][self.one(2)];
        self.var(kind)
    }

    fn label(&mut self) -> Option<String> {
        let kind = [Kind::Tag, Kind::Label][self.one(2)];
        self.var(kind)
    }

    /// A whole string to write into.
    fn text(&mut self) -> Option<String> {
        self.pick(5, |g, i| match i {
            0 => g.var(Kind::Text),
            1 => Some(format!("{}.name", g.item(1)?)),
            2 => Some(format!("*{}", g.var(Kind::RText)?)),
            3 => Some(format!("*{}[0]", g.named()?)),
            _ => Some(format!("*{}.get()", g.var(Kind::Tag)?)),
        })
    }

    fn word(&mut self, d: usize) -> Option<String> {
        self.pick(5, |g, i| match i {
            0 => g.var(Kind::Text),
            1 => g.var(Kind::RText),
            2 => Some(format!("{}[0]", g.named()?)),
            3 => Some(format!("{}.get()", g.label()?)),
            _ => Some(format!("{}.name", g.item(d)?)),
        })
    }

    fn expr(&mut self, kind: Kind, d: usize) -> Option<String> {
        if self.one(3) == 0
            && let Some(v) = self.var(kind)
        {
            return Some(v);
        }
        if self.one(3) == 0
            && let Some(call) = self.call(Some(kind), d)
        {
            return Some(call);
        }
        let e = d.saturating_sub(1);
        self.pick(6, |g, i| {
            Some(match (kind, i) {
                (_, 0) => return g.var(kind),
                (Kind::Num, 1) => format!("*{}", g.var(Kind::RNum)?),
                (Kind::Num, 2) => format!("{}[0]", g.list(e)?),
                (Kind::Num, 3) => format!("({}.length() as i64)", g.list(e)?),
                (Kind::Num, _) => (g.one(9) + 1).to_string(),
                (Kind::List, 1) => format!("{}.clone()", g.list(e)?),
                (Kind::List, _) => "[1, 2, 3]".to_owned(),
                (Kind::Text, 1) => format!("`${{{}}}!`", g.word(e)?),
                (Kind::Text, _) => "\"some text\".toUpperCase()".to_owned(),
                (Kind::Item, _) => format!("new Item({})", g.expr(Kind::List, e)?),
                (Kind::Hold, _) => format!("new Box({})", g.expr(Kind::List, e)?),
                (Kind::RNum, 1 | 2) => format!("&{}[0]", g.list(e)?),
                (Kind::RNum, 3) => format!("&{}", g.var(Kind::Num)?),
                (Kind::RNum, 4) if d > 0 => match g.one(4) {
                    0 => format!("first({})", g.expr(Kind::RList, e)?),
                    1 => format!("grow({})", g.expr(Kind::RList, e)?),
                    2 => format!("{}.at()", g.pen()?),
                    _ => format!("least({}, {})", g.expr(kind, e)?, g.expr(kind, e)?),
                },
                (Kind::RNum, 5) => format!("{}[1]", g.pair()?),
                (Kind::RList, 1 | 2) => format!("&{}", g.var(Kind::List)?),
                (Kind::RList, 3) => format!("&{}.xs", g.item(e)?),
                (Kind::RList, 4) if d > 0 => match g.one(3) {
                    0 => format!("same({})", g.expr(kind, e)?),
                    1 => format!("either({}, {})", g.expr(kind, e)?, g.expr(kind, e)?),
                    _ => format!("{}.list()", g.pen()?),
                },
                (Kind::RList, 5) => match g.one(2) {
                    0 => format!("{}[0]", g.pair()?),
                    _ => format!("&*{}", g.var(Kind::Hold)?),
                },
                (Kind::RText, 1 | 2) => format!("&{}", g.word(e)?),
                (Kind::RText, 3) => format!("{}.slice(0, 1)", g.word(e)?),
                (Kind::RText, 4) if d > 0 => {
                    let f = ["longer", "pick"][g.one(2)];
                    format!("{f}({}, {})", g.expr(kind, e)?, g.expr(kind, e)?)
                }
                (Kind::RText, 5) => match g.one(2) {
                    0 => "\"lit\"".to_owned(),
                    _ => format!("{}[0]", g.named()?),
                },
                (Kind::Named, 1..=4) => {
                    format!("[{}, {}]", g.expr(Kind::RText, e)?, g.expr(Kind::Num, e)?)
                }
                (Kind::RNamed, 1..=3) => format!("&{}", g.var(Kind::Named)?),
                (Kind::MaybeText, 1..=3) => g.expr(Kind::RText, e)?,
                (Kind::MaybeText, 4) => "null".to_owned(),
                (Kind::Tag, 1..=4) => match g.one(3) {
                    0 => format!("new Tag({})", g.expr(Kind::RText, e)?),
                    _ => format!("new Tag(&{})", g.text()?),
                },
                (Kind::Label, 1..=4) => format!("new Label({})", g.expr(Kind::RText, e)?),
                (Kind::RItem, 1) => format!("&{}", g.var(Kind::Item)?),
                (Kind::RItem, 2) if g.one(3) == 0 => format!("&{}.next[0]", g.item(e)?),
                (Kind::RItem, 3) if d > 0 => format!("child({})", g.expr(kind, e)?),
                (Kind::View, 1 | 2) => format!("{}.slice(0, 1)", g.list(e)?),
                (Kind::View, 3) => format!("{}.slice(0)", g.var(kind)?),
                (Kind::MaybeNum, 1 | 2) => format!("{}.get(0)", g.list(e)?),
                (Kind::MaybeNum, 3) => format!("{}.last()", g.list(e)?),
                (Kind::MaybeNum, 4) => "null".to_owned(),
                (Kind::Pair, 1..=4) => {
                    format!("[{}, {}]", g.expr(Kind::RList, e)?, g.expr(Kind::RNum, e)?)
                }
                (Kind::RPair, 1..=3) => format!("&{}", g.var(Kind::Pair)?),
                (Kind::Pen, 1..=4) => format!("new Pen({})", g.expr(Kind::RList, e)?),
                (Kind::RPen, 1..=3) => format!("&{}", g.var(Kind::Pen)?),
                (Kind::Act, _) => format!("() => {{ {} }}", g.write()?),
                _ => return None,
            })
        })
    }

    /// A statement that changes something.
    fn write(&mut self) -> Option<String> {
        self.pick(52, |g, i| {
            // A store of a reference where another finds it counts three times.
            Some(
                match if i < 32 {
                    i
                } else {
                    [17, 18, 19, 21, 22, 26, 27, 28, 29, 20][i % 10]
                } {
                    0..=2 => format!("{}.push({});", g.list(2)?, g.expr(Kind::Num, 1)?),
                    3 => format!("{}[0] = {};", g.list(2)?, g.expr(Kind::Num, 1)?),
                    4 => {
                        let xs = g.list(2)?;
                        format!("if ({xs}.length() > 1) {{ {xs}.pop(); }}")
                    }
                    5 => {
                        let xs = g.list(2)?;
                        format!("{xs}.clear(); {xs}.push(5);")
                    }
                    6 => format!("*{} = {};", g.var(Kind::RNum)?, g.expr(Kind::Num, 1)?),
                    7 => format!("*{} += 1;", g.expr(Kind::RNum, 2)?),
                    8 => format!("*{} = {};", g.var(Kind::RList)?, g.expr(Kind::List, 1)?),
                    9 => format!("{}.xs = {};", g.item(1)?, g.expr(Kind::List, 1)?),
                    10 | 11 => format!("{}.next.push({});", g.item(1)?, g.expr(Kind::Item, 1)?),
                    12 => format!("{}.next.pop();", g.item(1)?),
                    13 => format!("{}.next = [];", g.item(1)?),
                    14..=16 => format!("{} += \"x\";", g.text()?),
                    17 => format!("{}[0] = {};", g.pair()?, g.expr(Kind::RList, 2)?),
                    18 => format!("{}[1] = {};", g.pair()?, g.expr(Kind::RNum, 2)?),
                    19 => format!("{}.set({});", g.pen()?, g.expr(Kind::RList, 2)?),
                    20 => format!("{}.add({});", g.pen()?, g.expr(Kind::Num, 1)?),
                    21 => format!(
                        "Pen.put({}, {});",
                        g.expr(Kind::RPen, 1)?,
                        g.expr(Kind::RList, 2)?
                    ),
                    22 => format!(
                        "aim({}, {});",
                        g.expr(Kind::RPair, 1)?,
                        g.expr(Kind::RList, 2)?
                    ),
                    23 => format!(
                        "exchange({}, {});",
                        g.expr(Kind::RList, 1)?,
                        g.expr(Kind::RList, 1)?
                    ),
                    24 => format!("eat({});", g.expr(Kind::List, 1)?),
                    25 => format!("{} = \"new\";", g.text()?),
                    26 | 27 => format!("{}[0] = {};", g.named()?, g.expr(Kind::RText, 2)?),
                    28 => format!(
                        "name({}, {});",
                        g.expr(Kind::RNamed, 1)?,
                        g.expr(Kind::RText, 2)?
                    ),
                    29 => format!("{}.set({});", g.label()?, g.expr(Kind::RText, 2)?),
                    30 => format!("{}.add();", g.var(Kind::Tag)?),
                    _ => format!("*{} = {};", g.var(Kind::RItem)?, g.expr(Kind::Item, 1)?),
                },
            )
        })
    }

    fn body(&mut self, most: usize, depth: usize) -> Vec<Line> {
        let scope = self.vars.len();
        let n = self.one(most) + 1;
        let lines = self.lines(n, depth);
        self.vars.truncate(scope);
        lines
    }

    fn lines(&mut self, n: usize, depth: usize) -> Vec<Line> {
        (0..n).filter_map(|_| self.line(depth)).collect()
    }

    fn declare(&mut self, kind: Kind) -> Option<Line> {
        let value = self.expr(kind, 2)?;
        let name = self.name('v');
        let rebinds = self.one(5) > 0;
        let word = if rebinds { "let" } else { "const" };
        let line = match kind {
            Kind::Act => format!("{word} {name} = {value};"),
            _ => format!("{word} {name}: {} = {value};", kind.text()),
        };
        self.vars.push(Var {
            name,
            kind,
            rebinds: rebinds && kind != Kind::Act,
        });
        Some(Line::plain(line))
    }

    fn line(&mut self, depth: usize) -> Option<Line> {
        let of = if depth == 0 { 13 } else { 19 };
        Some(match self.one(of) {
            0..=3 => {
                let kind = match self.one(20) {
                    0 => Kind::Act,
                    _ => self.kind(),
                };
                self.declare(kind)?
            }
            4 | 5 => {
                let kind = self.kind();
                let name = self.var_that(kind, true)?;
                Line::plain(format!("{name} = {};", self.expr(kind, 2)?))
            }
            6..=8 => Line::plain(self.write()?),
            9..=11 => {
                let shown = [
                    Kind::Num,
                    Kind::RNum,
                    Kind::RList,
                    Kind::RText,
                    Kind::View,
                    Kind::MaybeNum,
                    Kind::Pair,
                    Kind::Named,
                    Kind::MaybeText,
                ];
                let kind = shown[self.one(shown.len())];
                let shown = match self.one(5) {
                    0 => format!("{}.sum()", self.pen()?),
                    1 => self.word(1)?,
                    2 => self.list(1)?,
                    _ => self.var(kind)?,
                };
                Line::plain(format!("console.log({shown});"))
            }
            12 => match self.one(3) {
                0 if self.loops > 0 => Line::plain("break;".to_owned()),
                1 => Line::plain(format!("{}();", self.var(Kind::Act)?)),
                _ => Line::plain(format!("{};", self.call(None, 2)?)),
            },
            13 | 14 => {
                let line = format!("if ({} > 3) {{", self.expr(Kind::Num, 1)?);
                let mut line = Line::block(line, self.body(3, depth - 1));
                if self.one(3) == 0 {
                    line.other = Some(self.body(3, depth - 1));
                }
                line
            }
            15 => {
                let of = [(Kind::MaybeNum, Kind::RNum), (Kind::MaybeText, Kind::RText)];
                let (maybe, kind) = of[self.one(2)];
                let name = self.var(maybe)?;
                let scope = self.vars.len();
                let line = format!("if ({name} != null) {{");
                self.vars.push(Var {
                    name,
                    kind,
                    rebinds: true,
                });
                let inner = self.body(3, depth - 1);
                self.vars.truncate(scope);
                Line::block(line, inner)
            }
            i => {
                let name = self.name('x');
                let (line, kind) = match i {
                    16 => (
                        format!("for (const {name} of {}) {{", self.expr(Kind::RList, 1)?),
                        Kind::RNum,
                    ),
                    17 => (
                        format!("for (const {name} of &{}.next) {{", self.item(1)?),
                        Kind::RItem,
                    ),
                    _ => match self.one(2) {
                        0 => (
                            format!("for (const {name} of {}) {{", self.expr(Kind::List, 1)?),
                            Kind::Num,
                        ),
                        _ => (
                            format!("for (let {name}: i64 = 0; {name} < 3; {name}++) {{"),
                            Kind::Num,
                        ),
                    },
                };
                let scope = self.vars.len();
                self.vars.push(Var {
                    name,
                    kind,
                    rebinds: false,
                });
                self.loops += 1;
                let inner = self.body(4, depth - 1);
                self.loops -= 1;
                self.vars.truncate(scope);
                Line::block(line, inner)
            }
        })
    }

    fn function(&mut self) -> Line {
        let outer = std::mem::take(&mut self.vars);
        let mut params = Vec::new();
        let mut heads = Vec::new();
        for _ in 0..self.one(3) + 1 {
            let kind = self.kind();
            let name = self.name('p');
            let rebinds = self.one(4) > 0;
            let word = if rebinds { "let " } else { "" };
            heads.push(format!("{word}{name}: {}", kind.text()));
            self.vars.push(Var {
                name,
                kind,
                rebinds,
            });
            params.push(kind);
        }
        let mut result = self.kind();
        let n = self.one(5) + 1;
        let mut inner = self.lines(n, 1);
        let value = match result.borrowed() {
            true => self.expr(result, 2),
            false => None,
        };
        let gives = match &value {
            Some(value) => {
                inner.push(Line::plain(format!("return {value};")));
                result.text()
            }
            None => {
                result = Kind::Act;
                "void"
            }
        };
        let name = self.name('f');
        let line = format!("private function {name}({}): {gives} {{", heads.join(", "));
        self.vars = outer;
        self.funs.push(Fun {
            name,
            params,
            result: (result != Kind::Act).then_some(result),
        });
        Line::block(line, inner)
    }

    fn program(&mut self) -> Program {
        let mut functions = Vec::new();
        for _ in 0..self.one(3) {
            functions.push(self.function());
        }
        let mut lines = Vec::new();
        for kind in [Kind::List, Kind::List, Kind::Item, Kind::Num, Kind::Text] {
            let name = self.name('v');
            let value = match kind {
                Kind::List => "[1, 2, 3]",
                Kind::Item => "new Item([4, 5])",
                Kind::Text => "\"some text\"",
                _ => "6",
            };
            lines.push(Line::plain(format!(
                "let {name}: {} = {value};",
                kind.text()
            )));
            self.vars.push(Var {
                name,
                kind,
                rebinds: true,
            });
        }
        let item = &self.vars[2].name;
        lines.push(Line::plain(format!("{item}.next.push(new Item([8]));")));
        for kind in self.kinds.clone() {
            lines.extend(self.declare(kind));
        }
        let n = 8 + self.one(9);
        lines.extend(self.lines(n, 2));
        // Declarations come after the statements.
        lines.extend(functions);
        Program(lines)
    }
}

/// Why a program does not do what it must.
#[derive(Debug, PartialEq, Eq)]
enum Wrong {
    /// `check` refuses it, for each error the lines it names, the first its own.
    Refused(Vec<Vec<usize>>),
    /// The compiler or the run failed: what kind of failure, and its text.
    Failed(String, String),
}

/// Runs `program` on both layouts.
fn run(dir: &TempDir, program: &Program) -> Result<(), Wrong> {
    match (run_on(dir, program, "vm64")?, run_on(dir, program, "vm32")?) {
        (Some(wide), Some(narrow)) if wide != narrow => Err(Wrong::Failed(
            "layout".to_owned(),
            format!("vm64 prints:\n{wide}\nvm32 prints:\n{narrow}\n"),
        )),
        _ => Ok(()),
    }
}

/// What `program` prints, a panic's message last; `None` when it runs out of fuel.
fn run_on(dir: &TempDir, program: &Program, layout: &str) -> Result<Option<String>, Wrong> {
    let failed = |kind: &str, text: String| Wrong::Failed(kind.to_owned(), text);
    dir.write("main.en", &program.text());
    let target = Arc::new(resolve(layout, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let options = CheckOptions::default();
    let checked = check_with(
        &mut session,
        dir.path(),
        Path::new("main.en"),
        target,
        &options,
    );
    let ended = |session: &mut Session, e: CheckError| match e {
        CheckError::Internal(e) => failed("internal", e.0),
        // Known, and named by the soundness sweep's own list.
        CheckError::Later(..) => Wrong::Refused(Vec::new()),
        CheckError::Unreadable { .. } => failed("unreadable", String::new()),
        CheckError::Aborted(_) => {
            let line =
                |span: Span| (!span.is_dummy()).then(|| session.map.loc(span.lo).line as usize - 1);
            let errors: Vec<Vec<usize>> = (session.dcx.take().iter())
                .filter(|d| d.severity.fails())
                .map(|d| {
                    let labels = std::iter::once(&d.primary).chain(&d.secondary);
                    labels.filter_map(|l| line(l.span)).collect()
                })
                .collect();
            Wrong::Refused(errors)
        }
    };
    let checked = checked.map_err(|e| ended(&mut session, e))?;
    let entry = checked.program.entry;
    let made = build(&mut session, &checked, Root::Start(entry));
    let made = made.map_err(|e| ended(&mut session, e))?;
    let config = VmConfig {
        io: Io::Captured { stdin: Vec::new() },
        oracle: true,
        limits: Limits {
            fuel: Some(5_000_000),
            max_memory: 64 << 20,
            ..Limits::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(prepare(&made), config);
    let ended = vm.run(RunUntil::Exit);
    let mut printed = String::from_utf8_lossy(&vm.output().stdout).into_owned();
    match ended {
        VmEvent::Fault(f) => Err(failed(f.fault.kind.name(), f.render(&made.map))),
        VmEvent::Exited(_) if !vm.leaks().is_empty() => {
            Err(failed("leak", format!("{} allocations", vm.leaks().len())))
        }
        // On an index of an empty list: it ends with everything still live.
        VmEvent::Panicked(p) => {
            printed.push_str(&p.message);
            Ok(Some(printed))
        }
        VmEvent::Exited(_) => Ok(Some(printed)),
        VmEvent::OutOfFuel | VmEvent::Paused => Ok(None),
    }
}

/// Cuts `program` until `check` accepts it, and says how it ran.
fn settle(dir: &TempDir, rng: &mut Xoshiro256, program: Program) -> (Program, Result<(), Wrong>) {
    let mut program = program;
    for _ in 0..ROUNDS {
        let ran = run(dir, &program);
        let Err(Wrong::Refused(errors)) = &ran else {
            return (program, ran);
        };
        let text = program.own_text();
        let own: Vec<&str> = text.lines().map(str::trim).collect();
        // A line that declares something others use goes last.
        let used = |l: usize| {
            ["let ", "const ", "private "]
                .iter()
                .any(|w| own[l].starts_with(w))
        };
        let mut cut = Vec::new();
        for lines in errors {
            let mut of: Vec<usize> = lines.iter().copied().filter(|&l| l < own.len()).collect();
            if of.iter().any(|&l| !used(l)) && rng.below(4) > 0 {
                of.retain(|&l| !used(l));
            }
            if !of.is_empty() {
                let other = rng.below(2) as usize * rng.below(of.len() as u64) as usize;
                cut.push(of[other]);
            }
        }
        if cut.is_empty() {
            break;
        }
        program = program.cut(&cut);
    }
    (program, Err(Wrong::Refused(Vec::new())))
}

fn batch(name: &str) {
    let mut rng = rng_for(name);
    let dir = TempDir::new("genown");
    let (mut ran, mut lines) = (0, 0);
    for _ in 0..BATCH {
        let program = Gen {
            kinds: (0..5)
                .map(|_| KINDS[rng.below(KINDS.len() as u64) as usize])
                .collect(),
            rng: &mut rng,
            vars: Vec::new(),
            funs: Vec::new(),
            names: 0,
            loops: 0,
        }
        .program();
        let (program, ended) = settle(&dir, &mut rng, program);
        match ended {
            Ok(()) => {
                ran += 1;
                lines += program.len();
            }
            Err(Wrong::Refused(_)) => {}
            Err(Wrong::Failed(kind, _)) => {
                let still =
                    |p: &Program| matches!(run(&dir, p), Err(Wrong::Failed(k, _)) if k == kind);
                let program = shrink_within(program, SHRINK_LIMIT, still);
                let again = run(&dir, &program);
                let Err(Wrong::Failed(_, text)) = again else {
                    unreachable!("the shrunk program fails too");
                };
                panic!("{text}\n{}", program.own_text());
            }
        }
    }
    assert!(ran > 0, "none of {BATCH} programs was accepted");
    if std::env::var_os("GENOWN_STATS").is_some() {
        println!("{name}: {ran} of {BATCH} ran, {} lines each", lines / ran);
    }
}

pub fn register(h: &mut Harness) {
    for i in 0..scaled(30) {
        let name = format!("genown/{i}");
        h.case(name.clone(), move || batch(&name));
    }
}
