//! GenOwn's `rustc` twins (TESTING 13 and 14; M4 plan g.3): random programs of moves,
//! borrows, functions of references, nullable ones, closures, a borrowing class and loops,
//! each written in Enrang and in Rust by TESTING 13's translation. Both compilers must accept or both refuse, and what
//! both accept must print the same, its destructors' lines included.
//!
//! Rust names each borrow's mode where Enrang infers it, so a twin's modes are found from
//! what is written through each binding, and a reference variable is a new Rust binding at
//! each assignment. An assignment inside a block has no such binding, so a program that
//! has one of an exclusive reference may be refused by `rustc` alone. So may one that
//! gives a `Pen` variable another pen while the old one's list is in use: in Enrang the
//! new pen may hold a loan on its own variable, and the error is a later use of it.
//!
//! They run when `RUSTC_TWINS` is set and `rustc` is found.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use enrang_testkit::{
    Harness, Rng, Shrink, TempDir, Xoshiro256, rng_for, scaled, shrink_within, skip_oracle, tool,
};

use crate::mutants::Host;
use crate::soundness::{Judged, judge};

/// Programs a case makes; `rustc` takes them in one file.
const BATCH: usize = 200;
const SHRINK_LIMIT: usize = 300;

const PRELUDE: &str = r#"
private function either(a: &i64[], b: &i64[]): &i64[] {
  if (a.length() > b.length()) { return a; }
  return b;
}
private function first(xs: &i64[]): &i64 { return &xs[0]; }
private function child(it: &Item): &Item {
  if (it.next.length() > 0) { return &it.next[0]; }
  return it;
}
private function exchange(a: &i64[], b: &i64[]): void {
  a.push(b[0]);
  b.push(a[0]);
}
private function compare(a: &i64[], b: &i64[]): void { console.log(a.length() > b.length()); }
private function eatList(xs: i64[]): void { console.log("list", xs.length()); }
private function eatText(s: string): void { console.log("text", s); }
private function eatItem(it: Item): void { console.log("item", it.name); }

private class Item {
  public xs: i64[];
  public name: string;
  public next: Item[] = [];
  public constructor(n: i64) {
    this.xs = [n];
    this.name = `i${n}`;
  }
  public destructor() { console.log("-", this.name); }
}

private class Pen {
  private to: &i64[];
  public constructor(to: &i64[]) { this.to = to; }
  public set(to: &i64[]): void { this.to = to; }
  public add(n: i64): void { this.to.push(n); }
  public list(): &i64[] { return this.to; }
}
"#;

const RUST_PRELUDE: &str = r#"#![allow(warnings, invalid_reference_casting)]
fn either<'a>(a: &'a Vec<i64>, b: &'a Vec<i64>) -> &'a Vec<i64> { if a.len() > b.len() { a } else { b } }
fn either_mut<'a>(a: &'a mut Vec<i64>, b: &'a mut Vec<i64>) -> &'a mut Vec<i64> { if a.len() > b.len() { a } else { b } }
fn first(xs: &Vec<i64>) -> &i64 { &xs[0] }
fn first_mut(xs: &mut Vec<i64>) -> &mut i64 { &mut xs[0] }
fn child(it: &Item) -> &Item { if it.next.len() > 0 { return &it.next[0]; } it }
fn child_mut(it: &mut Item) -> &mut Item { if it.next.len() > 0 { return &mut it.next[0]; } it }
fn exchange(a: &mut Vec<i64>, b: &mut Vec<i64>) { a.push(b[0]); b.push(a[0]); }
fn compare(a: &Vec<i64>, b: &Vec<i64>) { println!("{}", a.len() > b.len()); }
fn eat_list(xs: Vec<i64>) { println!("list {}", xs.len()); }
fn eat_text(s: String) { println!("text {s}"); }
fn eat_item(it: Item) { println!("item {}", it.name); }
struct Items(Vec<Item>);
impl Drop for Items { fn drop(&mut self) { while let Some(x) = self.0.pop() { drop(x); } } }
impl std::ops::Deref for Items { type Target = Vec<Item>; fn deref(&self) -> &Vec<Item> { &self.0 } }
impl std::ops::DerefMut for Items { fn deref_mut(&mut self) -> &mut Vec<Item> { &mut self.0 } }
struct Item { next: Items, name: String, xs: Vec<i64> }
impl Item { fn new(n: i64) -> Item { Item { next: Items(vec![]), name: format!("i{n}"), xs: vec![n] } } }
impl Drop for Item { fn drop(&mut self) { println!("- {}", self.name); } }
struct Pen<'a> { to: &'a mut Vec<i64> }
impl<'a> Pen<'a> {
    fn new(to: &'a mut Vec<i64>) -> Pen<'a> { Pen { to } }
    fn set(&mut self, to: &'a mut Vec<i64>) { self.to = to; }
    fn add(&mut self, n: i64) { self.to.push(n); }
    fn list(&self) -> &Vec<i64> { self.to }
    fn list_mut(&mut self) -> &mut Vec<i64> { self.to }
}
"#;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Kind {
    Num,
    List,
    Text,
    Item,
    /// `Item[]`, which only a path names.
    Items,
    Pen,
    /// A closure.
    Act,
}

/// A variable, whether it is a reference, and whether it may be `null`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Var {
    id: usize,
    kind: Kind,
    refers: bool,
    maybe: bool,
}

/// A variable or a part of what it owns or refers to.
#[derive(Clone, Debug)]
struct Place {
    root: Var,
    steps: &'static str,
}

/// A reference.
#[derive(Clone, Debug)]
enum Ref {
    /// `&place`, or a copy when the place is a whole reference variable.
    Of(Place),
    Either(Box<Ref>, Box<Ref>),
    First(Box<Ref>),
    Child(Box<Ref>),
    ListOf(Var),
    /// One of the program's own functions, by its number.
    Call(usize, Vec<Ref>),
}

#[derive(Clone, Debug)]
enum Value {
    New(u64),
    /// The variable's own value, or a number read from the place.
    Of(Place),
}

#[derive(Clone, Debug)]
enum Line {
    Own(Var, Value),
    Give(Var, Value),
    Point(Var, Ref),
    Repoint(Var, Ref),
    Pen(Var, Ref),
    SetPen(Var, Ref),
    /// Another pen in the variable.
    Repen(Var, Ref),
    /// A pen for one call.
    PenOnce(Ref, u64),
    AddPen(Var, u64),
    Push(Place, Value),
    Append(Place),
    Set(Place, &'static str, Value),
    Show(Place, Kind),
    Eat(Var),
    Exchange(Ref, Ref),
    Compare(Ref, Ref),
    If(u64, Vec<Line>, Vec<Line>),
    Repeat(Vec<Line>),
    Each(Var, Place, Vec<Line>),
    Break,
    Continue,
    /// A variable that may be `null`, then what it is given.
    Maybe(Var, Option<Ref>),
    Aim(Var, Option<Ref>),
    /// Another such variable with what the second one holds.
    Same(Var, Var),
    /// What runs when it isn't `null`, with a copy of it.
    IfSome(Var, Var, Vec<Line>),
    /// A closure, and a call of it.
    Act(Var, Vec<Line>),
    Run(Var),
    Do(usize, Vec<Ref>),
    Return(Ref),
}

/// A function of references, which ends with a `Return` if it gives one. A parameter that
/// a line points elsewhere is marked `let`, which says it may be written through.
#[derive(Clone, Debug)]
struct Fun {
    params: Vec<Var>,
    result: Option<Kind>,
    lines: Vec<Line>,
}

impl Fun {
    fn marked(&self, param: &Var) -> bool {
        repoints(&self.lines, *param)
    }
}

/// The functions, `None` for one shrinking took out, and the statements.
#[derive(Clone, Debug)]
struct Program {
    funs: Vec<Option<Fun>>,
    lines: Vec<Line>,
}

struct Gen<'r> {
    rng: &'r mut Xoshiro256,
    vars: Vec<Var>,
    ids: usize,
    loops: usize,
    funs: Vec<Option<Fun>>,
    /// What the function being made gives.
    returns: Option<Kind>,
}

const REFS: [Kind; 5] = [Kind::Num, Kind::List, Kind::List, Kind::Text, Kind::Item];
const OWNED: [Kind; 3] = [Kind::List, Kind::Text, Kind::Item];

impl Gen<'_> {
    fn one(&mut self, n: usize) -> usize {
        self.rng.below(n as u64) as usize
    }

    fn fresh(&mut self, kind: Kind, refers: bool) -> Var {
        self.ids += 1;
        Var {
            id: self.ids,
            kind,
            refers,
            maybe: false,
        }
    }

    fn var(&mut self, wanted: impl Fn(&Var) -> bool) -> Option<Var> {
        self.any(|v| !v.maybe && wanted(v))
    }

    fn any(&mut self, wanted: impl Fn(&Var) -> bool) -> Option<Var> {
        let of: Vec<Var> = self.vars.iter().copied().filter(|v| wanted(v)).collect();
        // More often a late one.
        (!of.is_empty()).then(|| of[self.one(of.len()).max(self.one(of.len()))])
    }

    fn place(&mut self, kind: Kind) -> Option<Place> {
        let ways: &[(Kind, &'static str)] = match kind {
            Kind::Num => &[(Kind::Num, ""), (Kind::List, "[0]"), (Kind::Item, ".xs[0]")],
            Kind::List => &[(Kind::List, ""), (Kind::List, ""), (Kind::Item, ".xs")],
            Kind::Text => &[(Kind::Text, ""), (Kind::Item, ".name")],
            Kind::Item => &[(Kind::Item, ""), (Kind::Item, ""), (Kind::Item, ".next[0]")],
            Kind::Items => &[(Kind::Item, ".next")],
            Kind::Pen | Kind::Act => return None,
        };
        let (of, steps) = ways[self.one(ways.len())];
        let root = self.var(|v| v.kind == of)?;
        // An item's list of items may be empty but for the first item's.
        (steps != ".next[0]" || root.id == 1).then_some(Place { root, steps })
    }

    /// The arguments of a function of the program's that gives `result`.
    fn call(&mut self, result: Option<Kind>, depth: usize) -> Option<(usize, Vec<Ref>)> {
        let gives = |f: &Option<Fun>| f.as_ref().is_some_and(|f| f.result == result);
        let of: Vec<usize> = (0..self.funs.len())
            .filter(|&i| gives(&self.funs[i]))
            .collect();
        let f = *of.get(self.one(of.len().max(1)))?;
        let params: Vec<Kind> = self.funs[f]
            .iter()
            .flat_map(|f| &f.params)
            .map(|p| p.kind)
            .collect();
        let args: Option<Vec<Ref>> = params.iter().map(|k| self.refer(*k, depth)).collect();
        Some((f, args?))
    }

    fn refer(&mut self, kind: Kind, depth: usize) -> Option<Ref> {
        if depth > 0
            && self.one(3) == 0
            && let Some((f, args)) = self.call(Some(kind), depth - 1)
        {
            return Some(Ref::Call(f, args));
        }
        if depth > 0 && self.one(3) == 0 {
            let inner = |g: &mut Self, k| Some(Box::new(g.refer(k, depth - 1)?));
            return match kind {
                Kind::Num => Some(Ref::First(inner(self, Kind::List)?)),
                Kind::Item => Some(Ref::Child(inner(self, Kind::Item)?)),
                Kind::List if self.one(2) == 0 => {
                    Some(Ref::ListOf(self.var(|v| v.kind == Kind::Pen)?))
                }
                Kind::List => {
                    let a = inner(self, Kind::List)?;
                    Some(Ref::Either(a, inner(self, Kind::List)?))
                }
                _ => None,
            };
        }
        Some(Ref::Of(self.place(kind)?))
    }

    fn number(&mut self) -> Value {
        match self.one(3) {
            0 => self.place(Kind::Num).map_or(Value::New(1), Value::Of),
            _ => Value::New(self.rng.below(9)),
        }
    }

    fn value(&mut self, kind: Kind) -> Value {
        let own = self.var(|v| v.kind == kind && !v.refers);
        match own.filter(|_| kind != Kind::Num && self.one(3) == 0) {
            Some(root) => Value::Of(Place { root, steps: "" }),
            None => Value::New(self.rng.below(90) + 10),
        }
    }

    /// Uses of some of the variables from `scope` on: a borrow matters while something
    /// that holds it is used later.
    fn last_uses(&mut self, scope: usize) -> Vec<Line> {
        let mut lines = Vec::new();
        for root in self.vars[scope..].to_vec() {
            if self.one(3) > 0 {
                continue;
            }
            let show = |root: Var| Line::Show(Place { root, steps: "" }, root.kind);
            lines.extend(match root.kind {
                Kind::Act => Some(Line::Run(root)),
                kind if root.maybe => {
                    let copy = self.fresh(kind, true);
                    Some(Line::IfSome(root, copy, vec![show(copy)]))
                }
                _ => root.refers.then(|| show(root)),
            });
        }
        lines
    }

    /// The lines of a block, which binds `bound`.
    fn block(&mut self, most: usize, depth: usize, bound: Option<Var>) -> Vec<Line> {
        let scope = self.vars.len();
        self.vars.extend(bound);
        let n = self.one(most) + 1;
        let mut lines: Vec<Line> = (0..n).filter_map(|_| self.line(depth)).collect();
        lines.extend(self.last_uses(scope));
        if let Some(kind) = self.returns.filter(|_| self.one(4) == 0) {
            lines.extend(self.refer(kind, 1).map(Line::Return));
        } else if self.loops > 0 && self.one(6) == 0 {
            lines.push([Line::Break, Line::Continue][self.one(2)].clone());
        }
        self.vars.truncate(scope);
        lines
    }

    fn function(&mut self) -> Fun {
        let kinds: Vec<Kind> = (0..self.one(3) + 1).map(|_| REFS[self.one(5)]).collect();
        let params: Vec<Var> = kinds.iter().map(|k| self.fresh(*k, true)).collect();
        self.vars = params.clone();
        // What it gives is at least a part of one parameter.
        let root = params[self.one(params.len())];
        let (kind, steps) = match (root.kind, self.one(4)) {
            (Kind::List, 0) => (Kind::Num, "[0]"),
            (Kind::Item, 0) => (Kind::List, ".xs"),
            (Kind::Item, 1) => (Kind::Text, ".name"),
            (kind, _) => (kind, ""),
        };
        // A `&string` that comes from one may be a part of a string, which can't grow (N6).
        let part = kind == Kind::Text && kinds.contains(&kind);
        self.returns = (self.one(5) > 0 && !part).then_some(kind);
        let n = self.one(4);
        let mut lines: Vec<Line> = (0..n).filter_map(|_| self.line(1)).collect();
        let result = self.returns.take();
        if result.is_some() {
            let last = self.refer(kind, 1);
            lines.push(Line::Return(last.unwrap_or(Ref::Of(Place { root, steps }))));
        }
        self.vars.clear();
        Fun {
            params,
            result,
            lines,
        }
    }

    /// A line a closure may hold: it declares and moves nothing.
    fn effect(&mut self) -> Option<Line> {
        let scope = self.vars.len();
        (0..12).find_map(|_| {
            let line = self.line(0);
            self.vars.truncate(scope);
            line.filter(|line| {
                matches!(
                    line,
                    Line::Push(..)
                        | Line::Append(_)
                        | Line::Set(..)
                        | Line::Show(..)
                        | Line::AddPen(..)
                        | Line::Exchange(..)
                        | Line::Compare(..)
                        | Line::Do(..)
                )
            })
        })
    }

    fn line(&mut self, depth: usize) -> Option<Line> {
        Some(match self.one(if depth > 0 { 37 } else { 30 }) {
            0..=3 => {
                let kind = REFS[self.one(5)];
                let from = self.refer(kind, 2)?;
                let var = self.fresh(kind, true);
                self.vars.push(var);
                Line::Point(var, from)
            }
            4 | 5 => {
                let var = self.var(|v| v.refers)?;
                Line::Repoint(var, self.refer(var.kind, 2)?)
            }
            6 => {
                let kind = OWNED[self.one(3)];
                let value = self.value(kind);
                let var = self.fresh(kind, false);
                self.vars.push(var);
                Line::Own(var, value)
            }
            7 => {
                // The first item's list of items is never empty.
                let var = self.var(|v| !v.refers && v.id > 1 && OWNED.contains(&v.kind))?;
                Line::Give(var, self.value(var.kind))
            }
            8 => {
                let from = self.refer(Kind::List, 1)?;
                let var = self.fresh(Kind::Pen, false);
                self.vars.push(var);
                Line::Pen(var, from)
            }
            9 => {
                let pen = self.var(|v| v.kind == Kind::Pen)?;
                Line::SetPen(pen, self.refer(Kind::List, 1)?)
            }
            10 => Line::AddPen(self.var(|v| v.kind == Kind::Pen)?, self.rng.below(9)),
            11 | 12 => Line::Push(self.place(Kind::List)?, self.number()),
            13 => Line::Append(self.place(Kind::Text)?),
            14 | 15 => {
                let place = self.place(Kind::Num)?;
                // A sum of numbers of its own size could overflow in a loop.
                match self.one(2) {
                    0 => Line::Set(place, "=", self.number()),
                    _ => Line::Set(place, "+=", Value::New(self.rng.below(9))),
                }
            }
            16 | 17 => {
                let kind = REFS[self.one(5)];
                Line::Show(self.place(kind)?, kind)
            }
            18 => Line::Eat(self.var(|v| !v.refers && OWNED.contains(&v.kind))?),
            19 => Line::Exchange(self.refer(Kind::List, 1)?, self.refer(Kind::List, 1)?),
            20 => Line::Compare(self.refer(Kind::List, 1)?, self.refer(Kind::List, 1)?),
            21 => {
                let pen = self.var(|v| v.kind == Kind::Pen)?;
                Line::Repen(pen, self.refer(Kind::List, 1)?)
            }
            22 => Line::PenOnce(self.refer(Kind::List, 1)?, self.rng.below(9)),
            23 => {
                let (f, args) = self.call(None, 1)?;
                Line::Do(f, args)
            }
            24 => {
                let kind = REFS[self.one(5)];
                let mut var = self.fresh(kind, true);
                var.maybe = true;
                let from = self.one(2);
                let from = (from > 0).then(|| self.refer(var.kind, 1)).flatten();
                self.vars.push(var);
                Line::Maybe(var, from)
            }
            25 => {
                let from = self.any(|v| v.maybe)?;
                let mut var = self.fresh(from.kind, true);
                var.maybe = true;
                self.vars.push(var);
                Line::Same(var, from)
            }
            26 => {
                let var = self.any(|v| v.maybe)?;
                let from = self.one(4);
                Line::Aim(var, (from > 0).then(|| self.refer(var.kind, 1)).flatten())
            }
            27 => {
                let n = self.one(2) + 1;
                let lines: Vec<Line> = (0..n).filter_map(|_| self.effect()).collect();
                let var = self.fresh(Kind::Act, false);
                self.vars.push(var);
                Line::Act(var, lines)
            }
            28 | 29 => Line::Run(self.var(|v| v.kind == Kind::Act)?),
            30 | 31 => {
                let var = self.any(|v| v.maybe)?;
                let copy = self.fresh(var.kind, true);
                Line::IfSome(var, copy, self.block(3, depth - 1, Some(copy)))
            }
            32 | 33 => {
                let turn = self.rng.below(3);
                let then = self.block(3, depth - 1, None);
                let other = match self.one(3) {
                    0 => self.block(2, depth - 1, None),
                    _ => Vec::new(),
                };
                Line::If(turn, then, other)
            }
            34 => {
                self.loops += 1;
                let body = self.block(4, depth - 1, None);
                self.loops -= 1;
                Line::Repeat(body)
            }
            _ => {
                let (kind, of) = [(Kind::Num, Kind::List), (Kind::Item, Kind::Items)][self.one(2)];
                let over = self.place(of)?;
                let var = self.fresh(kind, true);
                self.loops += 1;
                let body = self.block(4, depth - 1, Some(var));
                self.loops -= 1;
                Line::Each(var, over, body)
            }
        })
    }

    fn program(&mut self) -> Program {
        // The first five are the statements' own.
        self.ids = 5;
        for _ in 0..self.one(4) {
            let fun = self.function();
            self.funs.push(Some(fun));
        }
        let after = std::mem::take(&mut self.ids);
        let mut lines = Vec::new();
        for kind in [Kind::Item, Kind::List, Kind::List, Kind::Text, Kind::Num] {
            let var = self.fresh(kind, false);
            self.vars.push(var);
            lines.push(Line::Own(var, Value::New(10 + var.id as u64)));
        }
        self.ids = after;
        let n = 5 + self.one(8);
        lines.extend((0..n).filter_map(|_| self.line(2)));
        lines.extend(self.last_uses(0));
        Program {
            funs: std::mem::take(&mut self.funs),
            lines,
        }
    }
}

/// What a Rust function's signature says that an Enrang one leaves to inference.
#[derive(Clone, Default, PartialEq, Eq)]
struct Signature {
    /// Which parameters something is written through.
    exclusive: Vec<bool>,
    /// Which its result comes from.
    sources: BTreeSet<usize>,
}

impl Signature {
    /// Whether the call takes argument `i` for writing, when its result `gives` one.
    fn writes(&self, i: usize, gives: bool) -> bool {
        self.exclusive.get(i).is_some_and(|&x| x) || gives && self.sources.contains(&i)
    }
}

/// What the lines of one scope say about the bindings in them, found by writing them
/// until nothing more is found.
#[derive(Clone, Default, PartialEq, Eq)]
struct Found {
    /// The bindings something is written through.
    exclusive: Vec<bool>,
    /// The parameters each binding comes from.
    from: Vec<BTreeSet<usize>>,
    /// The parameters that what is returned comes from.
    returned: BTreeSet<usize>,
}

/// Writes lines in one of the languages.
struct Writer<'s> {
    rust: bool,
    out: String,
    depth: usize,
    /// For each scope the variables declared in it, with the Rust binding each one is at.
    scopes: Vec<HashMap<usize, usize>>,
    bindings: usize,
    found: Found,
    /// A twin that `rustc` may refuse alone.
    unsure: bool,
    /// The pens whose list something takes, and those that another replaces.
    listed: Vec<Var>,
    replaced: Vec<Var>,
    /// The variables that closures name.
    captured: Vec<Var>,
    /// Those of the functions before this one.
    signatures: &'s [Signature],
    inside: bool,
}

/// `program` in Enrang.
fn enrang(program: &Program) -> String {
    let none = vec![Signature::default(); program.funs.len()];
    let mut w = Writer::new(false, Found::default(), &none);
    w.body(&program.lines);
    let mut out = w.out;
    for (i, fun) in program.funs.iter().enumerate() {
        let Some(fun) = fun else { continue };
        let param = |p: &Var| {
            let mark = if fun.marked(p) { "let " } else { "" };
            format!("{mark}v{}: &{}", p.id, p.kind.name())
        };
        let params: Vec<String> = fun.params.iter().map(param).collect();
        let result = fun
            .result
            .map_or("void".to_owned(), |k| format!("&{}", k.name()));
        let mut w = Writer::new(false, Found::default(), &none);
        w.function(fun);
        let params = params.join(", ");
        let _ = write!(
            out,
            "\nprivate function f{i}({params}): {result} {{\n{}}}\n",
            w.out
        );
    }
    out + PRELUDE
}

/// `program` as the body of a Rust function, and whether `rustc` may refuse it alone.
fn rust(program: &Program) -> (String, bool) {
    let mut signatures: Vec<Signature> = Vec::new();
    let mut unsure = false;
    let mut out = String::new();
    for (i, fun) in program.funs.iter().enumerate() {
        let Some(fun) = fun else {
            signatures.push(Signature::default());
            continue;
        };
        let w = settled(&signatures, |w| w.function(fun));
        let signature = Signature {
            exclusive: w.found.exclusive[..fun.params.len()].to_vec(),
            sources: w.found.returned.clone(),
        };
        let _ = write!(out, "{} {{\n{}}}\n", head(i, fun, false, &signature), w.out);
        if let Some(kind) = fun.result {
            // The caller alone decides whether the one reference it gets is written
            // through (N6), so the body is not checked for it.
            let args: Vec<String> = fun.params.iter().map(|p| format!("v{}", p.id)).collect();
            let (args, ty) = (args.join(", "), kind.rust());
            let body = format!("unsafe {{ &mut *(f{i}({args}) as *const {ty} as *mut {ty}) }}");
            let _ = writeln!(out, "{} {{ {body} }}", head(i, fun, true, &signature));
        }
        unsure |= w.unsure;
        signatures.push(signature);
    }
    let w = settled(&signatures, |w| w.body(&program.lines));
    (out + &w.out, unsure | w.unsure)
}

/// Writes in Rust with `write` until it finds nothing more.
fn settled<'s>(signatures: &'s [Signature], write: impl Fn(&mut Writer<'s>)) -> Writer<'s> {
    let mut found = Found::default();
    loop {
        let mut w = Writer::new(true, found.clone(), signatures);
        write(&mut w);
        if w.found == found {
            return w;
        }
        found = w.found;
    }
}

/// The Rust signature of function `i`, whose result is written through if it `gives`.
fn head(i: usize, fun: &Fun, gives: bool, signature: &Signature) -> String {
    let refer = |kind: Kind, life: bool, writes: bool| {
        let (life, mode) = (
            if life { "'a " } else { "" },
            if writes { "mut " } else { "" },
        );
        format!("&{life}{mode}{}", kind.rust())
    };
    let param = |(at, p): (usize, &Var)| {
        let ty = refer(
            p.kind,
            signature.sources.contains(&at),
            signature.writes(at, gives),
        );
        format!("mut v{}: {ty}", p.id)
    };
    let params: Vec<String> = fun.params.iter().enumerate().map(param).collect();
    let suffix = if gives { "_mut" } else { "" };
    let result = fun
        .result
        .map_or(String::new(), |k| format!(" -> {}", refer(k, true, gives)));
    format!("fn f{i}{suffix}<'a>({}){result}", params.join(", "))
}

impl<'s> Writer<'s> {
    fn new(rust: bool, found: Found, signatures: &'s [Signature]) -> Writer<'s> {
        Writer {
            rust,
            out: String::new(),
            depth: 0,
            scopes: Vec::new(),
            bindings: 0,
            found,
            unsure: false,
            listed: Vec::new(),
            replaced: Vec::new(),
            captured: Vec::new(),
            signatures,
            inside: false,
        }
    }

    fn body(&mut self, lines: &[Line]) {
        self.put("let turn = 0;", "let mut turn = 0;");
        self.lines(lines);
        self.unsure |= self.replaced.iter().any(|pen| self.listed.contains(pen));
    }

    fn function(&mut self, fun: &Fun) {
        self.inside = true;
        self.scopes.push(HashMap::new());
        for (i, param) in fun.params.iter().enumerate() {
            self.bind(*param, [i].into());
            self.found.exclusive[i] |= fun.marked(param);
        }
        self.body(&fun.lines);
        self.scopes.pop();
    }

    fn put(&mut self, enrang: &str, rust: &str) {
        let line = if self.rust { rust } else { enrang };
        let _ = writeln!(self.out, "{}{line}", "  ".repeat(self.depth));
    }

    fn lines(&mut self, lines: &[Line]) {
        self.scopes.push(HashMap::new());
        for line in lines {
            self.line(line);
            // `rustc` does not judge what never runs.
            if jumps(line) {
                break;
            }
        }
        self.scopes.pop();
    }

    fn bind(&mut self, var: Var, from: BTreeSet<usize>) {
        let id = self.bindings;
        self.bindings += 1;
        if self.found.exclusive.len() <= id {
            self.found.exclusive.resize(id + 1, false);
            self.found.from.resize(id + 1, BTreeSet::new());
        }
        self.found.from[id].extend(from);
        let scope = self.scopes.last_mut().expect("a scope");
        scope.insert(var.id, id);
    }

    /// Whether something is written through the binding made next.
    fn next_writes(&self) -> bool {
        self.found.exclusive.get(self.bindings).is_some_and(|&x| x)
    }

    /// The parameters the reference comes from.
    fn from(&self, r: &Ref) -> BTreeSet<usize> {
        match r {
            Ref::Of(place) => self.from_var(place.root),
            Ref::ListOf(pen) => self.from_var(*pen),
            Ref::Either(a, b) => &self.from(a) | &self.from(b),
            Ref::First(of) | Ref::Child(of) => self.from(of),
            Ref::Call(f, args) => {
                let sources = self.signatures[*f].sources.iter();
                sources.flat_map(|&i| self.from(&args[i])).collect()
            }
        }
    }

    fn from_var(&self, var: Var) -> BTreeSet<usize> {
        match var.refers || var.kind == Kind::Pen {
            true => self.found.from[self.binding(var)].clone(),
            false => BTreeSet::new(),
        }
    }

    fn call(&mut self, f: usize, args: &[Ref], writes: bool) -> String {
        let signature = &self.signatures[f];
        let args: Vec<String> = (args.iter().enumerate())
            .map(|(i, arg)| self.refer(arg, signature.writes(i, writes)))
            .collect();
        let suffix = if self.rust && writes { "_mut" } else { "" };
        format!("f{f}{suffix}({})", args.join(", "))
    }

    fn binding(&self, var: Var) -> usize {
        let found = self.scopes.iter().rev().find_map(|s| s.get(&var.id));
        *found.expect("a declared variable")
    }

    fn place(&mut self, place: &Place, writes: bool) -> String {
        if writes && place.root.refers {
            let binding = self.binding(place.root);
            self.found.exclusive[binding] = true;
        }
        format!("v{}{}", place.root.id, place.steps)
    }

    /// The place as a value that is read or written whole.
    fn whole(&mut self, place: &Place, writes: bool) -> String {
        let star = if place.root.refers && place.steps.is_empty() {
            "*"
        } else {
            ""
        };
        star.to_owned() + &self.place(place, writes)
    }

    fn refer(&mut self, r: &Ref, writes: bool) -> String {
        let suffix = if self.rust && writes { "_mut" } else { "" };
        match r {
            Ref::Of(place) if self.rust => {
                let mode = if writes { "&mut " } else { "&" };
                mode.to_owned() + &self.whole(place, writes)
            }
            Ref::Of(place) => match place.root.refers && place.steps.is_empty() {
                true => self.place(place, writes),
                false => "&".to_owned() + &self.place(place, writes),
            },
            Ref::Either(a, b) => {
                let (a, b) = (self.refer(a, writes), self.refer(b, writes));
                format!("either{suffix}({a}, {b})")
            }
            Ref::First(of) => format!("first{suffix}({})", self.refer(of, writes)),
            Ref::Child(of) => format!("child{suffix}({})", self.refer(of, writes)),
            Ref::ListOf(pen) => {
                self.listed.push(*pen);
                format!("v{}.list{suffix}()", pen.id)
            }
            Ref::Call(f, args) => self.call(*f, args, writes),
        }
    }

    fn value(&mut self, kind: Kind, value: &Value) -> String {
        match (value, kind) {
            (Value::Of(place), _) => self.whole(place, false),
            (Value::New(n), Kind::List) if self.rust => format!("vec![{n}]"),
            (Value::New(n), Kind::List) => format!("[{n}]"),
            (Value::New(n), Kind::Text) if self.rust => format!("String::from(\"t{n}\")"),
            (Value::New(n), Kind::Text) => format!("\"t{n}\""),
            (Value::New(n), Kind::Item) if self.rust => format!("Item::new({n})"),
            (Value::New(n), Kind::Item) => format!("new Item({n})"),
            (Value::New(n), _) => n.to_string(),
        }
    }

    fn block(&mut self, enrang: &str, rust: &str, lines: &[Line]) {
        self.put(enrang, rust);
        self.depth += 1;
        self.lines(lines);
        self.depth -= 1;
        self.put("}", "}");
    }

    fn line(&mut self, line: &Line) {
        match line {
            Line::Own(var, value) => {
                let text = self.value(var.kind, value);
                self.bind(*var, BTreeSet::new());
                let (id, name) = (var.id, var.kind.name());
                self.put(
                    &format!("let v{id}: {name} = {text};"),
                    &format!("let mut v{id} = {text};"),
                );
                if id == 1 {
                    self.put("v1.next.push(new Item(1));", "v1.next.push(Item::new(1));");
                }
            }
            Line::Give(var, value) => {
                let text = self.value(var.kind, value);
                let text = format!("v{} = {text};", var.id);
                self.put(&text, &text);
            }
            Line::Point(var, from) => self.point(*var, from, "let "),
            Line::Repoint(var, from) => {
                if self.binds_anew(*var) {
                    return self.point(*var, from, "");
                }
                let text = self.assigned(*var, from);
                let text = format!("v{} = {text};", var.id);
                self.put(&text, &text);
            }
            Line::Pen(var, from) => {
                // `Pen` writes through its field, so whatever it holds is exclusive.
                let text = self.refer(from, true);
                self.bind(*var, self.from(from));
                self.put(
                    &format!("let v{} = new Pen({text});", var.id),
                    &format!("let mut v{} = Pen::new({text});", var.id),
                );
            }
            Line::SetPen(var, from) => {
                self.join(*var, from);
                let text = format!("v{}.set({});", var.id, self.refer(from, true));
                self.put(&text, &text);
            }
            Line::Repen(var, from) => {
                self.replaced.push(*var);
                self.join(*var, from);
                let text = self.refer(from, true);
                self.put(
                    &format!("v{} = new Pen({text});", var.id),
                    &format!("v{} = Pen::new({text});", var.id),
                );
            }
            Line::PenOnce(from, n) => {
                let text = self.refer(from, true);
                self.put(
                    &format!("new Pen({text}).add({n});"),
                    &format!("Pen::new({text}).add({n});"),
                );
            }
            Line::AddPen(var, n) => {
                let text = format!("v{}.add({n});", var.id);
                self.put(&text, &text);
            }
            Line::Push(list, value) => {
                let value = self.value(Kind::Num, value);
                let list = self.place(list, true);
                // Enrang borrows the receiver after the arguments, Rust reserves it before.
                self.put(
                    &format!("{list}.push({value});"),
                    &format!("let x = {value}; {list}.push(x);"),
                );
            }
            Line::Append(place) => {
                let text = self.whole(place, true);
                self.put(&format!("{text} += \"!\";"), &format!("{text} += \"!\";"));
            }
            Line::Set(place, op, value) => {
                let value = self.value(Kind::Num, value);
                let text = format!("{} {op} {value};", self.whole(place, true));
                self.put(&text, &text);
            }
            Line::Show(place, kind) => {
                let text = match kind {
                    Kind::Num => self.whole(place, false),
                    Kind::Item => self.place(place, false) + ".name",
                    _ => {
                        let len = if self.rust { ".len()" } else { ".length()" };
                        self.place(place, false) + len
                    }
                };
                self.put(
                    &format!("console.log({text});"),
                    &format!("println!(\"{{}}\", {text});"),
                );
            }
            Line::Eat(var) => {
                let (enrang, rust) = match var.kind {
                    Kind::List => ("eatList", "eat_list"),
                    Kind::Text => ("eatText", "eat_text"),
                    _ => ("eatItem", "eat_item"),
                };
                let id = var.id;
                self.put(&format!("{enrang}(v{id});"), &format!("{rust}(v{id});"));
            }
            Line::Exchange(a, b) => {
                let text = format!(
                    "exchange({}, {});",
                    self.refer(a, true),
                    self.refer(b, true)
                );
                self.put(&text, &text);
            }
            Line::Compare(a, b) => {
                let (a, b) = (self.refer(a, false), self.refer(b, false));
                let text = format!("compare({a}, {b});");
                self.put(&text, &text);
            }
            Line::If(turn, then, other) => {
                self.put("turn += 1;", "turn += 1;");
                let (enrang, rust) = (
                    format!("if (turn % 3 == {turn}) {{"),
                    format!("if turn % 3 == {turn} {{"),
                );
                self.block(&enrang, &rust, then);
                if !other.is_empty() {
                    // `} else {` on the line of the block's end.
                    self.out.truncate(self.out.trim_end().len());
                    self.out.push(' ');
                    let at = self.out.len();
                    self.block("else {", "else {", other);
                    let pad = self.depth * 2;
                    self.out.replace_range(at..at + pad, "");
                }
            }
            Line::Repeat(body) => {
                self.block("for (const k of 0..3) {", "for k in 0..3 {", body);
            }
            Line::Each(var, over, body) => {
                // The variable is bound in the body's scope, which the binding's number
                // comes before.
                let writes = self.next_writes();
                let source = self.place(over, writes);
                let from = self.from_var(over.root);
                self.scopes.push(HashMap::new());
                self.bind(*var, from);
                let of = match over.root.refers && over.steps.is_empty() {
                    true => source.clone(),
                    false => format!("&{source}"),
                };
                // Enrang holds the source's own variable too, from each turn to the
                // next, so what reads the elements keeps a borrow of it.
                let iter = match (writes, repoints(body, over.root)) {
                    (false, false) => format!("{source}.iter()"),
                    (true, false) => format!("{source}.iter_mut()"),
                    (false, true) => {
                        let root = over.root.id;
                        format!(
                            "{{ let s = &v{root}; {source}.iter().inspect(move |_| {{ let _ = &s; }}) }}"
                        )
                    }
                    (true, true) => {
                        let steps = over.steps;
                        format!("{{ let s = &mut v{}; s{steps}.iter_mut() }}", over.root.id)
                    }
                };
                self.block(
                    &format!("for (let v{} of {of}) {{", var.id),
                    &format!("for mut v{} in {iter} {{", var.id),
                    body,
                );
                self.scopes.pop();
            }
            Line::Break => self.put("break;", "break;"),
            Line::Continue => self.put("continue;", "continue;"),
            Line::Maybe(var, from) => self.maybe(*var, from.as_ref(), "let "),
            Line::Aim(var, from) => {
                if self.binds_anew(*var) {
                    return self.maybe(*var, from.as_ref(), "");
                }
                let text = from.as_ref().map(|from| self.assigned(*var, from));
                let id = var.id;
                match text {
                    None => self.put(&format!("v{id} = null;"), &format!("v{id} = None;")),
                    Some(text) => self.put(
                        &format!("v{id} = {text};"),
                        &format!("v{id} = Some({text});"),
                    ),
                }
            }
            Line::Same(var, of) => {
                let pattern = self.pattern(*of);
                let (id, to, name) = (var.id, of.id, var.kind.name());
                self.bind(*var, self.from_var(*of));
                self.put(
                    &format!("let v{id}: &{name} | null = v{to};"),
                    &format!("let mut v{id} = if let Some({pattern}v) = v{to} {{ Some(v) }} else {{ None }};"),
                );
            }
            Line::IfSome(var, copy, body) => {
                let pattern = self.pattern(*var);
                let (id, to) = (copy.id, var.id);
                self.put(
                    &format!("if (v{to} != null) {{"),
                    &format!("if let Some({pattern}v{id}) = v{to} {{"),
                );
                self.depth += 1;
                let from = self.from_var(*var);
                self.scopes.push(HashMap::new());
                self.bind(*copy, from);
                self.put(
                    &format!("let v{id}: &{} = v{to};", copy.kind.name()),
                    &format!("let mut v{id} = v{id};"),
                );
                self.lines(body);
                self.scopes.pop();
                self.depth -= 1;
                self.put("}", "}");
            }
            Line::Act(var, body) => {
                self.bind(*var, BTreeSet::new());
                self.captured.extend(body.iter().flat_map(uses));
                let id = var.id;
                self.put(
                    &format!("const v{id} = () => {{"),
                    &format!("let mut v{id} = || {{"),
                );
                self.depth += 1;
                self.lines(body);
                self.depth -= 1;
                self.put("};", "};");
            }
            Line::Run(var) => {
                let text = format!("v{}();", var.id);
                self.put(&text, &text);
            }
            Line::Do(f, args) => {
                let text = self.call(*f, args, false) + ";";
                self.put(&text, &text);
            }
            Line::Return(r) => {
                let from = self.from(r);
                self.found.returned.extend(from);
                let text = format!("return {};", self.refer(r, false));
                self.put(&text, &text);
                // In a block, it may be the case that `rustc` is known to refuse.
                self.unsure |= self.scopes.len() > 2;
            }
        }
    }

    /// Whether pointing `var` elsewhere makes a new Rust binding: not from a block inside
    /// its own, nor where a closure locks the variable itself.
    fn binds_anew(&self, var: Var) -> bool {
        let here = self.scopes.last().expect("a scope");
        here.contains_key(&var.id) && !self.captured.contains(&var)
    }

    /// What `var` is pointed at when it keeps its Rust binding, which has one mode, and one
    /// lifetime, for all it is ever given.
    fn assigned(&mut self, var: Var, from: &Ref) -> String {
        let writes = self.found.exclusive[self.binding(var)];
        self.unsure |= writes || self.inside;
        self.join(var, from);
        self.refer(from, writes)
    }

    fn join(&mut self, var: Var, from: &Ref) {
        let (binding, from) = (self.binding(var), self.from(from));
        self.found.from[binding].extend(from);
    }

    /// How Rust borrows again what nullable `of` refers to, in the mode of the binding
    /// made next.
    fn pattern(&mut self, of: Var) -> &'static str {
        let (binding, writes) = (self.binding(of), self.next_writes());
        self.found.exclusive[binding] |= writes;
        match (self.found.exclusive[binding], writes) {
            (true, true) => "&mut ref mut ",
            (true, false) => "&mut ref ",
            _ => "",
        }
    }

    fn maybe(&mut self, var: Var, from: Option<&Ref>, word: &str) {
        let (id, name) = (var.id, var.kind.name());
        let writes = self.next_writes();
        let ty = match word.is_empty() {
            true => String::new(),
            false => format!(": &{name} | null"),
        };
        let text = from.map(|from| self.refer(from, writes));
        self.bind(var, from.map(|from| self.from(from)).unwrap_or_default());
        let mode = if writes { "mut " } else { "" };
        let value = text
            .as_ref()
            .map_or("None".to_owned(), |text| format!("Some({text})"));
        self.put(
            &format!("{word}v{id}{ty} = {};", text.as_deref().unwrap_or("null")),
            &format!(
                "let mut v{id}: Option<&{mode}{}> = {value};",
                var.kind.rust()
            ),
        );
    }

    fn point(&mut self, var: Var, from: &Ref, word: &str) {
        let writes = self.next_writes();
        let text = self.refer(from, writes);
        self.bind(var, self.from(from));
        let id = var.id;
        let ty = match word.is_empty() {
            true => String::new(),
            false => format!(": &{}", var.kind.name()),
        };
        self.put(
            &format!("{word}v{id}{ty} = {text};"),
            &format!("let mut v{id} = {text};"),
        );
    }
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Num => "i64",
            Kind::List => "i64[]",
            Kind::Text => "string",
            Kind::Item => "Item",
            Kind::Items => "Item[]",
            Kind::Pen => "Pen",
            Kind::Act => "() => void",
        }
    }

    fn rust(self) -> &'static str {
        match self {
            Kind::List => "Vec<i64>",
            Kind::Text => "String",
            kind => kind.name(),
        }
    }
}

/// Whether nothing after the line runs.
fn jumps(line: &Line) -> bool {
    let ends = |lines: &[Line]| lines.iter().any(jumps);
    match line {
        Line::Break | Line::Continue | Line::Return(_) => true,
        Line::If(_, a, b) => ends(a) && ends(b),
        _ => false,
    }
}

/// Whether a line of `body` points `var` elsewhere.
fn repoints(body: &[Line], var: Var) -> bool {
    body.iter().any(|line| match line {
        Line::Repoint(v, _) => *v == var,
        Line::If(_, a, b) => repoints(a, var) || repoints(b, var),
        Line::Repeat(b) | Line::Each(_, _, b) | Line::IfSome(_, _, b) => repoints(b, var),
        _ => false,
    })
}

/// `lines` without those whose numbers `cut` has, counting from `at`, nor those that
/// name a variable no line before declares.
fn without(lines: &[Line], cut: &[usize], at: &mut usize, known: &mut Vec<Var>) -> Vec<Line> {
    let scope = known.len();
    let mut kept = Vec::new();
    for line in lines {
        let gone = cut.contains(at);
        *at += 1;
        let mut part = |lines: &[Line], var: Option<Var>, known: &mut Vec<Var>| {
            known.extend(var);
            let part = without(lines, cut, at, known);
            known.truncate(known.len() - usize::from(var.is_some()));
            part
        };
        let line = match line {
            Line::If(turn, then, other) => {
                Line::If(*turn, part(then, None, known), part(other, None, known))
            }
            Line::Repeat(body) => Line::Repeat(part(body, None, known)),
            Line::Each(var, over, body) => {
                Line::Each(*var, over.clone(), part(body, Some(*var), known))
            }
            Line::IfSome(var, copy, body) => {
                Line::IfSome(*var, *copy, part(body, Some(*copy), known))
            }
            Line::Act(var, body) => Line::Act(*var, part(body, None, known)),
            line => line.clone(),
        };
        let empty = match &line {
            Line::If(_, a, b) => a.is_empty() && b.is_empty(),
            Line::Repeat(body) | Line::Each(_, _, body) | Line::IfSome(_, _, body) => {
                body.is_empty()
            }
            _ => false,
        };
        if !gone && !empty && uses(&line).iter().all(|v| known.contains(v)) {
            if let Line::Own(var, _)
            | Line::Point(var, _)
            | Line::Pen(var, _)
            | Line::Maybe(var, _)
            | Line::Same(var, _)
            | Line::Act(var, _) = &line
            {
                known.push(*var);
            }
            kept.push(line);
        }
    }
    known.truncate(scope);
    kept
}

/// The variables the line itself names, but for the one it declares.
fn uses(line: &Line) -> Vec<Var> {
    fn refer(r: &Ref, out: &mut Vec<Var>) {
        match r {
            Ref::Of(place) => out.push(place.root),
            Ref::Either(a, b) => {
                refer(a, out);
                refer(b, out);
            }
            Ref::First(of) | Ref::Child(of) => refer(of, out),
            Ref::ListOf(pen) => out.push(*pen),
            Ref::Call(_, args) => args.iter().for_each(|arg| refer(arg, out)),
        }
    }
    let mut out = Vec::new();
    match line {
        Line::Give(var, _) | Line::Repoint(var, _) | Line::SetPen(var, _) | Line::Repen(var, _) => {
            out.push(*var);
        }
        Line::AddPen(var, _) | Line::Eat(var) | Line::Run(var) => out.push(*var),
        Line::Aim(var, _) | Line::IfSome(var, ..) | Line::Same(_, var) => out.push(*var),
        Line::Push(place, _) | Line::Append(place) | Line::Set(place, ..) => out.push(place.root),
        Line::Show(place, _) | Line::Each(_, place, _) => out.push(place.root),
        _ => {}
    }
    match line {
        Line::Own(_, Value::Of(place))
        | Line::Give(_, Value::Of(place))
        | Line::Push(_, Value::Of(place))
        | Line::Set(_, _, Value::Of(place)) => out.push(place.root),
        Line::Point(_, r)
        | Line::Repoint(_, r)
        | Line::Pen(_, r)
        | Line::SetPen(_, r)
        | Line::Repen(_, r)
        | Line::PenOnce(r, _) => {
            refer(r, &mut out);
        }
        Line::Exchange(a, b) | Line::Compare(a, b) => {
            refer(a, &mut out);
            refer(b, &mut out);
        }
        Line::Maybe(_, Some(r)) | Line::Aim(_, Some(r)) | Line::Return(r) => refer(r, &mut out),
        Line::Do(_, args) => args.iter().for_each(|arg| refer(arg, &mut out)),
        _ => {}
    }
    out
}

fn count(lines: &[Line]) -> usize {
    let inner = |line: &Line| match line {
        Line::If(_, a, b) => count(a) + count(b),
        Line::Repeat(b) | Line::Each(_, _, b) | Line::IfSome(_, _, b) | Line::Act(_, b) => count(b),
        _ => 0,
    };
    lines.iter().map(|line| 1 + inner(line)).sum()
}

impl Program {
    fn len(&self) -> usize {
        let funs: usize = self
            .funs
            .iter()
            .flatten()
            .map(|f| 1 + count(&f.lines))
            .sum();
        funs + count(&self.lines)
    }

    /// The program without the lines whose numbers `cut` has, the functions' first, and
    /// without function `gone`; `None` where a function would then give nothing or one
    /// that is called be missing.
    fn cut(&self, cut: &[usize], gone: Option<usize>) -> Option<Program> {
        let mut at = 0;
        let mut funs = Vec::new();
        for (i, fun) in self.funs.iter().enumerate() {
            let Some(fun) = fun.as_ref().filter(|_| gone != Some(i)) else {
                funs.push(None);
                continue;
            };
            let lines = without(&fun.lines, cut, &mut at, &mut fun.params.clone());
            let ends = matches!(lines.last(), Some(Line::Return(_)));
            if fun.result.is_some() && !ends {
                return None;
            }
            funs.push(Some(Fun {
                lines,
                ..fun.clone()
            }));
        }
        let lines = without(&self.lines, cut, &mut at, &mut Vec::new());
        let program = Program { funs, lines };
        let text = enrang(&program);
        let called = gone.is_some_and(|f| text.contains(&format!("f{f}(")));
        (!called).then_some(program)
    }
}

impl Shrink for Program {
    fn candidates(&self) -> Box<dyn Iterator<Item = Self> + '_> {
        let n = self.len();
        let funs = (0..self.funs.len()).map(|f| self.cut(&[], Some(f)));
        let halves = (1..3).flat_map(move |k| {
            let size = (n >> k).max(1);
            (0..n / size).map(move |i| (i * size..(i + 1) * size).collect::<Vec<_>>())
        });
        let cuts = halves.chain((0..n).rev().map(|i| vec![i]));
        let fewer = funs.chain(cuts.map(|cut| self.cut(&cut, None)));
        Box::new(fewer.flatten().filter(move |p| p.len() < n))
    }
}

/// What a compiler makes of a program: its errors, or what the program prints.
type Verdict = Result<String, String>;

struct Rustc {
    path: PathBuf,
    dir: TempDir,
}

impl Rustc {
    fn compile(&self, text: &str, args: &[&str]) -> Vec<(usize, String)> {
        self.dir.write("twins.rs", text);
        let mut command = Command::new(&self.path);
        // Up to 2018 a closure captures each variable whole, as an arrow does.
        command.args(["--edition", "2018", "--error-format", "short", "twins.rs"]);
        let output = command.args(args).current_dir(self.dir.path()).output();
        let output = output.expect("rustc runs");
        let report = String::from_utf8_lossy(&output.stderr);
        let mut errors = Vec::new();
        for line in report.lines().filter(|line| line.contains(": error")) {
            let at = line.split(':').nth(1).and_then(|at| at.parse().ok());
            // Only the borrow checker may refuse a twin.
            let borrow = [
                "E0381", "E0382", "E0499", "E0502", "E0503", "E0505", "E0506",
            ];
            let known = borrow.iter().chain(&[
                "E0500",
                "E0501",
                "E0515",
                "E0521",
                "E0524",
                "E0597",
                "E0621",
                "E0713",
                "E0716",
                "lifetime may not live long enough",
            ]);
            assert!(
                known.into_iter().any(|code| line.contains(code)),
                "{line}\n{}",
                text.lines().nth(at.unwrap_or(1) - 1).unwrap_or(text)
            );
            errors.push((at.expect("a line"), line.to_owned()));
        }
        assert_eq!(output.status.success(), errors.is_empty(), "{report}");
        errors
    }

    /// What `rustc` makes of each of the function bodies.
    fn judge(&self, bodies: &[&str]) -> Vec<Verdict> {
        let mut text = RUST_PRELUDE.to_owned();
        let mut starts = Vec::new();
        for (i, body) in bodies.iter().enumerate() {
            starts.push(text.lines().count());
            let _ = write!(text, "fn p{i}() {{\n{body}}}\n");
        }
        let mut verdicts: Vec<Verdict> = vec![Ok(String::new()); bodies.len()];
        let refused = self.compile(&text, &["--crate-type", "lib", "--emit", "metadata"]);
        for (line, error) in refused {
            let of = starts.partition_point(|start| *start < line) - 1;
            match &mut verdicts[of] {
                Err(errors) => *errors += &format!("\n{error}"),
                verdict => *verdict = Err(error),
            }
        }
        let mut text = RUST_PRELUDE.to_owned();
        let mut main = String::new();
        for (i, body) in bodies
            .iter()
            .enumerate()
            .filter(|(i, _)| verdicts[*i].is_ok())
        {
            let _ = write!(text, "fn p{i}() {{\n{body}}}\n");
            let _ = writeln!(main, "println!(\"== {i}\"); p{i}();");
        }
        let _ = write!(text, "fn main() {{\n{main}}}\n");
        self.compile(&text, &["-o", "twins"]);
        let run = Command::new(self.dir.join("twins")).output();
        let run = run.expect("the twins run");
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
        for part in String::from_utf8_lossy(&run.stdout).split("== ").skip(1) {
            let (i, printed) = part.split_once('\n').expect("a number");
            verdicts[i.parse::<usize>().expect("a number")] = Ok(printed.to_owned());
        }
        verdicts
    }
}

/// What Enrang makes of the program, on the VM with the borrow oracle on.
fn ours(program: &Program) -> Verdict {
    let host = Host::memory("main.en".to_owned(), enrang(program));
    match judge(&host, &["vm64"], false) {
        Ok(Some(Judged::Ran(ended))) if ended.how == "exit 0" => Ok(ended.stdout),
        Ok(Some(Judged::Rejected(report))) => Err(report),
        other => panic!("{other:?}\n{}", host.text),
    }
}

/// How the two differ, if they do.
fn differs(ours: &Verdict, theirs: &Verdict, unsure: bool) -> Option<&'static str> {
    match (ours, theirs) {
        (Ok(a), Ok(b)) if a != b => Some("they print different things"),
        (Ok(_), Err(_)) if !unsure => Some("only `rustc` refuses it"),
        (Err(_), Ok(_)) => Some("only Enrang refuses it"),
        _ => None,
    }
}

fn batch(rustc: &Path, name: &str) {
    let mut rng = rng_for(name);
    let rustc = Rustc {
        path: rustc.to_owned(),
        dir: TempDir::new("twins"),
    };
    let programs: Vec<Program> = (0..BATCH)
        .map(|_| {
            let mut gen_ = Gen {
                rng: &mut rng,
                vars: Vec::new(),
                ids: 0,
                loops: 0,
                funs: Vec::new(),
                returns: None,
            };
            gen_.program()
        })
        .collect();
    let twins: Vec<(String, bool)> = programs.iter().map(rust).collect();
    let bodies: Vec<&str> = twins.iter().map(|(text, _)| text.as_str()).collect();
    let theirs = rustc.judge(&bodies);
    let (mut both, mut excused) = (0, 0);
    let mut wrong = Vec::new();
    for ((program, (_, unsure)), theirs) in programs.into_iter().zip(&twins).zip(&theirs) {
        let ours_ = ours(&program);
        both += usize::from(ours_.is_ok() && theirs.is_ok());
        excused += usize::from(*unsure && ours_.is_ok() && theirs.is_err());
        let Some(how) = differs(&ours_, theirs, *unsure) else {
            continue;
        };
        let program = shrink_within(program, SHRINK_LIMIT, |p| {
            let (twin, unsure) = rust(p);
            differs(&ours(p), &rustc.judge(&[&twin])[0], unsure) == Some(how)
        });
        let (twin, _) = rust(&program);
        let own = enrang(&program).replace(PRELUDE, "");
        let text = |v: Verdict| v.unwrap_or_else(|errors| errors);
        wrong.push(format!(
            "{how}:\n{own}\n{twin}\nEnrang:\n{}\nrustc:\n{}",
            text(ours(&program)),
            text(rustc.judge(&[&twin]).remove(0)),
        ));
    }
    if std::env::var_os("GENOWN_STATS").is_some() {
        println!("{name}: {both} of {BATCH} accepted by both, {excused} by Enrang alone");
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n----\n"));
    assert!(both > BATCH / 5, "only {both} are accepted by both");
}

pub fn register(h: &mut Harness) {
    let cases = scaled(3);
    let set = std::env::var_os("RUSTC_TWINS").is_some_and(|value| !value.is_empty());
    let Some(rustc) = tool("rustc").filter(|_| set) else {
        let why = if set {
            "not found"
        } else {
            "RUSTC_TWINS is unset"
        };
        return skip_oracle("rustc", cases, why);
    };
    for i in 0..cases {
        let name = format!("twins/{i}");
        let rustc = rustc.path().to_owned();
        h.case(name.clone(), move || batch(&rustc, &name));
    }
}
