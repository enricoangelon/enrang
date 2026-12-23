//! TESTING 14's `GenSlice` and `GenAlloc` (M4 plan 4G): one program for each, compiled
//! once a case, reads what to do line by line, and a model written here says what it
//! must print. The borrow oracle is on, and nothing may fault or leak.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

use enrang_driver::vm::{Io, Limits, PreparedProgram, RunUntil, Vm, VmConfig, VmEvent, prepare};
use enrang_driver::{Root, Session, build, check};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, Rng, Shrink, TempDir, Xoshiro256, rng_for, scaled, shrink_within};

use crate::soundness::LAYOUTS;

/// Lines a run of a program is given.
const LINES: usize = 150;
const SHRINK_LIMIT: usize = 2_000;

fn compiled(text: &str, layout: &str) -> Arc<PreparedProgram> {
    let dir = TempDir::new("gen_lib");
    dir.write("main.en", text);
    let target = Arc::new(resolve(layout, &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let made = check(&mut session, dir.path(), Path::new("main.en"), target)
        .and_then(|checked| build(&mut session, &checked, Root::Start(checked.program.entry)));
    prepare(&made.unwrap_or_else(|e| panic!("{e:?}\n{}", session.render(&Default::default()))))
}

/// How the program ends when it reads `input`, and what it has printed by then.
fn run(program: &Arc<PreparedProgram>, input: &str) -> (String, String) {
    let config = VmConfig {
        io: Io::Captured {
            stdin: input.as_bytes().to_vec(),
        },
        oracle: true,
        limits: Limits {
            fuel: Some(200_000_000),
            ..Limits::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(Arc::clone(program), config);
    let how = match vm.run(RunUntil::Exit) {
        VmEvent::Exited(0) if vm.leaks().is_empty() => "the end".to_owned(),
        VmEvent::Exited(status) => format!("exit {status}, or a leak"),
        VmEvent::Panicked(p) => format!("panic: {}", p.message),
        VmEvent::Fault(f) => format!("fault: {}, {:?}", f.fault.kind.name(), f.fault),
        VmEvent::OutOfFuel | VmEvent::Paused => "out of fuel".to_owned(),
    };
    (
        how,
        String::from_utf8_lossy(&vm.output().stdout).into_owned(),
    )
}

fn word(layout: &str) -> u64 {
    match layout {
        "vm64" => 8,
        _ => 4,
    }
}

fn isize_max(layout: &str) -> i64 {
    match layout {
        "vm64" => i64::MAX,
        _ => i32::MAX.into(),
    }
}

// ---- GenSlice ----------------------------------------------------------------

/// A line has what to slice, how much of it there is or its text, the two indexes, of
/// which the second may be missing, and those of the view that is sliced, if one is.
const SLICES: &str = r#"
import { stdin } from "os";

let line = stdin.readLine();
while (line != null) {
  const w = line.split(" ");
  const to: isize | null = w[3] == "-" ? null : num(&w[3]);
  run(&w[0], &w[1], num(&w[2]), to, num(&w[4]), num(&w[5]));
  line = stdin.readLine();
}

private function num(s: &string): isize { return s.parseInt()! as isize; }

private function run(what: &string, of: &string, a: isize, b: isize | null, c: isize, d: isize): void {
  match (what) {
    "array" => { console.log(sliced(&numbers(of), a, b)); },
    "view" => { console.log(viewed(numbers(of).slice(c, d), a, b)); },
    "fixed" => {
      const five: i64[5] = [0, 1, 2, 3, 4];
      console.log(viewed(&five, a, b));
    },
    "units" => {
      let units: Unit[] = [];
      for (let i: i64 = 0; i < num(of); i++) { units.push(new Unit()); }
      console.log(b == null ? units.slice(a).length() : units.slice(a, b).length());
    },
    "split" => {
      const xs = numbers(of);
      const [lo, hi] = xs.splitAt(a);
      console.log(lo, hi);
    },
    "text" => { const s = cut(of, a, b); console.log(s.length(), s); },
    "part" => { const s = cut(of.slice(c, d), a, b); console.log(s.length(), s); },
    default => {
      const [lo, hi] = of.splitAt(a);
      console.log(lo.length(), hi.length(), lo, hi);
    },
  }
}

private function numbers(n: &string): i64[] {
  let xs: i64[] = [];
  for (let i: i64 = 0; i < num(n); i++) { xs.push(i); }
  return xs;
}

private function sliced(xs: &i64[], a: isize, b: isize | null): &Slice<i64> {
  return b == null ? xs.slice(a) : xs.slice(a, b);
}

private function viewed(xs: &Slice<i64>, a: isize, b: isize | null): &Slice<i64> {
  return b == null ? xs.slice(a) : xs.slice(a, b);
}

private function cut(s: &string, a: isize, b: isize | null): &string {
  return b == null ? s.slice(a) : s.slice(a, b);
}

private final class Unit {}
"#;

#[derive(Clone, Copy, Debug)]
enum What {
    Array,
    View,
    Fixed,
    Units,
    Split,
    Text,
    Part,
    Cut,
}

#[derive(Clone, Debug)]
struct SliceLine {
    what: What,
    n: usize,
    text: String,
    at: (i64, Option<i64>),
    of: (i64, i64),
}

/// An index near what decides something about `n` elements.
fn index(rng: &mut Xoshiro256, n: usize, max: i64) -> i64 {
    let n = i64::try_from(n).expect("few");
    match rng.below(12) {
        0 => 0,
        1 => n,
        2 => n + 1,
        3 => -n,
        4 => -n - 1,
        5 => [-max - 1, -max][rng.below(2) as usize],
        6 => max - rng.below(2) as i64,
        _ => rng.below(2 * n as u64 + 5) as i64 - n - 2,
    }
}

fn slice_line(rng: &mut Xoshiro256, max: i64) -> SliceLine {
    use What::{Array, Cut, Fixed, Part, Split, Text, Units, View};
    let what = [Array, View, Fixed, Units, Split, Text, Part, Cut][rng.below(8) as usize];
    let count = rng.below(7) as usize;
    let text: String = (0..count)
        .map(|_| ['a', 'z', 'è', 'ß', '€', '한', '😀'][rng.below(7) as usize])
        .collect();
    let n = match what {
        Fixed => 5,
        Text | Part | Cut => text.len(),
        _ => count,
    };
    let of = (index(rng, n, max), index(rng, n, max));
    let to = index(rng, n, max);
    SliceLine {
        what,
        n,
        text,
        at: (index(rng, n, max), (rng.below(4) > 0).then_some(to)),
        of,
    }
}

/// ECMAScript's rule for `slice` of `n` elements.
fn ecma(n: usize, a: i64, b: Option<i64>) -> Range<usize> {
    let at = |i: i64| {
        let from_end = if i < 0 { n as i128 } else { 0 };
        (i128::from(i) + from_end).clamp(0, n as i128) as usize
    };
    let (start, end) = (at(a), b.map_or(n, at));
    start..end.max(start)
}

/// The same for the bytes of `s`, where an index inside a character is its start's.
fn ecma_text(s: &str, a: i64, b: Option<i64>) -> &str {
    let start_of = |i: usize| (0..=i).rev().find(|&i| s.is_char_boundary(i)).expect("0");
    let start = start_of(ecma(s.len(), a, None).start);
    let end = b.map_or(s.len(), |b| start_of(ecma(s.len(), 0, Some(b)).end));
    &s[start..end.max(start)]
}

impl SliceLine {
    fn input(&self) -> String {
        let (what, of) = match self.what {
            What::Array => ("array", self.n.to_string()),
            What::View => ("view", self.n.to_string()),
            What::Fixed => ("fixed", self.n.to_string()),
            What::Units => ("units", self.n.to_string()),
            What::Split => ("split", self.n.to_string()),
            What::Text => ("text", self.text.clone()),
            What::Part => ("part", self.text.clone()),
            What::Cut => ("cut", self.text.clone()),
        };
        let to = self.at.1.map_or("-".to_owned(), |b| b.to_string());
        format!(
            "{what} {of} {} {to} {} {}\n",
            self.at.0, self.of.0, self.of.1
        )
    }

    /// What the program must print for it.
    fn output(&self) -> String {
        let (n, (a, b), (c, d)) = (self.n, self.at, self.of);
        let list = |r: Range<usize>| format!("{:?}", r.collect::<Vec<usize>>());
        let sized = |s: &str| format!("{} {s}", s.len());
        let line = match self.what {
            What::Array | What::Fixed => list(ecma(n, a, b)),
            What::View => {
                let of = ecma(n, c, Some(d));
                let part = ecma(of.len(), a, b);
                list(of.start + part.start..of.start + part.end)
            }
            What::Units => ecma(n, a, b).len().to_string(),
            What::Split => {
                let at = ecma(n, a, None).start;
                format!("{} {}", list(0..at), list(at..n))
            }
            What::Text => sized(ecma_text(&self.text, a, b)),
            What::Part => sized(ecma_text(ecma_text(&self.text, c, Some(d)), a, b)),
            What::Cut => {
                let hi = ecma_text(&self.text, a, None);
                let lo = &self.text[..self.text.len() - hi.len()];
                format!("{} {} {lo} {hi}", lo.len(), hi.len())
            }
        };
        line + "\n"
    }
}

fn slices(name: &str, layout: &str) {
    let program = compiled(SLICES, layout);
    let mut rng = rng_for(name);
    let lines: Vec<SliceLine> = (0..LINES)
        .map(|_| slice_line(&mut rng, isize_max(layout)))
        .collect();
    let input: String = lines.iter().map(SliceLine::input).collect();
    let (how, printed) = run(&program, &input);
    let mut printed = printed.split_inclusive('\n');
    for line in &lines {
        let got = printed.next().unwrap_or(&how);
        assert_eq!(got, line.output(), "of {}", line.input());
    }
    assert_eq!(how, "the end");
}

// ---- GenAlloc ----------------------------------------------------------------

/// `region <start> <bytes>` gives the heap a part of a buffer, `alloc <size> <align>`
/// prints where the block starts, or -1, and fills it, and `free <n>` gives the `n`th
/// block back, once its bytes are seen to be as they were. The first line printed is
/// where the buffer is, as far as an alignment asks.
const HEAP: &str = r#"
import { stdin } from "os";

let buffer: u64[] = [];
buffer.reserve(2048);
let blocks: Block[] = [];
let line = stdin.readLine();
unsafe {
  const base = buffer.asPtr() as usize;
  console.log(base & 4095);
  while (line != null) {
    const w = line.split(" ");
    const n = num(&w[1]);
    if (w[0] == "region") {
      heap.addRegion(base + n, num(&w[2]));
    } else if (w[0] == "alloc") {
      const p = heap.alloc(n, num(&w[2]));
      console.log(p.isNull() ? -1 : (p as usize - base) as i64);
      const mark = blocks.length() as u8;
      if (!p.isNull()) { mem.set(p, mark, n); }
      blocks.push(new Block { at: p, size: n, align: num(&w[2]), mark: mark });
    } else {
      const block = &blocks[n as isize];
      for (let i: isize = 0; i < block.size as isize; i++) {
        if (*block.at.add(i) != block.mark) { console.log("changed", n, i); }
      }
      heap.dealloc(block.at, block.size, block.align);
    }
    line = stdin.readLine();
  }
}

private unsafe let heap: FreeListHeap;

private function num(s: &string): usize { return s.parseInt()!.wrap<usize>(); }

private final class Block {
  public at: *u8;
  public size: usize;
  public align: usize;
  public mark: u8;
}
"#;

const BUFFER: u64 = 2048 * 8;

#[derive(Clone, Copy, Debug)]
enum Op {
    Region { start: u64, bytes: u64 },
    Alloc { size: i64, align: u64 },
    Free(usize),
}

/// The free and the used blocks of a heap, each a start and a length with its header.
struct Model {
    word: u64,
    base: u64,
    max: u64,
    free: BTreeMap<u64, u64>,
    used: BTreeMap<u64, u64>,
}

impl Model {
    fn add(&mut self, start: u64, bytes: u64) {
        let header = 2 * self.word;
        let from = (self.base + start).next_multiple_of(header);
        let end = (self.base + start + bytes) / header * header;
        // A header in use ends the region.
        if end >= from + 6 * self.word {
            self.free.insert(from, end - from - header);
        }
    }

    fn alloc(&mut self, size: u64, align: u64) -> Option<u64> {
        let (header, least) = (2 * self.word, 4 * self.word);
        if size > self.max - header - least - align {
            return None;
        }
        let need = size.next_multiple_of(header).max(header) + header;
        // The first place, by address, where the block fits with its payload aligned
        // and what is left before it, if anything, a block of its own.
        let place = |at: u64, len: u64| {
            let places = (at..=(at + len).checked_sub(need)?).step_by(self.word as usize);
            let fits = |s: &u64| {
                (s + header).is_multiple_of(align.max(header)) && (*s == at || s - at >= least)
            };
            places.into_iter().find(fits)
        };
        let (at, len, start) =
            (self.free.iter()).find_map(|(&at, &len)| Some((at, len, place(at, len)?)))?;
        self.free.remove(&at);
        if start > at {
            self.free.insert(at, start - at);
        }
        let rest = at + len - start - need;
        let take = if rest >= least { need } else { need + rest };
        if take == need && rest > 0 {
            self.free.insert(start + need, rest);
        }
        self.used.insert(start, take);
        Some(start + header - self.base)
    }

    fn dealloc(&mut self, at: u64) {
        let at = at + self.base - 2 * self.word;
        let (mut start, mut len) = (at, self.used.remove(&at).expect("in use"));
        if let Some(after) = self.free.remove(&(start + len)) {
            len += after;
        }
        if let Some((&before, &size)) = self.free.range(..start).next_back()
            && before + size == start
        {
            (start, len) = (before, size + len);
        }
        self.free.insert(start, len);
    }
}

/// Up to three regions, then blocks taken and given back, all of them at the end, and
/// then the whole of each region's room.
fn heap_ops(rng: &mut Xoshiro256, layout: &str) -> Vec<Op> {
    let word = word(layout);
    let mut ops = Vec::new();
    let mut start = rng.below(40);
    for _ in 0..rng.below(3) + 1 {
        let bytes = [rng.below(12 * word), rng.below(BUFFER / 4)][rng.below(4).min(1) as usize];
        ops.push(Op::Region { start, bytes });
        start += bytes + rng.below(2) * rng.below(100);
    }
    let mut live = Vec::new();
    let mut made = 0;
    let largest = [40, 400, 4_000][rng.below(3) as usize];
    for _ in 0..LINES {
        if !live.is_empty() && rng.below(5) < 2 {
            let at = rng.below(live.len() as u64) as usize;
            ops.push(Op::Free(live.swap_remove(at)));
            continue;
        }
        let align = 1 << rng.below(8);
        let max = isize_max(layout);
        let size = match rng.below(20) {
            0 => 0,
            1 => max - rng.below(10 * word + align) as i64,
            2 => [max, -1, -max - 1][rng.below(3) as usize],
            3..=8 => (rng.below(12) * word) as i64,
            _ => rng.below(largest) as i64,
        };
        ops.push(Op::Alloc { size, align });
        live.push(made);
        made += 1;
    }
    while !live.is_empty() {
        let at = rng.below(live.len() as u64) as usize;
        ops.push(Op::Free(live.swap_remove(at)));
    }
    ops.push(Op::Alloc {
        size: rng.below(BUFFER / 4) as i64,
        align: 1,
    });
    ops
}

/// The program's input for `ops`, less every `free` of a block that was not made, and
/// what it must print when the buffer is at `base`.
fn heap_run(ops: &[Op], layout: &str, base: u64) -> (String, String) {
    let mut model = Model {
        word: word(layout),
        base,
        max: isize_max(layout) as u64,
        free: BTreeMap::new(),
        used: BTreeMap::new(),
    };
    let (mut input, mut output) = (String::new(), format!("{base}\n"));
    let mut blocks: Vec<Option<u64>> = Vec::new();
    for op in ops {
        match *op {
            Op::Region { start, bytes } => {
                let _ = writeln!(input, "region {start} {bytes}");
                model.add(start, bytes);
            }
            Op::Alloc { size, align } => {
                let _ = writeln!(input, "alloc {size} {align}");
                let wide = match layout {
                    "vm64" => size as u64,
                    _ => (size as u32).into(),
                };
                let at = model.alloc(wide, align);
                let _ = writeln!(output, "{}", at.map_or(-1, |at| at as i64));
                blocks.push(at);
            }
            Op::Free(n) => {
                let Some(at) = blocks.get_mut(n).and_then(Option::take) else {
                    continue;
                };
                let _ = writeln!(input, "free {n}");
                model.dealloc(at);
            }
        }
    }
    (input, output)
}

impl Shrink for Op {
    fn candidates(&self) -> Box<dyn Iterator<Item = Op> + '_> {
        match *self {
            Op::Region { start, bytes } => Box::new(
                (bytes.candidates().collect::<Vec<_>>().into_iter())
                    .map(move |bytes| Op::Region { start, bytes }),
            ),
            Op::Alloc { size, align } => Box::new(
                (size.candidates().collect::<Vec<_>>().into_iter())
                    .map(move |size| Op::Alloc { size, align })
                    .chain((align > 1).then_some(Op::Alloc { size, align: 1 })),
            ),
            Op::Free(_) => Box::new(std::iter::empty()),
        }
    }
}

fn heap(name: &str, layout: &str) {
    let program = compiled(HEAP, layout);
    let (_, base) = run(&program, "");
    let base = base.trim().parse().expect("a number");
    let mut rng = rng_for(name);
    let wrong = |ops: &Vec<Op>| {
        let (input, output) = heap_run(ops, layout, base);
        let (how, printed) = run(&program, &input);
        (how != "the end" || printed != output)
            .then(|| format!("{input}\n{how}\n{printed}\nand not\n{output}"))
    };
    for _ in 0..4 {
        let ops = heap_ops(&mut rng, layout);
        if wrong(&ops).is_some() {
            let least = shrink_within(ops, SHRINK_LIMIT, |ops| wrong(ops).is_some());
            panic!("{}", wrong(&least).expect("still"));
        }
    }
}

/// `<elements it has> <elements more>` of one type: the room an array makes is
/// `isize.MAX` bytes at most, and past that the panic is not the one of a full memory.
const CAPACITY: &str = r#"
import { stdin } from "os";

const w = stdin.readLine()!.split(" ");
const more = w[1].parseInt()! as isize;
let xs: ELEMENT[] = [];
for (let i: i64 = 0; i < w[0].parseInt()!; i++) { xs.push(VALUE); }
xs.reserve(more);
console.log(xs.length(), xs.capacity() >= xs.length() + more);

private final class Three {
  public a: u32 = 0;
  public b: u32 = 0;
  public c: u32 = 0;
}

private final class Unit {}
"#;

fn capacity(element: &str, value: &str, size: &dyn Fn(u64) -> u64, layout: &str) {
    let text = CAPACITY.replace("ELEMENT", element).replace("VALUE", value);
    let program = compiled(&text, layout);
    let max = isize_max(layout) as u64;
    // Elements of no size take no memory, so only their count is limited.
    let most = max.checked_div(size(word(layout))).unwrap_or(max);
    for len in [0, 1, 5] {
        let at = most - len;
        for more in [0, 1, 8, at - 1, at, at + 1, max] {
            if more > max {
                continue;
            }
            let (how, printed) = run(&program, &format!("{len} {more}\n"));
            let bytes = u128::from(len + more) * u128::from(size(word(layout)));
            let expected = if len + more > most {
                ("panic: capacity overflow", String::new())
            } else if bytes > 1 << 30 {
                ("panic: out of memory", String::new())
            } else {
                ("the end", format!("{len} true\n"))
            };
            assert_eq!((how.as_str(), printed), expected, "{len} and {more} more");
        }
    }
}

type Element = (&'static str, &'static str, fn(u64) -> u64);

const ELEMENTS: [Element; 6] = [
    ("u8", "1", |_| 1),
    ("u16", "1", |_| 2),
    ("Three", "new Three()", |_| 12),
    ("i64", "1", |_| 8),
    ("string", "\"a\"", |word| 3 * word),
    ("Unit", "new Unit()", |_| 0),
];

pub fn register(h: &mut Harness) {
    for (element, value, size) in ELEMENTS {
        for &layout in LAYOUTS {
            let name = format!("capacity/{layout}/{element}");
            h.case(name, move || capacity(element, value, &size, layout));
        }
    }
    for &layout in LAYOUTS {
        for i in 0..scaled(4) {
            let name = format!("slices/{layout}/{i}");
            h.case(name.clone(), move || slices(&name, layout));
            let name = format!("heap/{layout}/{i}");
            h.case(name.clone(), move || heap(&name, layout));
        }
    }
}
