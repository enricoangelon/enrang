//! `--oracle` (M4 plan c.7; D:132): a Stacked-Borrows-lite. Each borrow has a tag,
//! which its pointer carries, and each byte of an allocation keeps the stack of the
//! borrows that may still be used on it, so a use of one that a later access ended is
//! an *aliasing* fault: a program the borrow checker should have refused.
//!
//! An access is made through the last pointer it follows. One that follows none is the
//! owner's own ([`BASE`]); a word with no tag, a raw pointer or the address a `T[]`, a
//! `string` or a `Box` keeps, proves nothing ([`RAW`]).
//!
//! Where nothing says whether a borrow will be written through, it is *reserved*: a
//! shared one until its first write, and exclusive from there. A raw pointer keeps the
//! number of the borrow it was taken from, for a write through it is the first of each
//! reserved borrow that one was made from.

use std::collections::BTreeMap;

use enrang_base::Span;

use crate::code::Tag;
use crate::faults::{Fault, FaultKind};
use crate::memory::{Access, Memory, Ptr};

/// No borrow: a raw pointer, or the address in a `T[]`, a `string` or a `Box`.
pub const RAW: u32 = 0;
/// The owner's own access to a local.
pub const BASE: u32 = 1 << 2;
/// An atomic's own access, which ends no borrow.
const ATOMIC: u32 = 2 << 2;
fn is_raw(tag: u32) -> bool {
    tag & 3 == 0 && tag != BASE && tag != ATOMIC
}

/// The first tag of a borrow. A tag's two low bits say what kind of borrow it is.
const FIRST: u32 = 3;

const SHARED: u32 = 1;
const UNIQUE: u32 = 2;
const RESERVED: u32 = 3;

/// How many borrows a byte remembers: a loop that borrows an element through a raw
/// address each turn ends none of them. Past it, the oldest are forgotten, and a use
/// of one is then let through.
const KEPT: usize = 64;

/// A borrow on a byte's stack: its tag, with the kind it has there now, since a
/// reserved borrow is exclusive from its first write.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Item {
    tag: u32,
    kind: u32,
}

/// The borrows of a run of bytes, innermost last.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Stack {
    items: Vec<Item>,
    /// Some were forgotten.
    lossy: bool,
}

/// The borrows of one allocation's bytes: each run's stack, by its first byte.
#[derive(Clone, Debug)]
pub struct Stacks {
    runs: BTreeMap<u64, Stack>,
}

impl Stacks {
    fn new() -> Stacks {
        let owner = Item {
            tag: BASE,
            kind: UNIQUE,
        };
        let stack = Stack {
            items: vec![owner],
            lossy: false,
        };
        Stacks {
            runs: BTreeMap::from([(0, stack)]),
        }
    }

    /// Makes `at` the first byte of a run.
    fn split(&mut self, at: u64) {
        let (&start, stack) = self.runs.range(..=at).next_back().expect("a run from 0");
        if start != at {
            let stack = stack.clone();
            self.runs.insert(at, stack);
        }
    }

    /// The stacks of `n` bytes from `at`, and no others'.
    fn over(&mut self, at: u64, n: u64) -> impl Iterator<Item = &mut Stack> {
        self.split(at);
        self.split(at + n);
        self.runs.range_mut(at..at + n).map(|run| run.1)
    }

    fn holds(&mut self, at: u64, n: u64, tag: u32) -> bool {
        self.over(at, n)
            .all(|s| s.items.iter().any(|item| item.tag == tag))
    }
}

/// How many bytes a new borrow is of.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Extent {
    Bytes(u64),
    /// An object that may be of a class extending the one named: as many as its
    /// method table says, `0` when it has none yet.
    Object(u64),
    /// This many for each element the pointer's second word counts.
    Each(u64),
    /// A string's descriptor when the second word is all ones, else a part's bytes,
    /// which it counts.
    Text,
    /// An interface's object, whose size nothing here knows: the borrow is its
    /// parent's.
    Unknown,
}

/// Where a borrow was made, from which other one ([`RAW`] for none), and where it ended.
#[derive(Copy, Clone, Debug)]
struct Made {
    at: Span,
    from: u32,
    ended: Span,
}

/// The borrows made so far.
#[derive(Clone, Debug)]
pub struct Borrows {
    /// Whether the oracle runs.
    pub on: bool,
    /// The user's code that runs now.
    pub now: Span,
    made: Vec<Made>,
}

impl Default for Borrows {
    fn default() -> Borrows {
        Borrows {
            on: false,
            now: Span::DUMMY,
            made: Vec::new(),
        }
    }
}

impl Borrows {
    fn new_tag(&mut self, kind: u32, from: u32) -> u32 {
        self.made.push(Made {
            at: self.now,
            from,
            ended: Span::DUMMY,
        });
        ((self.made.len() as u32 - 1 + FIRST) << 2) | kind
    }

    /// `None` for a tag that is no borrow's.
    fn of(&self, tag: u32) -> Option<usize> {
        (tag >> 2).checked_sub(FIRST).map(|i| i as usize)
    }

    fn end(&mut self, tag: u32) {
        if let Some(i) = self.of(tag) {
            self.made[i].ended = self.now;
        }
    }

    /// A write through the borrow `tag`, or through a raw pointer taken from it: each
    /// reserved borrow it was made from is exclusive now, and each other that is not
    /// exclusive ends.
    fn activate(&mut self, items: &mut Vec<Item>, tag: u32) {
        let mut from = self.of(tag);
        for item in items.iter_mut().rev() {
            // A borrow is made after those it was made from.
            while from > self.of(item.tag) {
                from = from.and_then(|i| self.of(self.made[i].from));
            }
            if from.is_some() && from == self.of(item.tag) && item.kind == RESERVED {
                item.kind = UNIQUE;
            }
        }
        self.end_unless(items, |item| item.kind == UNIQUE);
    }

    /// Ends the borrows of `items` that `stays` doesn't keep.
    fn end_unless(&mut self, items: &mut Vec<Item>, mut stays: impl FnMut(&Item) -> bool) {
        items.retain(|item| {
            let stays = stays(item);
            if !stays {
                self.end(item.tag);
            }
            stays
        });
    }
}

impl Ptr {
    fn tagged(self, tag: u32) -> Ptr {
        let mut p = self;
        p.prov.tag = tag;
        p
    }

    /// The address as a raw pointer has it.
    pub fn untagged(self) -> Ptr {
        let tag = self.prov.tag;
        self.tagged(match tag {
            BASE | ATOMIC => RAW,
            _ => tag & !3,
        })
    }

    /// For an atomic's own accesses, which may change bytes under a shared borrow.
    pub fn atomic(self) -> Ptr {
        self.tagged(ATOMIC)
    }

    /// Whether it is an exclusive borrow, a reserved one included.
    pub fn is_exclusive(self) -> bool {
        matches!(self.prov.tag & 3, UNIQUE | RESERVED)
    }

    /// The borrow of the same kind on other bytes, `None` for a pointer that is none.
    pub fn borrow_kind(self) -> Option<Tag> {
        match self.prov.tag & 3 {
            SHARED => Some(Tag::Shared),
            UNIQUE => Some(Tag::Unique),
            RESERVED => Some(Tag::Reserved),
            _ => None,
        }
    }
}

impl Memory {
    /// An access of `n` bytes through `p`, at `at` in allocation `index`.
    pub fn touch(
        &mut self,
        index: usize,
        at: u64,
        n: u64,
        p: Ptr,
        how: Access,
    ) -> Result<(), Fault> {
        let tag = p.prov.tag;
        let raw = is_raw(tag);
        if n == 0 || tag == ATOMIC || (raw && how == Access::Read) {
            return Ok(());
        }
        let Some(mut stacks) = self.take_stacks(index) else {
            return Ok(());
        };
        let mut wrong = None;
        for stack in stacks.over(at, n) {
            if raw {
                self.borrows.activate(&mut stack.items, tag);
                continue;
            }
            let Some(k) = stack.items.iter().rposition(|item| item.tag == tag) else {
                if stack.lossy {
                    continue;
                }
                wrong = Some("whose borrow has ended");
                break;
            };
            if how == Access::Read {
                let mut i = 0;
                self.borrows.end_unless(&mut stack.items, |item| {
                    i += 1;
                    i - 1 <= k || item.kind != UNIQUE
                });
                continue;
            }
            if stack.items[k].kind == SHARED {
                wrong = Some("that is shared");
                break;
            }
            for item in stack.items.drain(k + 1..) {
                self.borrows.end(item.tag);
            }
            if stack.items[k].kind == RESERVED {
                self.borrows.activate(&mut stack.items, tag);
            }
        }
        self.put_stacks(index, stacks);
        match wrong {
            None => Ok(()),
            Some(why) => Err(self.aliasing(p, n, how, why)),
        }
    }

    fn aliasing(&self, p: Ptr, n: u64, how: Access, why: &str) -> Fault {
        let what = match how {
            Access::Read => "read",
            Access::Write => "write",
        };
        let text = format!(
            "{what} of {n} bytes at {:#x} through a reference {why}",
            p.addr
        );
        let mut fault = Fault::new(FaultKind::Aliasing, text);
        if let Some(i) = self.borrows.of(p.prov.tag) {
            fault.borrowed = Some(self.borrows.made[i].at);
            fault.ended = Some(self.borrows.made[i].ended);
        }
        fault
    }

    /// A pointer to the same bytes under a new borrow of `kind`, an access through the
    /// borrow it is made from.
    pub fn borrow(&mut self, p: Ptr, extent: Extent, count: u64, kind: Tag) -> Result<Ptr, Fault> {
        let Some(n) = self.borrowed_bytes(p, extent, count) else {
            return Ok(p);
        };
        let kind = match kind {
            Tag::None => return Ok(p.untagged()),
            Tag::Shared => SHARED,
            Tag::Unique => UNIQUE,
            Tag::Reserved => RESERVED,
        };
        // A pointer to nowhere faults when it is used.
        let Ok((index, at)) = self.check(p, n, 1, Access::Read) else {
            return Ok(p);
        };
        if n == 0 {
            return Ok(p);
        }
        let how = match kind {
            UNIQUE => Access::Write,
            _ => Access::Read,
        };
        let mut stacks = self.take_stacks(index).unwrap_or_else(|| {
            // The owner's: a heap block's or a static's has only raw accesses.
            Box::new(Stacks::new())
        });
        // The access of the borrow, on stacks that exist.
        stacks.split(at);
        self.put_stacks(index, stacks);
        self.touch(index, at, n, p, how)?;
        let tag = self.borrows.new_tag(kind, p.prov.tag);
        let mut stacks = self.take_stacks(index).expect("made above");
        for stack in stacks.over(at, n) {
            if stack.items.len() >= KEPT {
                stack.items.drain(1..KEPT / 2);
                stack.lossy = true;
            }
            stack.items.push(Item { tag, kind });
        }
        self.put_stacks(index, stacks);
        Ok(p.tagged(tag))
    }

    /// The borrow a writable result is, taken from the argument of `from` it came from
    /// (D:132): the callee proved it no exclusive one, so its own may be shared. Nothing
    /// says whether it will be written through, so its first write does. When no
    /// argument is a borrow of these bytes, as when they are in the heap, an exclusive
    /// one among them still lets it be written.
    pub fn reborrow_result(
        &mut self,
        p: Ptr,
        extent: Extent,
        count: u64,
        from: &[Ptr],
    ) -> Result<Ptr, Fault> {
        let Some(n) = self.borrowed_bytes(p, extent, count) else {
            return Ok(p);
        };
        let (exclusive, shared): (Vec<Ptr>, Vec<Ptr>) = from.iter().partition(|p| p.is_exclusive());
        let Ok((index, at)) = self.check(p, n, 1, Access::Read) else {
            return Ok(p);
        };
        if n == 0 || exclusive.is_empty() {
            return Ok(p);
        }
        let mut parent = RAW;
        if let Some(mut stacks) = self.take_stacks(index) {
            let mut held = |of: &[Ptr]| {
                let mut tags = of.iter().map(|p| p.prov.tag);
                tags.find(|&tag| stacks.holds(at, n, tag))
            };
            let (writable, readable) = (held(&exclusive), held(&shared));
            self.put_stacks(index, stacks);
            match (writable, readable) {
                (Some(tag), _) => parent = tag,
                (None, Some(_)) => return Ok(p),
                (None, None) => {}
            }
        }
        self.borrow(p.tagged(parent), Extent::Bytes(n), count, Tag::Reserved)
    }

    /// How many bytes a pointer `p` with `count` as its second word is of.
    fn borrowed_bytes(&self, p: Ptr, extent: Extent, count: u64) -> Option<u64> {
        match extent {
            Extent::Bytes(n) => Some(n),
            Extent::Object(n) => Some(self.object_size(p).unwrap_or(n)),
            Extent::Each(size) => Some(size.saturating_mul(count)),
            Extent::Text if count == u64::MAX >> (64 - 8 * self.word()) => Some(3 * self.word()),
            Extent::Text => Some(count),
            Extent::Unknown => None,
        }
    }

    /// The size the method table of the object at `p` records.
    fn object_size(&self, p: Ptr) -> Option<u64> {
        let word = |p: Ptr| {
            let (index, at) = self.check(p, self.word(), 1, Access::Read).ok()?;
            self.peek(index, at)
        };
        let table = word(p)?.ptr();
        let size = u64::from(enrang_mono::table::SIZE) * self.word();
        Some(word(table.add(size))?.bits)
    }
}
