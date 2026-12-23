//! Interned strings. The interner is global, and interned text lives for the
//! rest of the process.
//!
//! Every token of every file is interned and symbols are read all the time, on as many
//! threads as compile at once. So reading a symbol takes no lock, and interning takes
//! one only for a text its thread has not met.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::{Mutex, OnceLock, PoisonError};

/// An interned string: equal strings give equal symbols within a process.
///
/// Ids depend on interning order, which differs between sessions and threads,
/// so nothing observable exposes them. `Ord` compares the text and `Debug`
/// prints it, which keeps a `BTreeMap<Symbol, _>` deterministic.
#[derive(Copy, Clone, Eq, PartialEq, Hash)]
pub struct Symbol(u32);

/// The id of each interned text.
static IDS: Mutex<BTreeMap<&'static str, u32>> = Mutex::new(BTreeMap::new());

/// The text of each id, in blocks that never move: block `k` holds `FIRST << k` of them.
static TEXTS: [OnceLock<Box<[OnceLock<&'static str>]>>; 22] = [const { OnceLock::new() }; 22];
const FIRST: usize = 1024;

/// The block and the place in it of `id`.
fn place(id: u32) -> (usize, usize) {
    let n = id as usize + FIRST;
    let block = (n.ilog2() - FIRST.ilog2()) as usize;
    (block, n - (FIRST << block))
}

/// FNV-1a. Nothing reads a map that uses it in order.
struct Fnv(u64);

impl Default for Fnv {
    fn default() -> Fnv {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for Fnv {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
        }
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

thread_local! {
    /// What this thread interned, or found interned.
    static SEEN: RefCell<HashMap<&'static str, u32, BuildHasherDefault<Fnv>>> = RefCell::default();
}

pub fn intern(s: &str) -> Symbol {
    SEEN.with_borrow_mut(|seen| {
        if let Some(&id) = seen.get(s) {
            return Symbol(id);
        }
        let (text, id) = intern_shared(s);
        seen.insert(text, id);
        Symbol(id)
    })
}

fn intern_shared(s: &str) -> (&'static str, u32) {
    // A panic elsewhere on a thread that held the lock cannot have damaged the map:
    // its entry goes in last.
    let mut ids = IDS.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some((&text, &id)) = ids.get_key_value(s) {
        return (text, id);
    }
    let id = u32::try_from(ids.len()).expect("interner exceeds u32 entries");
    let text: &'static str = String::from(s).leak();
    let (block, at) = place(id);
    let block = TEXTS[block].get_or_init(|| (0..FIRST << block).map(|_| OnceLock::new()).collect());
    block[at].get_or_init(|| text);
    ids.insert(text, id);
    (text, id)
}

impl Symbol {
    pub fn as_str(self) -> &'static str {
        let (block, at) = place(self.0);
        let text = TEXTS[block].get().and_then(|b| b[at].get());
        text.expect("a symbol was interned")
    }
}

impl Ord for Symbol {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            return Ordering::Equal;
        }
        self.as_str().cmp(other.as_str())
    }
}

impl PartialOrd for Symbol {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Symbol({:?})", self.as_str())
    }
}
