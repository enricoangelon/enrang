//! Guest memory (M4 plan c.3; D:73-104): allocations with one init bit per byte
//! and the provenance of each stored pointer, and the checks of every access.
//!
//! A pointer is an address and the allocation it was made from. An access checks,
//! in this order, provenance, liveness, bounds, alignment, writability and, for a
//! scalar read, that every byte is initialised. A copy of an aggregate carries the
//! init bits and provenance of its bytes unchanged, since padding and the payload
//! of a `null` are rightly uninitialised.

use std::collections::{BTreeMap, VecDeque};

use enrang_base::Span;
use enrang_mir::InstanceId;

use crate::faults::{Fault, FaultKind};
use crate::oracle::{BASE, Borrows, Stacks};

/// Where a pointer came from: its allocation's never-reused id, 0 for none, and
/// the borrow it is under `--oracle`, 0 for none.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Prov {
    pub alloc: u64,
    pub tag: u32,
}

impl Prov {
    pub const NONE: Prov = Prov { alloc: 0, tag: 0 };
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Ptr {
    pub addr: u64,
    pub prov: Prov,
}

impl Ptr {
    pub fn add(self, n: u64) -> Ptr {
        Ptr {
            addr: self.addr.wrapping_add(n),
            prov: self.prov,
        }
    }
}

/// A scalar: its bits zero-extended, and its provenance when it is a pointer.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Default)]
pub struct Val {
    pub bits: u64,
    pub prov: Prov,
}

impl Val {
    pub fn int(bits: u64) -> Val {
        Val {
            bits,
            prov: Prov::NONE,
        }
    }

    pub fn ptr(self) -> Ptr {
        Ptr {
            addr: self.bits,
            prov: self.prov,
        }
    }
}

impl From<Ptr> for Val {
    fn from(p: Ptr) -> Val {
        Val {
            bits: p.addr,
            prov: p.prov,
        }
    }
}

/// Bytes with their init bits and provenance, on their way between allocations.
#[derive(Clone, Debug, Default)]
pub struct Blob {
    pub bytes: Vec<u8>,
    init: Vec<u64>,
    prov: BTreeMap<u32, Prov>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Heap,
    /// What `--allocator=enrang` hands out in parts and never gives back.
    Region,
    Static,
    Rodata,
    Frame,
    Fn(InstanceId),
}

#[derive(Clone)]
pub struct Allocation {
    generation: u32,
    live: bool,
    pub kind: Kind,
    pub addr: u64,
    pub align: u64,
    data: Blob,
    exposed: bool,
    pub site: Span,
    /// The borrows of its bytes under `--oracle`, once one was made.
    stacks: Option<Box<Stacks>>,
}

impl Allocation {
    pub fn size(&self) -> u64 {
        self.data.bytes.len() as u64
    }
}

/// Where the guest's addresses are. The heap, frames and statics share one range,
/// each allocation followed by a gap, so running past one never reaches another;
/// function addresses have their own.
#[derive(Clone)]
struct Range {
    next: u64,
    end: u64,
    /// Freed ranges, reused only once `next` reaches `end` (32-bit).
    free: BTreeMap<u64, u64>,
}

const GAP: u64 = 16;

impl Range {
    /// An address for `size` bytes, `None` when no hole takes them.
    fn take(&mut self, size: u64, align: u64) -> Option<u64> {
        let up = |a: u64| a.checked_next_multiple_of(align.max(1));
        let (start, addr) = (self.next, up(self.next)?);
        if let Some(end) = addr.checked_add(size).and_then(|e| e.checked_add(GAP))
            && end <= self.end
        {
            self.next = end;
            self.give(start, addr - start);
            return Some(addr);
        }
        if self.end == u64::MAX {
            return None;
        }
        // From here on, what is left at the end is a freed range as any other.
        self.next = self.end;
        self.give(start, self.end - start);
        let (start, len, addr) = self.free.iter().find_map(|(&start, &len)| {
            let addr = up(start)?;
            (addr + size + GAP <= start + len).then_some((start, len, addr))
        })?;
        self.free.remove(&start);
        if addr > start {
            self.free.insert(start, addr - start);
        }
        let used = addr + size + GAP;
        if used < start + len {
            self.free.insert(used, start + len - used);
        }
        Some(addr)
    }

    /// Takes back `len` addresses from `start`, joined with the free ones around.
    fn give(&mut self, mut start: u64, mut len: u64) {
        if self.end == u64::MAX || len == 0 {
            return;
        }
        if let Some((&s, &l)) = self.free.range(..start).next_back()
            && s + l == start
        {
            self.free.remove(&s);
            (start, len) = (s, l + len);
        }
        if let Some(l) = self.free.remove(&(start + len)) {
            len += l;
        }
        self.free.insert(start, len);
    }
}

/// How many freed allocations keep the places a fault report names.
const REMEMBERED: usize = 4096;

#[derive(Clone)]
pub struct Memory {
    allocs: Vec<Allocation>,
    vacant: Vec<u32>,
    range: Range,
    next_fn: u64,
    ptr: u64,
    /// `(id, allocated, freed, kind)` of the latest frees.
    freed: VecDeque<(u64, Span, Span, Kind)>,
    exposed: BTreeMap<u64, u64>,
    pool: Vec<Blob>,
    pub live_bytes: u64,
    /// Heap blocks ever made, and those still live.
    pub heap_made: u64,
    pub heap_blocks: u64,
    pub heap_bytes: u64,
    pub borrows: Borrows,
}

fn mask(from: u64, to: u64) -> u64 {
    let n = to - from;
    match n {
        64 => u64::MAX,
        _ => ((1u64 << n) - 1) << from,
    }
}

/// Makes `v` `n` zeros. A buffer too small is replaced by one the system gives
/// already zeroed, whose pages cost nothing until they are used.
fn zeros<T: Copy + Default>(v: &mut Vec<T>, n: usize) {
    if v.capacity() < n {
        *v = vec![T::default(); n];
    } else {
        v.clear();
        v.resize(n, T::default());
    }
}

impl Blob {
    fn reset(&mut self, size: u64) {
        zeros(&mut self.bytes, size as usize);
        zeros(&mut self.init, size.div_ceil(64) as usize);
        self.prov.clear();
    }

    /// The words of the init bitmap a range touches, with each one's mask.
    fn words(at: u64, n: u64) -> impl Iterator<Item = (usize, u64)> {
        let end = at + n;
        (at / 64..end.div_ceil(64)).filter_map(move |w| {
            let (lo, hi) = (at.max(w * 64), end.min(w * 64 + 64));
            (lo < hi).then(|| (w as usize, mask(lo - w * 64, hi - w * 64)))
        })
    }

    fn is_init(&self, at: u64, n: u64) -> bool {
        Blob::words(at, n).all(|(w, m)| self.init[w] & m == m)
    }

    fn none_init(&self, at: u64, n: u64) -> bool {
        Blob::words(at, n).all(|(w, m)| self.init[w] & m == 0)
    }

    fn set_init(&mut self, at: u64, n: u64, on: bool) {
        for (w, m) in Blob::words(at, n) {
            match on {
                true => self.init[w] |= m,
                false => self.init[w] &= !m,
            }
        }
    }

    /// Forgets the provenance of every pointer a write to the range touches.
    fn clear_prov(&mut self, at: u64, n: u64, ptr: u64) {
        if self.prov.is_empty() || n == 0 {
            return;
        }
        let from = (at + 1).saturating_sub(ptr) as u32;
        let hit: Vec<u32> = self
            .prov
            .range(from..(at + n) as u32)
            .map(|e| *e.0)
            .collect();
        for o in hit {
            self.prov.remove(&o);
        }
    }

    pub fn put(&mut self, at: u64, size: u64, v: Val, ptr: u64) {
        let (a, n) = (at as usize, size as usize);
        self.bytes[a..a + n].copy_from_slice(&v.bits.to_le_bytes()[..n]);
        self.set_init(at, size, true);
        self.clear_prov(at, size, ptr);
        if v.prov != Prov::NONE && size == ptr {
            self.prov.insert(at as u32, v.prov);
        }
    }

    /// The scalar at `at`, and whether it was part of a pointer.
    fn get(&self, at: u64, size: u64, ptr: u64) -> (Val, bool) {
        let (a, n) = (at as usize, size as usize);
        let mut b = [0u8; 8];
        b[..n].copy_from_slice(&self.bytes[a..a + n]);
        let bits = u64::from_le_bytes(b);
        if self.prov.is_empty() {
            return (Val::int(bits), false);
        }
        if size == ptr
            && let Some(&prov) = self.prov.get(&(at as u32))
        {
            return (Val { bits, prov }, true);
        }
        let from = (at + 1).saturating_sub(ptr) as u32;
        let part = self.prov.range(from..(at + size) as u32).next().is_some();
        (Val::int(bits), part)
    }

    fn write(&mut self, at: u64, src: &Blob, from: u64, n: u64, ptr: u64) {
        let (a, f, len) = (at as usize, from as usize, n as usize);
        self.bytes[a..a + len].copy_from_slice(&src.bytes[f..f + len]);
        if src.is_init(from, n) {
            self.set_init(at, n, true);
        } else {
            for i in 0..n {
                self.set_init(at + i, 1, src.is_init(from + i, 1));
            }
        }
        self.clear_prov(at, n, ptr);
        for (&o, &p) in src.prov.range(from as u32..(from + n) as u32) {
            if u64::from(o) + ptr <= from + n {
                self.prov.insert((at + u64::from(o) - from) as u32, p);
            }
        }
    }
}

/// What an access is, for a fault's text.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

impl Access {
    fn name(self) -> &'static str {
        match self {
            Access::Read => "read",
            Access::Write => "write",
        }
    }
}

impl Memory {
    pub fn new(ptr: u64) -> Memory {
        let (next, end, next_fn) = match ptr {
            4 => (0x0010_0000, 0xF000_0000, 0xF000_0000),
            _ => (0x1000_0000_0000, u64::MAX, 0x0800_0000_0000),
        };
        Memory {
            allocs: Vec::new(),
            vacant: Vec::new(),
            range: Range {
                next,
                end,
                free: BTreeMap::new(),
            },
            next_fn,
            ptr,
            freed: VecDeque::new(),
            exposed: BTreeMap::new(),
            pool: Vec::new(),
            live_bytes: 0,
            heap_made: 0,
            heap_blocks: 0,
            heap_bytes: 0,
            borrows: Borrows::default(),
        }
    }

    /// A new allocation of uninitialised bytes, `None` when no address is left.
    pub fn alloc(&mut self, kind: Kind, size: u64, align: u64, site: Span) -> Option<Ptr> {
        let addr = match kind {
            Kind::Fn(_) => {
                self.next_fn += GAP;
                self.next_fn - GAP
            }
            _ => self.range.take(size, align)?,
        };
        let mut data = self.pool.pop().unwrap_or_default();
        data.reset(size);
        self.live_bytes += size;
        if kind == Kind::Heap {
            self.heap_made += 1;
            self.heap_blocks += 1;
            self.heap_bytes += size;
        }
        let index = match self.vacant.pop() {
            Some(i) => i as usize,
            None => {
                self.allocs.push(Allocation {
                    generation: 0,
                    live: false,
                    kind,
                    addr: 0,
                    align: 1,
                    data: Blob::default(),
                    exposed: false,
                    site,
                    stacks: None,
                });
                self.allocs.len() - 1
            }
        };
        let a = &mut self.allocs[index];
        a.live = true;
        a.kind = kind;
        a.addr = addr;
        a.align = align;
        a.data = data;
        a.exposed = false;
        a.site = site;
        let prov = Prov {
            alloc: u64::from(a.generation) << 32 | (index as u64 + 1),
            // A local is reached from its frame, not through a pointer.
            tag: match kind {
                Kind::Frame => BASE,
                _ => 0,
            },
        };
        Some(Ptr { addr, prov })
    }

    /// Makes a static read-only.
    pub fn freeze(&mut self, p: Ptr) {
        if let Some(i) = self.find(p.prov.alloc) {
            self.allocs[i].kind = Kind::Rodata;
        }
    }

    fn find(&self, id: u64) -> Option<usize> {
        let index = (id as u32).checked_sub(1)? as usize;
        let a = self.allocs.get(index)?;
        (a.live && u64::from(a.generation) == id >> 32).then_some(index)
    }

    /// The live allocation `p` was made from.
    pub fn allocation(&self, p: Prov) -> Option<&Allocation> {
        self.find(p.alloc).map(|i| &self.allocs[i])
    }

    /// The stacks of an allocation, to give back with [`Memory::put_stacks`].
    pub fn take_stacks(&mut self, index: usize) -> Option<Box<Stacks>> {
        self.allocs[index].stacks.take()
    }

    pub fn put_stacks(&mut self, index: usize, stacks: Box<Stacks>) {
        self.allocs[index].stacks = Some(stacks);
    }

    /// The bytes of a pointer.
    pub fn word(&self) -> u64 {
        self.ptr
    }

    /// The pointer at `at` of an allocation, no access of the program's.
    pub fn peek(&self, index: usize, at: u64) -> Option<Val> {
        self.pick(&self.allocs[index].data, at, self.ptr)
    }

    /// Sets the pointer at `p`, no access of the program's.
    pub fn poke(&mut self, p: Ptr, v: Val) -> Result<(), Fault> {
        let (i, at) = self.check(p, self.ptr, 1, Access::Read)?;
        self.allocs[i].data.put(at, self.ptr, v, self.ptr);
        Ok(())
    }

    /// An access of the program's, under `--oracle`.
    #[inline]
    fn seen(&mut self, i: usize, at: u64, n: u64, p: Ptr, how: Access) -> Result<(), Fault> {
        match self.borrows.on {
            true => self.touch(i, at, n, p, how),
            false => Ok(()),
        }
    }

    /// Says that `n` bytes are about to be written through `p`.
    pub fn writes(&mut self, p: Ptr, n: u64) -> Result<(), Fault> {
        let (i, at) = self.check(p, n, 1, Access::Write)?;
        self.seen(i, at, n, p, Access::Write)
    }

    /// Ends an allocation whose id is known live, giving its bytes back.
    pub fn end(&mut self, id: u64, site: Span) -> Blob {
        let index = self.find(id).expect("a live allocation");
        let a = &mut self.allocs[index];
        a.live = false;
        let data = std::mem::take(&mut a.data);
        let (size, addr) = (data.bytes.len() as u64, a.addr);
        let (kind, exposed) = (a.kind, a.exposed);
        self.freed.push_back((id, a.site, site, kind));
        a.stacks = None;
        a.generation += 1;
        self.vacant.push(index as u32);
        if exposed {
            self.exposed.remove(&addr);
        }
        if self.freed.len() > REMEMBERED {
            self.freed.pop_front();
        }
        self.live_bytes -= size;
        if kind == Kind::Heap {
            self.heap_blocks -= 1;
            self.heap_bytes -= size;
        }
        self.range.give(addr, size + GAP);
        data
    }

    /// Ends a frame's allocation, keeping its buffers for the next one.
    pub fn drop_frame(&mut self, id: u64, site: Span) {
        let data = self.end(id, site);
        self.recycle(data);
    }

    pub fn recycle(&mut self, data: Blob) {
        if self.pool.len() < 256 && data.bytes.capacity() <= 4096 {
            self.pool.push(data);
        }
    }

    fn sites(&self, id: u64) -> (Option<Span>, Option<Span>) {
        match self.freed.iter().rev().find(|f| f.0 == id) {
            Some(&(_, made, freed, _)) => (Some(made), Some(freed)),
            None => (None, None),
        }
    }

    fn fault(&self, kind: FaultKind, message: String, id: u64) -> Fault {
        let mut fault = Fault::new(kind, message);
        match self.find(id) {
            Some(i) => fault.allocated = Some(self.allocs[i].site),
            None => (fault.allocated, fault.freed) = self.sites(id),
        }
        fault
    }

    /// Checks an access and gives the allocation's index and the offset in it.
    #[inline]
    pub fn check(&self, p: Ptr, size: u64, align: u64, how: Access) -> Result<(usize, u64), Fault> {
        let what = || format!("{} of {size} bytes at {:#x}", how.name(), p.addr);
        if p.prov.alloc == 0 {
            return Err(Fault::new(FaultKind::WildPointer, what()));
        }
        let Some(index) = self.find(p.prov.alloc) else {
            return Err(self.fault(FaultKind::UseAfterFree, what(), p.prov.alloc));
        };
        let a = &self.allocs[index];
        let at = p.addr.wrapping_sub(a.addr);
        if at.checked_add(size).is_none_or(|end| end > a.size()) || matches!(a.kind, Kind::Fn(_)) {
            let n = a.size();
            let text = format!("{}, {} bytes into a block of {n}", what(), at as i64);
            return Err(self.fault(FaultKind::OutOfBounds, text, p.prov.alloc));
        }
        if align > 1 && !p.addr.is_multiple_of(align) {
            let text = format!("{}, which needs an alignment of {align}", what());
            return Err(self.fault(FaultKind::Misaligned, text, p.prov.alloc));
        }
        if how == Access::Write && a.kind == Kind::Rodata {
            return Err(self.fault(FaultKind::WriteToRodata, what(), p.prov.alloc));
        }
        Ok((index, at))
    }

    /// Reads a scalar of 1, 2, 4 or 8 bytes.
    #[inline]
    pub fn load(&mut self, p: Ptr, size: u64, align: u64) -> Result<Val, Fault> {
        let (i, at) = self.check(p, size, align, Access::Read)?;
        self.seen(i, at, size, p, Access::Read)?;
        let data = &self.allocs[i].data;
        if !data.is_init(at, size) {
            let text = format!("read of {size} bytes at {:#x}", p.addr);
            return Err(self.fault(FaultKind::UninitialisedRead, text, p.prov.alloc));
        }
        let (v, part) = data.get(at, size, self.ptr);
        if part && v.prov == Prov::NONE {
            self.expose_range(i, at, size);
        }
        Ok(v)
    }

    /// Reading part of a stored pointer shows its address (D:98).
    fn expose_range(&mut self, i: usize, at: u64, size: u64) {
        let from = (at + 1).saturating_sub(self.ptr) as u32;
        let ids: Vec<u64> = (self.allocs[i].data.prov)
            .range(from..(at + size) as u32)
            .map(|e| e.1.alloc)
            .collect();
        ids.into_iter().for_each(|id| self.expose(id));
    }

    #[inline]
    pub fn store(&mut self, p: Ptr, size: u64, align: u64, v: Val) -> Result<(), Fault> {
        let (i, at) = self.check(p, size, align, Access::Write)?;
        self.seen(i, at, size, p, Access::Write)?;
        self.allocs[i].data.put(at, size, v, self.ptr);
        Ok(())
    }

    /// Reads `n` bytes with their init bits and provenance; an access of no bytes
    /// checks nothing.
    pub fn read_blob(&mut self, p: Ptr, n: u64, align: u64) -> Result<Blob, Fault> {
        let mut out = self.pool.pop().unwrap_or_default();
        out.reset(n);
        if n > 0 {
            let (i, at) = self.check(p, n, align, Access::Read)?;
            self.seen(i, at, n, p, Access::Read)?;
            out.write(0, &self.allocs[i].data, at, n, self.ptr);
        }
        Ok(out)
    }

    pub fn write_blob(&mut self, p: Ptr, src: &Blob, align: u64) -> Result<(), Fault> {
        let n = src.bytes.len() as u64;
        if n > 0 {
            let (i, at) = self.check(p, n, align, Access::Write)?;
            self.seen(i, at, n, p, Access::Write)?;
            self.allocs[i].data.write(at, src, 0, n, self.ptr);
        }
        Ok(())
    }

    /// A blob of `size` uninitialised bytes, to build an aggregate in.
    pub fn blob(&mut self, size: u64) -> Blob {
        let mut out = self.pool.pop().unwrap_or_default();
        out.reset(size);
        out
    }

    /// Puts `src` at `at` of `dst`.
    pub fn paste(&self, dst: &mut Blob, at: u64, src: &Blob) {
        dst.write(at, src, 0, src.bytes.len() as u64, self.ptr);
    }

    /// Copies part of one blob to another.
    pub fn copy_part(&self, dst: &mut Blob, to: u64, src: &Blob, from: u64, n: u64) {
        dst.write(to, src, from, n, self.ptr);
    }

    pub fn put(&self, dst: &mut Blob, at: u64, size: u64, v: Val) {
        dst.put(at, size, v, self.ptr);
    }

    /// The scalar at `at` of a blob, `None` when a byte of it is uninitialised.
    pub fn pick(&self, src: &Blob, at: u64, size: u64) -> Option<Val> {
        src.is_init(at, size).then(|| src.get(at, size, self.ptr).0)
    }

    /// The pointers a blob holds, wherever they are in it.
    pub fn pointers(&self, src: &Blob) -> impl Iterator<Item = Ptr> {
        let at = src.prov.keys().map(|&at| u64::from(at));
        at.filter_map(|at| self.pick_within(src, at, self.ptr))
            .map(Val::ptr)
    }

    /// [`Memory::pick`], `None` past the blob's end too.
    pub fn pick_within(&self, src: &Blob, at: u64, size: u64) -> Option<Val> {
        let fits = at + size <= src.bytes.len() as u64;
        fits.then(|| self.pick(src, at, size)).flatten()
    }

    /// Makes a range uninitialised: moved out of, or dropped (D:95).
    pub fn deinit(&mut self, p: Ptr, n: u64) -> Result<(), Fault> {
        if n > 0 {
            let (i, at) = self.check(p, n, 1, Access::Write)?;
            self.seen(i, at, n, p, Access::Write)?;
            let data = &mut self.allocs[i].data;
            data.set_init(at, n, false);
            data.clear_prov(at, n, self.ptr);
        }
        Ok(())
    }

    /// Whether every byte of the range is uninitialised.
    pub fn is_dead(&self, p: Ptr, n: u64) -> Result<bool, Fault> {
        let (i, at) = self.check(p, n, 1, Access::Read)?;
        Ok(self.allocs[i].data.none_init(at, n))
    }

    pub fn fill(&mut self, p: Ptr, byte: u8, n: u64) -> Result<(), Fault> {
        if n > 0 {
            let (i, at) = self.check(p, n, 1, Access::Write)?;
            self.seen(i, at, n, p, Access::Write)?;
            let data = &mut self.allocs[i].data;
            data.bytes[at as usize..(at + n) as usize].fill(byte);
            data.set_init(at, n, true);
            data.clear_prov(at, n, self.ptr);
        }
        Ok(())
    }

    /// Bytes for the host, every one initialised.
    pub fn bytes(&mut self, p: Ptr, n: u64) -> Result<Vec<u8>, Fault> {
        if n == 0 {
            return Ok(Vec::new());
        }
        let (i, at) = self.check(p, n, 1, Access::Read)?;
        self.seen(i, at, n, p, Access::Read)?;
        let data = &self.allocs[i].data;
        if !data.is_init(at, n) {
            let text = format!("read of {n} bytes at {:#x}", p.addr);
            return Err(self.fault(FaultKind::UninitialisedRead, text, p.prov.alloc));
        }
        Ok(data.bytes[at as usize..(at + n) as usize].to_vec())
    }

    pub fn write_bytes(&mut self, p: Ptr, src: &[u8]) -> Result<(), Fault> {
        let n = src.len() as u64;
        if n > 0 {
            let (i, at) = self.check(p, n, 1, Access::Write)?;
            self.seen(i, at, n, p, Access::Write)?;
            let data = &mut self.allocs[i].data;
            data.bytes[at as usize..(at + n) as usize].copy_from_slice(src);
            data.set_init(at, n, true);
            data.clear_prov(at, n, self.ptr);
        }
        Ok(())
    }

    /// Frees a heap block (c.3): the base address of a live one, with the size and
    /// alignment it was made with.
    pub fn dealloc(&mut self, p: Ptr, size: u64, align: u64, site: Span) -> Result<(), Fault> {
        let what = format!("free of {:#x}", p.addr);
        if p.prov.alloc == 0 {
            return Err(Fault::new(FaultKind::BadFree, what));
        }
        let id = p.prov.alloc;
        let Some(i) = self.find(id) else {
            return Err(self.fault(FaultKind::DoubleFree, what, id));
        };
        let a = &self.allocs[i];
        if a.kind != Kind::Heap || a.addr != p.addr {
            let text = format!("{what}, which is not the start of a heap block");
            return Err(self.fault(FaultKind::BadFree, text, id));
        }
        if a.size() != size || a.align != align {
            let text = format!(
                "{what} as {size} bytes aligned to {align}: the block has {} aligned to {}",
                a.size(),
                a.align
            );
            return Err(self.fault(FaultKind::BadFree, text, id));
        }
        let data = self.end(id, site);
        self.recycle(data);
        Ok(())
    }

    /// Marks an allocation's address as known to the guest (D:98).
    pub fn expose(&mut self, id: u64) {
        if let Some(i) = self.find(id) {
            self.allocs[i].exposed = true;
            self.exposed.insert(self.allocs[i].addr, id);
        }
    }

    /// The pointer an integer makes: into the live exposed allocation it is in, or
    /// of no provenance.
    pub fn from_exposed(&self, addr: u64) -> Ptr {
        let prov = (self.exposed.range(..=addr).next_back())
            .and_then(|(_, &id)| {
                let a = &self.allocs[self.find(id)?];
                (addr <= a.addr + a.size()).then_some(Prov { alloc: id, tag: 0 })
            })
            .unwrap_or_default();
        Ptr { addr, prov }
    }

    /// The live heap blocks, in address order: their size and where they were made.
    pub fn heap(&self) -> Vec<(u64, u64, Span)> {
        let mut out: Vec<_> = (self.allocs.iter())
            .filter(|a| a.live && a.kind == Kind::Heap)
            .map(|a| (a.addr, a.size(), a.site))
            .collect();
        out.sort_by_key(|b| b.0);
        out
    }
}
