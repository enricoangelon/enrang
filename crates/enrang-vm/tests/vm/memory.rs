//! The address space and the provenance of `Memory`, through its own interface: a
//! program has to fill 4 GB before a freed address is used again.

use enrang_base::{BytePos, Span};
use enrang_testkit::{Harness, Rng, SplitMix64, seed};
use enrang_vm::FaultKind;
use enrang_vm::memory::{Kind, Memory, Ptr, Val};

/// The room the VM leaves after each block.
const GAP: u64 = 16;
const MIB: u64 = 1 << 20;

fn site(n: u32) -> Span {
    Span {
        lo: BytePos(n),
        hi: BytePos(n + 1),
    }
}

fn block(m: &mut Memory, size: u64, at: u32) -> Ptr {
    m.alloc(Kind::Heap, size, 8, site(at)).expect("an address")
}

/// Fills 32-bit memory and frees at random: blocks lie apart, aligned and inside the
/// space, and one is refused only when no hole takes it.
fn reuse() {
    let mut rng = SplitMix64::new(seed());
    let mut m = Memory::new(4);
    let mut live: Vec<(Ptr, u64)> = Vec::new();
    let (mut refused, mut reused, mut highest) = (0, 0, 0);
    for step in 0..6000 {
        if !live.is_empty() && rng.below(100) < 45 {
            let (p, _) = live.swap_remove(rng.below(live.len() as u64) as usize);
            m.end(p.prov.alloc, site(step));
            continue;
        }
        // Sizes that often fill a hole exactly, or miss by a byte.
        let size = (rng.below(12) + 1) * 40 * MIB - GAP + rng.below(3) * GAP + rng.below(2);
        let align = 1 << rng.below(13);
        let mut around: Vec<(u64, u64)> = live.iter().map(|(p, n)| (p.addr, n + GAP)).collect();
        around.sort_unstable();
        let Some(p) = m.alloc(Kind::Heap, size, align, site(step)) else {
            refused += 1;
            let mut from: u64 = 0x0010_0000;
            for (at, n) in around.into_iter().chain([(0xF000_0000, 0)]) {
                let end = from.next_multiple_of(align) + size + GAP;
                assert!(end > at, "{size} bytes go between {from:#x} and {at:#x}");
                from = at + n;
            }
            continue;
        };
        assert!(p.addr.is_multiple_of(align), "{:#x} at {align}", p.addr);
        assert!(p.addr >= 0x0010_0000 && p.addr + size <= 0xF000_0000);
        for (at, n) in around {
            let apart = p.addr + size + GAP <= at || at + n <= p.addr;
            assert!(apart, "{:#x}+{size} meets {at:#x}+{n}", p.addr);
        }
        reused += u32::from(p.addr < highest);
        highest = highest.max(p.addr);
        live.push((p, size));
    }
    assert!(refused > 100 && reused > 100, "{refused} {reused}");
    let mut want: Vec<_> = live.iter().map(|(p, n)| (p.addr, *n)).collect();
    want.sort_unstable();
    let have: Vec<_> = m.heap().iter().map(|b| (b.0, b.1)).collect();
    assert_eq!(have, want);
}

/// An address made from an integer reaches a block once the program has seen the
/// block's address: by a cast, or by reading a part of a stored pointer.
fn exposure() {
    let mut m = Memory::new(8);
    let target = block(&mut m, 32, 1);
    let holder = block(&mut m, 24, 2);
    m.store(holder, 8, 8, Val::int(7)).expect("a store");
    m.store(holder.add(8), 8, 8, target.into())
        .expect("a store");
    m.store(holder.add(16), 8, 8, Val::int(7)).expect("a store");
    let known = |m: &Memory, n: u64| m.from_exposed(target.addr + n).prov.alloc;
    // Whole reads, and parts of what lies beside the pointer.
    m.load(holder.add(8), 8, 8).expect("a load");
    m.load(holder, 4, 4).expect("a load");
    m.load(holder.add(7), 1, 1).expect("a load");
    m.load(holder.add(16), 1, 1).expect("a load");
    assert_eq!(known(&m, 0), 0);
    m.load(holder.add(15), 1, 1).expect("a load");
    let id = target.prov.alloc;
    // Reading a part of one pointer says nothing of the pointer before it.
    let other = block(&mut m, 8, 5);
    m.store(holder, 8, 8, other.into()).expect("a store");
    m.load(holder.add(8), 1, 1).expect("a load");
    assert_eq!(m.from_exposed(other.addr).prov.alloc, 0);
    // Its first byte, its last, and the end, which is still a pointer of its own.
    assert_eq!([0, 31, 32, 33].map(|n| known(&m, n)), [id, id, id, 0]);
    assert_eq!(m.from_exposed(target.addr - 1).prov.alloc, 0);
    m.end(id, site(3));
    assert_eq!(known(&m, 0), 0);
    let again = block(&mut m, 32, 4);
    m.expose(again.prov.alloc);
    assert_eq!(m.from_exposed(again.addr).prov.alloc, again.prov.alloc);
}

/// A fault on a freed block says where it was made and freed, also after its place
/// was used again, for the last 4096 blocks freed.
fn places() {
    let mut m = Memory::new(8);
    let made: Vec<Ptr> = (0..5000).map(|n| block(&mut m, 8, n)).collect();
    for (n, p) in (0..).zip(&made) {
        m.end(p.prov.alloc, site(10_000 + n));
    }
    let new = block(&mut m, 8, 20_000);
    let places = |m: &mut Memory, p: Ptr| {
        let fault = m.load(p, 8, 8).expect_err("a fault");
        (fault.kind, fault.allocated, fault.freed)
    };
    let gone = FaultKind::UseAfterFree;
    let last = (gone, Some(site(4999)), Some(site(14_999)));
    assert_eq!(places(&mut m, made[4999]), last);
    let oldest = (gone, Some(site(904)), Some(site(10_904)));
    assert_eq!(places(&mut m, made[904]), oldest);
    assert_eq!(places(&mut m, made[903]), (gone, None, None));
    let unread = (FaultKind::UninitialisedRead, Some(site(20_000)), None);
    assert_eq!(places(&mut m, new), unread);
}

pub fn register(h: &mut Harness) {
    h.case("memory/32-bit addresses are used again", reuse);
    h.case(
        "memory/an integer reaches a block whose address was seen",
        exposure,
    );
    h.case("memory/a fault names where a freed block was made", places);
}
