//! Random functions do the same before the simplifier and after it, and wherever each
//! allocator puts their values.

use enrang_lir::*;
use enrang_target::{CallConv, TargetOpts, resolve};
use enrang_testkit::{Harness, Rng, Xoshiro256, rng_for, scaled};

use crate::machine::{Event, Machine};
use crate::random;
use crate::support::text;

/// How many functions a case makes, and how many cases there are at scale 1.
const A_CASE: usize = 500;
const CASES: usize = 24;

const STEPS: usize = 600;

fn convention() -> CallConv {
    let target = resolve("x86_64-linux", &TargetOpts::default());
    target.expect("a row").0.cc
}

/// Whether a simplified function told what the function did. In a loop the steps ran
/// out, and it went further in as many.
fn same(before: &[Event], after: &[Event]) -> bool {
    match ended(before) {
        true => before == after,
        false => after.starts_with(before),
    }
}

fn ended(events: &[Event]) -> bool {
    let last = events.last();
    last.is_some_and(|e| !matches!(e, Event::Call(..) | Event::Asm(..)))
}

fn modes(seed: u64) -> [AllocMode; 5] {
    [
        AllocMode::None,
        AllocMode::Linear,
        AllocMode::Chaos(seed),
        AllocMode::Chaos(seed + 1),
        AllocMode::Chaos(seed + 2),
    ]
}

/// What an allocation holds to, whatever the function does.
fn placed(f: &LirFn, cc: &CallConv, a: &Allocation) -> Result<(), String> {
    for (v, loc) in f.vregs.iter().zip(&a.locs) {
        let fits = match loc {
            Some(Loc::G(r)) => *v == Class::G && (!cc.scratch.contains(r) || *r == cc.int_ret[0]),
            Some(Loc::X(x)) => *v == Class::X && !cc.xmm_scratch.contains(x),
            Some(Loc::Spill(_)) | None => true,
        };
        if !fits {
            return Err(format!("a register of class {v:?} is in {loc:?}"));
        }
    }
    for r in cc.callee_saved {
        let given = a.locs.contains(&Some(Loc::G(*r)));
        let named = f.blocks.iter().flatten().any(|i| {
            let (regs, _) = i.clobbers();
            matches!(i, Inst::Asm(_)) && regs.contains(r)
        });
        if (given || named) != a.saved.contains(r) {
            return Err(format!("{r:?} is changed or saved, and not both"));
        }
    }
    Ok(())
}

/// The error of the first way in which `f` does not do what it did.
fn check(f: &LirFn, args: &[u64], cc: &CallConv, seed: u64) -> Result<(), String> {
    verify(f).map_err(|e| format!("it was made badly: {}", e[0]))?;
    let wanted = Machine::run(f, cc, None, args, seed, STEPS);
    let mut simple = f.clone();
    simplify(&mut simple);
    verify(&simple).map_err(|e| format!("simplified, {}:\n{}", e[0], text(&simple)))?;
    let after = Machine::run(&simple, cc, None, args, seed + 1, STEPS);
    if !same(&wanted, &after) {
        let after = after.last();
        return Err(format!(
            "simplified, it ends with {after:?}, not {:?}:\n{}",
            wanted.last(),
            text(&simple)
        ));
    }
    for (how, f, wanted) in [("as it was", f, &wanted), ("simplified", &simple, &after)] {
        for mode in modes(seed) {
            let a = allocate(f, cc, mode);
            let error = |e: String| format!("{how}, {mode:?}: {e}\n{:?}\n{}", a.locs, text(f));
            placed(f, cc, &a).map_err(error)?;
            let after = Machine::run(f, cc, Some(&a), args, seed + 2, STEPS);
            if *wanted != after {
                let (after, wanted) = (after.last(), wanted.last());
                return Err(error(format!("it ends with {after:?}, not {wanted:?}")));
            }
        }
    }
    Ok(())
}

/// The function with every instruction left out whose loss keeps `fails`.
fn shrink(mut f: LirFn, fails: impl Fn(&LirFn) -> bool) -> LirFn {
    let mut changed = true;
    while std::mem::take(&mut changed) {
        for b in 0..f.blocks.len() {
            for i in (0..f.blocks[b].len() - 1).rev() {
                // The first block gives the slots their values.
                if b == 0 && matches!(f.blocks[b][i], Inst::Store { .. } | Inst::Fill { .. }) {
                    continue;
                }
                let mut less = f.clone();
                less.blocks[b].remove(i);
                if verify(&less).is_ok() && fails(&less) {
                    f = less;
                    changed = true;
                }
            }
        }
    }
    f
}

fn agree(case: usize) -> Result<(), String> {
    let cc = convention();
    let mut rng = Xoshiro256::new(rng_for("lir").next_u64().wrapping_add(case as u64));
    for _ in 0..A_CASE {
        let (f, args) = random::function(&mut rng);
        let seed = rng.next_u64() >> 1;
        let fails = |f: &LirFn| std::panic::catch_unwind(|| check(f, &args, &cc, seed));
        if !matches!(fails(&f), Ok(Ok(()))) {
            let f = shrink(f, |f| !matches!(fails(f), Ok(Ok(()))));
            let error = check(&f, &args, &cc, seed).expect_err("it still fails");
            return Err(format!("{}{error}", text(&f)));
        }
    }
    Ok(())
}

/// What the functions of a case do, so that the ones above prove something.
fn varied() {
    let cc = convention();
    let mut rng = Xoshiro256::new(rng_for("lir").next_u64());
    let mut ends = [0; 5];
    let (mut calls, mut registers, mut spilled) = (0, 0, 0);
    for _ in 0..A_CASE {
        let (f, args) = random::function(&mut rng);
        let events = Machine::run(&f, &cc, None, &args, 1, STEPS);
        calls += events
            .iter()
            .filter(|e| matches!(e, Event::Call(..)))
            .count();
        ends[match events.last() {
            Some(Event::Return(..)) => 0,
            Some(Event::Panic(..)) => 1,
            Some(Event::Trap) => 2,
            Some(Event::Call(..) | Event::Asm(..)) => 3,
            None => 4,
        }] += 1;
        let a = allocate(&f, &cc, AllocMode::Linear);
        for loc in a.locs.iter().flatten() {
            match loc {
                Loc::Spill(_) => spilled += 1,
                _ => registers += 1,
            }
        }
    }
    let [returns, panics, traps, ..] = ends;
    assert!(returns > 100 && panics > 50 && traps > 5, "{ends:?}");
    assert!(calls > 300, "{calls} calls");
    assert!(
        registers > 2000 && spilled > 500,
        "{registers} in registers, {spilled} not"
    );
}

pub fn register(h: &mut Harness) {
    for case in 0..scaled(CASES) {
        h.case(format!("agree/{case}"), move || agree(case));
    }
    h.case("agree/the functions are of every kind", varied);
}
