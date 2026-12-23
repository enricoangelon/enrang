//! Which locals something may point into, at each point of a body, from the first
//! reference or address taken since the local's storage began; and which only ever
//! hold constants.

use enrang_base::Idx;
use enrang_mir::{
    Body, Local, Operand, Place, Rvalue, StatementKind, statement_places, terminator_places,
};

pub struct Borrowed {
    enter: Vec<Vec<bool>>,
    now: Vec<bool>,
}

fn pass(kind: &StatementKind, now: &mut [bool]) {
    match kind {
        StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => now[l.index()] = false,
        StatementKind::Assign {
            value:
                Rvalue::Ref { place, .. }
                | Rvalue::AddrOf(place)
                | Rvalue::ClosureValue { env: place, .. },
            ..
        } => now[place.local.index()] = true,
        _ => {}
    }
}

impl Borrowed {
    pub fn new(body: &Body) -> Borrowed {
        let none = vec![false; body.locals.len()];
        let mut enter = vec![none.clone(); body.blocks.len()];
        let mut work = vec![0];
        let mut seen = vec![false; body.blocks.len()];
        while let Some(b) = work.pop() {
            seen[b] = true;
            let block = body.blocks.iter().nth(b).expect("a block of the body");
            let mut now = enter[b].clone();
            for st in &block.stmts {
                pass(&st.kind, &mut now);
            }
            for to in block.term.kind.successors() {
                let to = to.index();
                let mut grew = false;
                for (a, &b) in enter[to].iter_mut().zip(&now) {
                    grew |= b && !*a;
                    *a |= b;
                }
                if (grew || !seen[to]) && !work.contains(&to) {
                    work.push(to);
                }
            }
        }
        Borrowed { enter, now: none }
    }

    pub fn enter(&mut self, block: usize) {
        self.now.clone_from(&self.enter[block]);
    }

    pub fn pass(&mut self, kind: &StatementKind) {
        pass(kind, &mut self.now);
    }

    pub fn contains(&self, l: Local) -> bool {
        self.now[l.index()]
    }
}

/// The locals that hold constants and nothing else, which nothing changes.
pub fn constants(body: &Body) -> Vec<bool> {
    // What a parameter holds is the caller's.
    let own = 1 + body.arg_count as usize;
    let mut out: Vec<bool> = (0..body.locals.len()).map(|l| l >= own).collect();
    for block in body.blocks.iter() {
        for st in &block.stmts {
            let whole = |p: &Place, l: Local| *p == Place::local(l);
            let fine = |l: Local| match &st.kind {
                StatementKind::DropGlue(p) => whole(p, l),
                StatementKind::Assign { dest, value } => match value {
                    Rvalue::Use(Operand::Const(_)) => whole(dest, l),
                    Rvalue::Ref { excl: false, .. } => dest.local != l,
                    _ => false,
                },
                _ => false,
            };
            for p in statement_places(&st.kind) {
                out[p.local.index()] &= fine(p.local);
            }
        }
        for p in terminator_places(&block.term.kind) {
            out[p.local.index()] = false;
        }
    }
    out
}
