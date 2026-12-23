//! What one function's code calls another thing by, and the constants that code
//! generation adds to the program.

use std::collections::HashMap;
use std::hash::Hash;

use enrang_base::Span;
use enrang_hir::LangItem;
use enrang_link::LinkerSym;
use enrang_lir::{SrcLoc, Sym};
use enrang_mir::{InstanceId, StaticId};
use enrang_mono::MonoProgram;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Named {
    /// Where the system enters the program.
    Start,
    Inst(InstanceId),
    Static(StaticId),
    /// A text's address and length, as a `&string` argument has them.
    Text(String),
    Linker(LinkerSym),
    /// The function that every block calls in a program with probes, and a byte for
    /// each block.
    Probe,
    Probed,
}

/// Numbers things in the order they first come.
pub struct Table<T> {
    ids: HashMap<T, u32>,
    pub list: Vec<T>,
}

impl<T: Clone + Eq + Hash> Table<T> {
    fn new() -> Table<T> {
        Table {
            ids: HashMap::new(),
            list: Vec::new(),
        }
    }

    pub fn add(&mut self, item: T) -> u32 {
        let next = self.list.len() as u32;
        let id = *self.ids.entry(item.clone()).or_insert(next);
        if id == next {
            self.list.push(item);
        }
        id
    }
}

pub struct Symbols {
    pub named: Table<Named>,
    pub spans: Table<Span>,
}

impl Symbols {
    pub fn new() -> Symbols {
        Symbols {
            named: Table::new(),
            spans: Table::new(),
        }
    }

    pub fn sym(&mut self, named: Named) -> Sym {
        Sym(self.named.add(named))
    }

    pub fn loc(&mut self, span: Span) -> SrcLoc {
        SrcLoc(self.spans.add(span))
    }

    /// A function of the library that compiled code calls.
    pub fn helper(&mut self, m: &MonoProgram, item: LangItem) -> Result<Sym, String> {
        match m.helpers.get(&item) {
            Some(&i) => Ok(self.sym(Named::Inst(i))),
            None => Err(format!("the program has no `{item}`")),
        }
    }

    pub fn name(&self, m: &MonoProgram, sym: Sym) -> String {
        match &self.named.list[sym.index()] {
            Named::Inst(i) => inst_name(m, *i),
            Named::Static(s) => m.statics[*s].name.clone(),
            Named::Text(_) => format!("text.{}", sym.0),
            Named::Start => "_start".to_owned(),
            Named::Probe => "__probe".to_owned(),
            Named::Probed => "__probed".to_owned(),
            Named::Linker(LinkerSym::Start(s)) => format!("__{}_start", s.word()),
            Named::Linker(LinkerSym::End(s)) => format!("__{}_end", s.word()),
        }
    }
}

/// A function's name in listings and symbol tables. Its number tells it from others
/// of the name.
pub fn inst_name(m: &MonoProgram, i: InstanceId) -> String {
    format!("{}.{}", m.labels[i], i.0)
}
