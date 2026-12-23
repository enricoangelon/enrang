use enrang_lir::{LirFn, Sym, parse, print};

/// Reads functions whose symbols are called `s0`, `s1` and so on.
pub fn read(text: &str) -> Result<Vec<LirFn>, String> {
    let mut sym = |name: &str| {
        let number = name.strip_prefix('s').and_then(|n| n.parse().ok());
        Sym(number.unwrap_or_else(|| panic!("`{name}` is no `s` and a number")))
    };
    parse(text, &mut sym)
}

pub fn one(text: &str) -> LirFn {
    let mut found = read(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(found.len(), 1);
    found.remove(0)
}

pub fn text(f: &LirFn) -> String {
    print(f, &|s| format!("s{}", s.0))
}
