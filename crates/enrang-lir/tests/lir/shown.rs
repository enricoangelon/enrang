//! What the simplifier makes of small functions, and where the allocator puts their
//! values, as text: that the result does the same is for `agree`, and that it is worth
//! having is for whoever reads these.

use std::fs;
use std::path::PathBuf;

use enrang_lir::*;
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, golden, workspace_root};

use crate::support::{one, text};

fn files(dir: &str) -> Vec<(String, PathBuf)> {
    let dir = workspace_root()
        .join("crates/enrang-lir/tests/lir")
        .join(dir);
    let mut found: Vec<_> = (fs::read_dir(dir).expect("a directory"))
        .map(|e| e.expect("an entry").path())
        .map(|p| {
            (
                p.file_stem()
                    .expect("a name")
                    .to_string_lossy()
                    .into_owned(),
                p,
            )
        })
        .collect();
    found.sort();
    found
}

fn read(path: &PathBuf) -> LirFn {
    let f = one(&fs::read_to_string(path).expect("a function"));
    verify(&f).unwrap_or_else(|e| panic!("{}: {}", path.display(), e[0]));
    f
}

pub fn register(h: &mut Harness) {
    h.goldens("lir");
    for (name, path) in files("simplify") {
        h.case(format!("simplify/{name}"), move || {
            let mut f = read(&path);
            simplify(&mut f);
            verify(&f).expect("it is good");
            golden("lir", &format!("simplify/{name}.txt"), &text(&f))
        });
    }
    for (name, path) in files("places") {
        h.case(format!("places/{name}"), move || {
            let cc = resolve("x86_64-linux", &TargetOpts::default())
                .expect("a row")
                .0
                .cc;
            let f = read(&path);
            let a = allocate(&f, &cc, AllocMode::Linear);
            let mut out = String::new();
            for (v, loc) in a.locs.iter().enumerate() {
                let place = match loc {
                    Some(Loc::G(r)) => Phys::G(*r, Width::Q).name(),
                    Some(Loc::X(x)) => x.name().to_owned(),
                    Some(Loc::Spill(n)) => format!("word {n} of the frame"),
                    None => "nowhere".to_owned(),
                };
                out += &format!("v{v}: {place}\n");
            }
            let saved: Vec<String> = (a.saved.iter())
                .map(|&r| Phys::G(r, Width::Q).name())
                .collect();
            out += &format!("saved: {}\n", saved.join(", "));
            golden("lir", &format!("places/{name}.txt"), &out)
        });
    }
}
