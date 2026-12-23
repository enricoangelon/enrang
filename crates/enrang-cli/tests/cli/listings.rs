//! `enrang build --emit=lir` and `--emit=asm`, which print the program and write no
//! file. The corpus has `as` read the listing of every program (`listed` in
//! `crates/enrang-suite/tests/corpus/main.rs`), so here is only what the command does.

use std::fs;

use enrang_testkit::{Harness, TempDir};

use crate::support::{enrang_in, strings};

const PROGRAM: &str = r#"console.log(twice(21));
private function twice(n: int): int { return n * 2; }
"#;

pub fn register(h: &mut Harness) {
    for (what, first, parts) in [
        // The first function of either is where the system enters.
        ("lir", "fn ", &["fn twice."][..]),
        (
            "asm",
            ".intel_syntax noprefix\n\n\"_start\":\n  xor ebp, ebp\n",
            &["\"twice.", "  syscall\n", "\n  ret\n"],
        ),
    ] {
        h.case(format!("listings/{what}"), move || {
            let dir = TempDir::new("listings");
            fs::write(dir.path().join("a.en"), PROGRAM).expect("a program");
            let emit = format!("--emit={what}");
            let ran = enrang_in(dir.path(), &strings(&["build", &emit, "a.en"]));
            assert_eq!((ran.code, ran.stderr.as_str()), (0, ""));
            assert!(ran.stdout.starts_with(first), "{}", &ran.stdout[..200]);
            for part in parts {
                assert!(ran.stdout.contains(part), "no {part:?} in it");
            }
            let left = fs::read_dir(dir.path()).expect("the directory").count();
            assert_eq!(left, 1, "it wrote a file");
        });
    }
}
