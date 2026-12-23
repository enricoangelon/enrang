//! Which paths a grant covers (DEV_RUNTIME 3): a link leads where it leads, also when
//! nothing is there yet.

use std::os::unix::fs::symlink;
use std::path::PathBuf;

use enrang_testkit::{Harness, TempDir};
use enrang_vm::caps::{Answer, canonical, may_open};
use enrang_vm::{Grant, Scope};

/// A project with a folder `in` that is granted, but for `in/secret`, and one that
/// is not.
fn project() -> TempDir {
    let dir = TempDir::new("caps");
    for name in ["in/file", "in/inner/file", "in/secret/file", "out/file"] {
        dir.write(name, "x");
    }
    let links = [
        ("in/to-file", "file"),
        ("in/to-out", "../out"),
        ("in/to-secret", "secret"),
        ("in/new-inside", "inner/new"),
        ("in/new-outside", "../out/new"),
        ("in/new-far", "/nowhere/new"),
        ("in/twice", "new-outside"),
        ("in/itself", "itself"),
        ("out/back", "../in"),
    ];
    for (name, to) in links {
        symlink(to, dir.path().join(name)).expect("a link");
    }
    dir
}

const PATHS: &[(&str, Option<Answer>)] = &[
    ("in/file", Some(Answer::Allowed)),
    ("in/new", Some(Answer::Allowed)),
    ("in/no/such/folder", Some(Answer::Allowed)),
    ("in", Some(Answer::Allowed)),
    ("in/inner/../file", Some(Answer::Allowed)),
    ("in/to-file", Some(Answer::Allowed)),
    ("in/new-inside", Some(Answer::Allowed)),
    ("out/back/file", Some(Answer::Allowed)),
    ("out/file", Some(Answer::NotAllowed)),
    ("in/../out/file", Some(Answer::NotAllowed)),
    ("in/to-out/file", Some(Answer::NotAllowed)),
    ("in/to-out/new", Some(Answer::NotAllowed)),
    ("in/to-out/no/new", Some(Answer::NotAllowed)),
    ("in/new-outside", Some(Answer::NotAllowed)),
    ("in/new-far", Some(Answer::NotAllowed)),
    ("in/twice", Some(Answer::NotAllowed)),
    ("inside", Some(Answer::NotAllowed)),
    ("in/secret/file", Some(Answer::Denied)),
    ("in/secret/new", Some(Answer::Denied)),
    ("in/to-secret/new", Some(Answer::Denied)),
    // Nowhere: a `..` out of what does not exist, and a link to itself.
    ("in/no/../../out/file", None),
    ("in/itself", None),
];

pub fn register(h: &mut Harness) {
    for &(path, want) in PATHS {
        h.case(format!("caps/{path}"), move || {
            let dir = project();
            let only = |name: &str| Scope::Only(vec![name.to_owned()]);
            let grant = Grant {
                allow: only("in"),
                deny: only("in/secret"),
            };
            let found: Option<PathBuf> = canonical(&dir.path().join(path));
            let answer = found.map(|p| may_open(&grant, dir.path(), &p));
            assert_eq!(answer, want);
        });
    }
}
