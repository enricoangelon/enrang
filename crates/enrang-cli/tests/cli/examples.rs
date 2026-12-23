//! The programs of `examples/`, each run as its README says: the bytes beside a program
//! are what it prints, every file is as `enrang fmt` writes it, and a program whose
//! command a later milestone brings passes `check`.

use std::fs;
use std::path::{Path, PathBuf};

use enrang_testkit::{Harness, TempDir, copy_files, workspace_root};

use crate::scenarios::enrang;
use crate::support::strings;

fn dir() -> PathBuf {
    workspace_root().join("examples")
}

fn text(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The programs directly inside `examples/<folder>`, by name, test parts aside.
fn programs(folder: &str) -> Vec<String> {
    let entries = fs::read_dir(dir().join(folder)).expect("a directory");
    let mut names: Vec<String> = entries
        .map(|e| e.expect("an entry").file_name().into_string())
        .map(|name| name.expect("a UTF-8 name"))
        .filter(|name| name.ends_with(".en") && !name.ends_with(".test.en"))
        .collect();
    names.sort();
    names
}

/// `args` in `examples/<folder>` print `stdout` and `stderr` and end with `code`.
fn prints(folder: &str, args: &[&str], code: i32, stdout: &str, stderr: &str) {
    let ran = enrang(&dir().join(folder), &strings(args));
    assert_eq!(ran.stderr, stderr, "{args:?}: what stderr gets");
    assert_eq!(ran.stdout, stdout, "{args:?}: what stdout gets");
    assert_eq!(ran.code, code, "{args:?}: the status");
}

pub fn register(h: &mut Harness) {
    for name in programs("") {
        h.case(
            format!("examples/{name}: prints its `.stdout`"),
            move || {
                let want = text(&dir().join(&name).with_extension("stdout"));
                let in_the_vm = [
                    ["run", "--vm", "--layout=vm64", &name],
                    ["run", "--vm", "--layout=vm32", &name],
                ];
                prints("", &["run", &name], 0, &want, "");
                for args in in_the_vm {
                    prints("", &args, 0, &want, "");
                }
            },
        );
    }
    for name in programs("mistakes") {
        h.case(
            format!("examples/mistakes/{name}: `check` prints its `.stderr`"),
            move || {
                let want = text(&dir().join("mistakes").join(&name).with_extension("stderr"));
                prints("mistakes", &["check", &name], 1, "", &want);
            },
        );
    }
    h.case("examples/testing: the tests pass", || {
        // The runner writes which tests failed beside them.
        let at = TempDir::new("example");
        copy_files(&dir().join("testing"), at.path());
        let ran = enrang(at.path(), &strings(&["test", "--ci", "inventory.test.en"]));
        let want = text(&dir().join("testing/inventory.test.stdout"));
        assert_eq!((ran.stdout, ran.stderr), (want, String::new()));
        assert_eq!(ran.code, 0);
    });
    h.case("examples/hot-reload and kernel: `check` passes", || {
        prints("hot-reload", &["check", "server.en"], 0, "", "");
        let kernel = ["check", "--target=i386-none", "family-pc.en"];
        prints("kernel", &kernel, 0, "", "");
    });
    h.case("examples: every folder is tested here", || {
        let folders = ["hot-reload", "kernel", "mistakes", "testing"];
        let entries = fs::read_dir(dir()).expect("a directory");
        for entry in entries.map(|e| e.expect("an entry")) {
            let name = entry.file_name().into_string().expect("a UTF-8 name");
            if entry.path().is_dir() {
                assert!(folders.contains(&name.as_str()), "`{name}` has no test");
            }
        }
        for (folder, programs_there) in [("hot-reload", 1), ("kernel", 1), ("testing", 1)] {
            assert_eq!(programs(folder).len(), programs_there, "in `{folder}`");
        }
    });
    h.case("examples: written as `enrang fmt` writes them", || {
        // One mistake is a file that doesn't parse, which `fmt` leaves alone.
        let mut args = strings(&["fmt", "--check", "testing", "hot-reload", "kernel"]);
        args.extend(programs(""));
        let mistakes = programs("mistakes").into_iter();
        let parse = mistakes.filter(|name| name != "typescript-habits.en");
        args.extend(parse.map(|name| format!("mistakes/{name}")));
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        prints("", &args, 0, "", "");
    });
}
