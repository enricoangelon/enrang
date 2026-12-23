//! What can be seen only from outside a process: every exit status, and a panic.

use std::fs::OpenOptions;
use std::path::Path;
use std::process::{Command, Stdio};

use enrang_testkit::{Harness, TempDir, skip};

use crate::support::{CLI, ICE, finished, read, run_cli};

const RUN: [&str; 3] = ["run", "--vm", "main.en"];

/// A device every write to which fails.
const FULL: &str = "/dev/full";

/// A root file's code, without the doc comments that say which binary it is.
fn code_of(source: &str) -> String {
    source
        .lines()
        .filter(|line| !line.starts_with("//!"))
        .collect::<Vec<_>>()
        .join("\n")
}

pub fn register(h: &mut Harness) {
    h.case("process/the stand-in is the real main", || {
        assert_eq!(
            code_of(&read("crates/enrang-suite/src/bin/enrang-suite-cli.rs")),
            code_of(&read("crates/enrang-cli/src/main.rs"))
        );
    });
    h.case("process/the exit statuses a command gives today", || {
        let args =
            |list: &[&str]| -> Vec<String> { list.iter().map(|a| (*a).to_owned()).collect() };
        assert_eq!(run_cli(&args(&["--version"])).code, 0);
        assert_eq!(run_cli(&args(&["explain", "EN9999"])).code, 2);
        assert_eq!(run_cli(&args(&["build"])).code, 2);
        assert_eq!(run_cli(&args(&["check", "--bogus"])).code, 2);
        assert_eq!(
            run_cli(&args(&["fmt"])).code,
            0,
            "nothing on standard input"
        );
        assert_eq!(finished(&mut Command::new(ICE)).code, 3);
    });
    // Lost output is status 1 whatever the command; `cli-project` shows the others.
    if Path::new(FULL).exists() {
        h.case("process/lost output is exit status 1", || {
            let full = OpenOptions::new().write(true).open(FULL).expect("it opens");
            let mut command = Command::new(CLI);
            let ran = finished(command.arg("--version").stdout(Stdio::from(full)));
            assert_eq!(ran.code, 1, "{ran:?}");
        });
        // The command line the tests call directly holds a program's output back.
        h.case("process/a program's lost output is exit status 1", || {
            let full = OpenOptions::new().write(true).open(FULL).expect("it opens");
            let dir = TempDir::new("meta-lost");
            dir.write("main.en", "console.log(1);\nconsole.log(2);\n");
            let mut command = Command::new(CLI);
            let ran = finished(command.args(RUN).current_dir(dir.path()).stdout(full));
            assert_eq!(ran.code, 1, "{ran:?}");
            assert_eq!(ran.stderr.matches("cannot write to stdout").count(), 1);
        });
    } else {
        skip(FULL, 1, "no such device on this system");
    }
    h.case("process/a program ends when its reader is gone", || {
        let dir = TempDir::new("meta-reader");
        dir.write("main.en", "while (true) { console.log(1); }\n");
        let mut command = Command::new(CLI);
        command.args(RUN).current_dir(dir.path());
        let mut child = (command.stdout(Stdio::piped()).stderr(Stdio::piped()))
            .spawn()
            .expect("it starts");
        drop(child.stdout.take());
        let ran = child.wait_with_output().expect("it ends");
        assert_eq!(ran.status.code(), Some(0));
        assert_eq!(ran.stderr, b"");
    });
    #[cfg(unix)]
    h.case(
        "process/what the system gives that is no text, or nowhere",
        || {
            use std::os::unix::ffi::OsStrExt as _;
            let dir = TempDir::new("meta-system");
            let source = "import { fs, os } from \"os\";\n\
                          console.log([os.env(\"TEXT\")], fs.readFile(\"itself\"));\n";
            dir.write("main.en", source);
            std::os::unix::fs::symlink("itself", dir.path().join("itself")).expect("a link");
            let text = std::ffi::OsStr::from_bytes(b"\xE2\x82z\xFF");
            let mut command = Command::new(CLI);
            command.args(["run", "--vm", "-A", "main.en"]);
            let ran = finished(command.current_dir(dir.path()).env("TEXT", text));
            let found = ran.stdout.trim_end().strip_prefix("['\u{FFFD}z\u{FFFD}'] ");
            let code = found.and_then(|f| f.strip_prefix("Err { error: IoError.Other { code: "));
            // Too many links: 40 on Linux, 62 on macOS.
            assert!(code.is_some_and(|c| c != "0 } }"), "{ran:?}");
        },
    );
    h.case("process/a panic reports as an internal error and nothing else", || {
        let ran = finished(&mut Command::new(ICE));
        assert_eq!(ran.code, 3);
        assert_eq!(ran.stdout, "");
        assert_eq!(
            ran.stderr,
            "error: internal compiler error: a deliberate panic\nnote: this is a bug in enrang, not in your command\n"
        );
    });
    h.case(
        "process/a backtrace request changes nothing about a panic",
        || {
            let plain = finished(&mut Command::new(ICE));
            let with = finished(Command::new(ICE).env("RUST_BACKTRACE", "full"));
            assert_eq!(with, plain);
        },
    );
}
