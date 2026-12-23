//! The runner as a library (TESTING 4.1): what the threads and the order of a run must
//! not change. What it reports is tested from the command line, by the scenarios of
//! `tests/testrun/`.

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;

use enrang_target::{TargetOpts, TargetSpec, resolve};
use enrang_testkit::{Harness, TempDir, workspace_root};
use enrang_testrun::{Cell, Problem, Report, Reporter, TestConfig, run};
use enrang_vm::Scope;

fn row(name: &str) -> Arc<TargetSpec> {
    Arc::new(resolve(name, &TargetOpts::default()).expect("a row").0)
}

/// The run `enrang test --ci` makes in `dir`, on one thread.
fn config(dir: PathBuf) -> TestConfig {
    TestConfig {
        dir,
        paths: Vec::new(),
        filter: None,
        only_failed: false,
        bail: false,
        cells: vec![Cell {
            target: row("vm64"),
            native: None,
            flags: String::new(),
        }],
        snippets: row("x86_64-linux"),
        oracle: false,
        fuel: None,
        time: Duration::from_secs(10),
        strict: false,
        reporter: Reporter::Pretty,
        update: false,
        ci: true,
        allow_read: Scope::None,
        allow_write: Scope::None,
        jobs: 1,
        shuffle: None,
        color_blocks: false,
        color: false,
        json: false,
        again: String::new(),
    }
}

fn report(cfg: &TestConfig) -> Report {
    match run(cfg) {
        Ok(report) => report,
        Err(Problem::Refused(text) | Problem::Internal(text)) => panic!("{text}"),
    }
}

/// A project with the must-fail files, and one that does not compile.
fn project() -> TempDir {
    let dir = TempDir::new("testrun");
    let from = workspace_root().join("tests/testrun/must-fail");
    for file in fs::read_dir(from).expect("the must-fail files") {
        let file = file.expect("an entry");
        let name = file.file_name().into_string().expect("a UTF-8 name");
        dir.write(&name, &fs::read_to_string(file.path()).expect("a file"));
    }
    dir.write(
        "broken.test.en",
        "test(\"broken\", () => { nothing(); });\n",
    );
    dir
}

fn main() -> ExitCode {
    let mut h = Harness::new("testrun");
    h.case("a run reports the same on any number of threads", || {
        let dir = project();
        let one = report(&config(dir.path().to_owned()));
        assert!(
            one.failed && one.stderr.contains("EN0301"),
            "{}",
            one.stderr
        );
        for jobs in [2, 16] {
            let mut cfg = config(dir.path().to_owned());
            cfg.jobs = jobs;
            let many = report(&cfg);
            assert_eq!(many.stdout, one.stdout, "{jobs} threads");
            assert_eq!(many.stderr, one.stderr, "{jobs} threads");
        }
    });
    h.case("a run reports the same in any order", || {
        let dir = project();
        let given = report(&config(dir.path().to_owned()));
        for seed in [0, 1, u64::MAX] {
            let mut cfg = config(dir.path().to_owned());
            cfg.shuffle = Some(seed);
            assert_eq!(report(&cfg).stdout, given.stdout, "seed {seed}");
        }
    });
    h.case(
        "a test sees nothing another one wrote, and leaves nothing",
        || {
            let dir = TempDir::new("testrun");
            let test = |n: usize| {
                format!(
                    "test(\"{n}\", (): Result<void> => {{\n  \
                   const path = `${{os.env(&\"TMPDIR\") ?? \"\"}}/isolated`;\n  \
                   expect(fs.readFile(&path)).toBeErr(fs.IoError.NotFound);\n  \
                   fs.writeFile(&path, &\"{n}\")?;\n  \
                   expect(fs.readFile(&path)?).toBe(\"{n}\");\n}});\n\n"
                )
            };
            let tests: String = (0..40).map(test).collect();
            let text = format!("import {{ fs, os }} from \"os\";\n\n{tests}");
            dir.write("files.test.en", &text);
            let mut cfg = config(dir.path().to_owned());
            cfg.jobs = 8;
            let done = report(&cfg);
            assert!(!done.failed, "{}{}", done.stdout, done.stderr);
            // The other cases of this suite have theirs, in which nothing is named so.
            let ours = format!("enrang-test-{}-", std::process::id());
            let temp = fs::read_dir(std::env::temp_dir()).expect("the temporary directory");
            let mut left = (temp.filter_map(|e| Some(e.ok()?.path())))
                .filter(|p| {
                    p.file_name()
                        .is_some_and(|n| n.to_string_lossy().starts_with(&ours))
                })
                .filter(|p| p.join("isolated").exists());
            assert_eq!(left.next(), None);
        },
    );
    h.run()
}
