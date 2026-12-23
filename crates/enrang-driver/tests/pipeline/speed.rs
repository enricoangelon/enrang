//! How fast the VM runs (DEV_RUNTIME 1, TESTING 23's M4 row): the five programs of
//! `tests/speed/`, each beside a Rust twin that prints the same. The twin at
//! `-C opt-level=0` stands in for our own unoptimised code, which is not there before
//! M5; the parts of it that come from Rust's `std` are optimised all the same.
//!
//! It runs only when asked, with nothing else running, and writes the record:
//!
//! ```text
//! ENRANG_BENCH=1 cargo test --release -p enrang-driver --test pipeline speed/
//! ```

use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;
use std::time::{Duration, Instant};

use enrang_driver::vm::{Io, Limits, RunUntil, Vm, VmConfig, VmEvent, prepare};
use enrang_driver::{Root, Session, build, check};
use enrang_target::{TargetOpts, resolve};
use enrang_testkit::{Harness, TempDir, skip, workspace_root};

const PROGRAMS: [&str; 5] = ["calls", "sort", "strings", "trees", "closures"];
const RECORD: &str = "evidence/vm-speed.json";
/// The best of so many runs is the one the machine disturbed least.
const RUNS: usize = 5;

struct Speed {
    stdout: String,
    statements: u64,
    time: Duration,
}

/// Runs `tests/speed/<name>.en`, without what compiling it takes.
fn on_the_vm(name: &str) -> Speed {
    let target = Arc::new(resolve("vm64", &TargetOpts::default()).expect("a row").0);
    let mut session = Session::new();
    let dir = workspace_root().join("tests/speed");
    let file = format!("{name}.en");
    let Ok(checked) = check(&mut session, &dir, Path::new(&file), target) else {
        panic!("{file} does not compile");
    };
    let root = Root::Start(checked.program.entry);
    let program = build(&mut session, &checked, root).expect("a program");
    let prepared = prepare(&program);
    let runs = (0..RUNS).map(|_| {
        let config = VmConfig {
            limits: Limits {
                fuel: Some(u64::MAX),
                ..Limits::default()
            },
            io: Io::Captured { stdin: Vec::new() },
            ..VmConfig::default()
        };
        let mut vm = Vm::new(prepared.clone(), config);
        let start = Instant::now();
        let event = vm.run(RunUntil::Exit);
        let time = start.elapsed();
        assert!(matches!(event, VmEvent::Exited(0)), "{file}: {event:?}");
        Speed {
            stdout: String::from_utf8_lossy(&vm.output().stdout).into_owned(),
            statements: vm.fuel_used(),
            time,
        }
    });
    runs.min_by_key(|run| run.time).expect("a run")
}

/// What the Rust twin prints, and the time it says it took.
fn in_rust(name: &str, dir: &TempDir) -> (String, Duration) {
    let made = dir.join(name);
    let built = Command::new("rustc")
        .args(["--edition", "2024", "-C", "opt-level=0", "-o"])
        .arg(&made)
        .arg(workspace_root().join(format!("tests/speed/{name}.rs")))
        .status();
    assert!(built.is_ok_and(|s| s.success()), "rustc on {name}.rs");
    let runs = (0..RUNS).map(|_| {
        let out = Command::new(&made).output().expect("the twin runs");
        let time = String::from_utf8_lossy(&out.stderr).trim().parse();
        (
            String::from_utf8_lossy(&out.stdout).into_owned(),
            Duration::from_nanos(time.expect("its time")),
        )
    });
    runs.min_by_key(|run| run.1).expect("a run")
}

pub fn register(h: &mut Harness) {
    if env::var_os("ENRANG_BENCH").is_none() {
        skip("speed", PROGRAMS.len(), "ENRANG_BENCH is unset");
        return;
    }
    h.case("speed/the record", || {
        assert!(!cfg!(debug_assertions), "measure with `--release`");
        let dir = TempDir::new("speed");
        let mut rows = Vec::new();
        for name in PROGRAMS {
            let vm = on_the_vm(name);
            let (stdout, native) = in_rust(name, &dir);
            assert_eq!(vm.stdout, stdout, "{name} and its twin");
            let second = vm.statements as f64 / vm.time.as_secs_f64();
            let mut row = format!("    {{ \"name\": \"{name}\"");
            let _ = write!(row, ", \"statements\": {}", vm.statements);
            let _ = write!(row, ", \"statements_per_second\": {second:.0}");
            let _ = write!(row, ", \"vm_us\": {}", vm.time.as_micros());
            let _ = write!(row, ", \"rust_o0_us\": {}", native.as_micros());
            let ratio = vm.time.as_secs_f64() / native.as_secs_f64();
            let _ = write!(row, ", \"ratio\": {ratio:.1} }}");
            rows.push(row);
        }
        let text = format!(
            "{{\n  \"row\": \"vm64\",\n  \"programs\": [\n{}\n  ]\n}}\n",
            rows.join(",\n")
        );
        println!("{text}");
        let path = workspace_root().join(RECORD);
        fs::create_dir_all(path.parent().expect("evidence")).expect("evidence");
        fs::write(path, text).expect("the record");
    });
}
