//! The scenarios of `tests/build/`, `tests/run/` and `tests/testrun/` in this process, each against its
//! golden (M4 plan e.5 and e.9; `enrang-testkit` says what a scenario is).

use std::io;
use std::path::Path;

use enrang_cli::{Env, run_in};
use enrang_testkit::{Harness, Ran, golden, scenarios};

/// `args` in `dir`.
pub fn enrang(dir: &Path, args: &[String]) -> Ran {
    enrang_driver::interface::seal_files(dir).expect("the files of a scenario");
    let env = &mut Env {
        dir,
        stdin: &mut io::empty(),
        live: false,
        stdout_is_terminal: false,
    };
    let done = run_in(args, false, env);
    Ran {
        stdout: done.stdout,
        stderr: done.stderr,
        code: done.code.into(),
    }
}

pub fn register(h: &mut Harness) {
    for scenario in scenarios() {
        let (suite, name) = (scenario.suite, scenario.name.clone());
        h.case(format!("scenarios/{suite}/{name}"), move || {
            golden(suite, &format!("{name}.txt"), &scenario.play(&enrang))
        });
    }
}
