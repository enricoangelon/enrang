#![forbid(unsafe_code)]

mod agree;
mod machine;
mod random;
mod rules;
mod shown;
mod support;
mod text;

use std::process::ExitCode;

use enrang_testkit::Harness;

fn main() -> ExitCode {
    let mut h = Harness::new("lir");
    text::register(&mut h);
    rules::register(&mut h);
    shown::register(&mut h);
    agree::register(&mut h);
    h.run()
}
