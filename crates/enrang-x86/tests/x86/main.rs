#![forbid(unsafe_code)]

mod bytes;
mod decode;
mod fixups;
mod gas;
mod inline;
mod instances;
mod levels;
mod listing;
mod refuse;
mod relax;
mod shapes;
mod table;
mod text;

use std::process::ExitCode;

use enrang_testkit::Harness;

fn main() -> ExitCode {
    let mut h = Harness::new("x86");
    table::register(&mut h);
    bytes::register(&mut h);
    refuse::register(&mut h);
    levels::register(&mut h);
    relax::register(&mut h);
    fixups::register(&mut h);
    decode::register(&mut h);
    inline::register(&mut h);
    shapes::register(&mut h);
    listing::register(&mut h);
    h.run()
}
