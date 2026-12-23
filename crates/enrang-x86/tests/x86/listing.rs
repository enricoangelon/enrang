//! Finished code as text (`CodeBlob::text`): `as` reads each line as the instruction it
//! was printed for.

use enrang_testkit::Harness;
use enrang_x86::{Assembler, InlineOptions, Mode, Names, SymbolRef, forms, parse_inline};

use crate::bytes::EVERYTHING;
use crate::gas;
use crate::instances::of_form;

const NAMES: Names = Names {
    symbol: &|s: SymbolRef| format!("\"s.{}\"", s.0),
    places: ".L",
};

/// Every instruction of the encoder's own tests, each on a line of its own. Only 64-bit
/// programs have a listing yet: in the other modes a line would have to say when an
/// address has the other mode's size.
fn every_form() -> Result<(), String> {
    let mode = Mode::M64;
    let mut made = Vec::new();
    for form in forms().iter().filter(|form| form.valid_in(mode)) {
        for instance in of_form(form, mode) {
            let mut code = Assembler::new(mode, EVERYTHING);
            if code.emit(instance.m, &instance.ops).is_ok() {
                let blob = code.finish();
                made.push((blob.text(&NAMES), blob.bytes));
            }
        }
    }
    let lines: Vec<String> = made.iter().map(|m| m.0.trim_end().to_owned()).collect();
    let run = gas::assemble(true, None, &gas::directives(mode), &lines, None);
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
    let wrong: Vec<String> = (made.iter().zip(run.outcomes))
        .filter(|((_, bytes), outcome)| outcome.as_ref() != Ok(bytes))
        .map(|((text, bytes), outcome)| format!("{text}    {bytes:02x?}, not {outcome:02x?}"))
        .collect();
    match wrong.is_empty() {
        true => Ok(()),
        false => {
            let first = wrong[..wrong.len().min(12)].join("\n");
            Err(format!(
                "{} of {} differ:\n{first}",
                wrong.len(),
                made.len()
            ))
        }
    }
}

/// What an `asm` has of data is bytes, and a place inside them starts another line.
fn data() {
    let options = InlineOptions {
        naked: true,
        ..InlineOptions::new(Mode::M64, EVERYTHING)
    };
    let text = "jmp on; db 1, 2; on: dw 0x0403; lock inc dword ptr [rax]; jmp on";
    let code = parse_inline(text, &options).expect("a sound text");
    let mut asm = Assembler::new(Mode::M64, EVERYTHING);
    asm.inline(&code);
    let blob = asm.finish();
    let want = "  jmp .L0
  .byte 0x01, 0x02
.L0:
  .byte 0x03, 0x04
  lock inc dword ptr [rax]
  jmp .L0
";
    assert_eq!(blob.text(&NAMES), want);
}

pub fn register(h: &mut Harness) {
    h.case("listing/every form", every_form);
    h.case("listing/data", data);
}
