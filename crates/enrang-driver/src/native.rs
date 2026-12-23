//! A concrete program as an executable file (ARCHITECTURE 11): machine code, one link,
//! and the bytes of the format.

use enrang_codegen::{generate, listing};
use enrang_diag::{Aborted, Code, DiagCtx, Diagnostic, EntryKind};
use enrang_format::write_elf64;
use enrang_link::{LinkError, SPAN_MAX, link};
use enrang_mono::MonoProgram;

use crate::{CheckError, Internal};

pub use enrang_codegen::{CodegenOptions, Listing, probe_at};
pub use enrang_lir::AllocMode;

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeOptions {
    pub code: CodegenOptions,
    /// Whether to add a symbol table, for other tools to read.
    pub symbols: bool,
}

/// The executable that `program`, which was made for a native target, is. One that is
/// too large is EN0435 (SPEC 11), reported to `dcx`.
pub fn executable(
    program: &MonoProgram,
    options: &NativeOptions,
    dcx: &mut DiagCtx,
) -> Result<Vec<u8>, CheckError> {
    let internal = |text| CheckError::Internal(Internal(text));
    let object = generate(program, &options.code).map_err(internal)?;
    let image = link(&object, &program.target).map_err(|error| match error {
        LinkError::TooLarge { most, .. } => {
            let target = program.target.name;
            let text = format!("the program is too large for `{target}`");
            let note = format!(
                "it can take {SPAN_MAX} bytes, and `{}`, its largest part, takes {}",
                most.0, most.1
            );
            dcx.emit(Diagnostic::spanless(Code::EN0435, text).with_entry(EntryKind::Note, note));
            CheckError::Aborted(Aborted)
        }
        LinkError::OutOfReach { .. } => internal(error.to_string()),
    })?;
    Ok(write_elf64(&image, options.symbols))
}

/// What `--emit=lir` and `--emit=asm` print.
pub fn listed(
    program: &MonoProgram,
    options: &NativeOptions,
    of: Listing,
) -> Result<String, Internal> {
    listing(program, &options.code, of).map_err(Internal)
}
