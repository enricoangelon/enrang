//! Faults, panics and their reports (M4 plan c.5, c.6; D:106-124).

use std::fmt::Write as _;

use enrang_base::{SourceMap, Span};

/// What a memory or value check found (D:110-124).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FaultKind {
    UseAfterFree,
    DoubleFree,
    BadFree,
    OutOfBounds,
    UninitialisedRead,
    BadFunctionPointer,
    Misaligned,
    InvalidValue,
    WildPointer,
    WriteToRodata,
    BadHostPointer,
    Aliasing,
    /// Raised by the test runner and the corpus once a run has ended.
    Leak,
    /// A form valid `Mono` MIR never reaches: a bug of the compiler.
    Internal,
}

impl FaultKind {
    pub const ALL: [FaultKind; 14] = [
        FaultKind::UseAfterFree,
        FaultKind::DoubleFree,
        FaultKind::BadFree,
        FaultKind::OutOfBounds,
        FaultKind::UninitialisedRead,
        FaultKind::BadFunctionPointer,
        FaultKind::Misaligned,
        FaultKind::InvalidValue,
        FaultKind::WildPointer,
        FaultKind::WriteToRodata,
        FaultKind::BadHostPointer,
        FaultKind::Aliasing,
        FaultKind::Leak,
        FaultKind::Internal,
    ];

    pub fn name(self) -> &'static str {
        match self {
            FaultKind::UseAfterFree => "use after free",
            FaultKind::DoubleFree => "double free",
            FaultKind::BadFree => "bad free",
            FaultKind::OutOfBounds => "out of bounds",
            FaultKind::UninitialisedRead => "uninitialised read",
            FaultKind::BadFunctionPointer => "bad function pointer",
            FaultKind::Misaligned => "misaligned",
            FaultKind::InvalidValue => "invalid value",
            FaultKind::WildPointer => "wild pointer",
            FaultKind::WriteToRodata => "write to read-only data",
            FaultKind::BadHostPointer => "bad host pointer",
            FaultKind::Aliasing => "aliasing",
            FaultKind::Leak => "leak",
            FaultKind::Internal => "internal",
        }
    }
}

/// A failed check, before the interpreter says where it happened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    pub kind: FaultKind,
    pub message: String,
    pub allocated: Option<Span>,
    pub freed: Option<Span>,
    /// Where the borrow of an aliasing fault was made, and what ended it.
    pub borrowed: Option<Span>,
    pub ended: Option<Span>,
}

impl Fault {
    pub fn new(kind: FaultKind, message: String) -> Fault {
        Fault {
            kind,
            message,
            allocated: None,
            freed: None,
            borrowed: None,
            ended: None,
        }
    }

    pub fn internal(message: impl Into<String>) -> Fault {
        Fault::new(FaultKind::Internal, message.into())
    }
}

/// One user frame of a stack: the function, and where it is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameLine {
    pub function: String,
    pub at: Span,
}

/// A panic with the user frames it happened in, innermost first ([D36]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PanicReport {
    pub message: String,
    pub stack: Vec<FrameLine>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmFault {
    pub fault: Fault,
    pub stack: Vec<FrameLine>,
    /// The program has no `unsafe` of its own, so the fault is a bug in the
    /// compiler or its library (D:108).
    pub soundness: bool,
}

/// `file:line:col` of a span's start.
pub fn at(map: &SourceMap, span: Span) -> String {
    if span.is_dummy() {
        return "?".to_owned();
    }
    let file = map.file_of(span.lo);
    let loc = map.loc(span.lo);
    format!("{}:{}:{}", file.path.display(), loc.line, loc.col)
}

/// The frames of a long stack that are shown, from each of its ends.
const INNERMOST: usize = 20;
const OUTERMOST: usize = 4;

/// A line for each frame, innermost first, with the middle of a long stack counted.
pub fn stack_lines(map: &SourceMap, frames: &[FrameLine]) -> Vec<String> {
    let line = |f: &FrameLine| format!("{} ({})", f.function, at(map, f.at));
    let hidden = frames.len().saturating_sub(INNERMOST + OUTERMOST);
    if hidden < 2 {
        return frames.iter().map(line).collect();
    }
    let mut out: Vec<String> = frames[..INNERMOST].iter().map(line).collect();
    out.push(format!("... {hidden} more"));
    out.extend(frames[INNERMOST + hidden..].iter().map(line));
    out
}

/// Where a stack's innermost frame is, as the line under a message.
pub fn arrow(map: &SourceMap, frames: &[FrameLine]) -> String {
    let first = frames.first();
    first.map_or(String::new(), |f| format!("  --> {}\n", at(map, f.at)))
}

/// The stack, as the last lines of a message.
pub fn trace(map: &SourceMap, frames: &[FrameLine]) -> String {
    let lines = stack_lines(map, frames);
    format!("stack:\n  {}\n", lines.join("\n  "))
}

impl PanicReport {
    /// SPEC 9.1's report (S:1478-1494).
    pub fn render(&self, map: &SourceMap) -> String {
        let (at, trace) = (arrow(map, &self.stack), trace(map, &self.stack));
        format!("panic: {}\n{at}{trace}", self.message)
    }
}

impl VmFault {
    pub fn render(&self, map: &SourceMap) -> String {
        let mut out = format!(
            "fault: {}: {}\n",
            self.fault.kind.name(),
            self.fault.message
        );
        out.push_str(&arrow(map, &self.stack));
        for (what, span) in [
            ("allocated", self.fault.allocated),
            ("freed", self.fault.freed),
            ("borrowed", self.fault.borrowed),
            ("the borrow ended", self.fault.ended),
        ] {
            if let Some(span) = span.filter(|s| !s.is_dummy()) {
                let _ = writeln!(out, "   = note: {what} here: {}", at(map, span));
            }
        }
        out.push_str(&trace(map, &self.stack));
        if self.soundness {
            out.push_str(
                "   = note: this program has no `unsafe` code, so this is a soundness bug in \
                 the compiler or its library\n",
            );
        }
        out
    }
}
