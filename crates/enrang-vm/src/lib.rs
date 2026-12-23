//! The VM (DEV_RUNTIME 2-4, D:26-202; M4 plan c): runs a [`MonoProgram`] and checks
//! every memory access as it goes, so a program with no `unsafe` that faults has
//! found a bug in the compiler or its library.
//!
//! [`prepare`] makes the program's code and its image of statics and function
//! addresses once; every [`Vm`] of it starts from a copy of that image.

#![forbid(unsafe_code)]

use std::path::PathBuf;
use std::sync::Arc;

use enrang_base::{IdVec, Idx, SourceMap, Span};
use enrang_mir::InstanceId;
use enrang_mono::{MonoProgram, Reloc, TestEntry};

pub mod arith;
pub mod caps;
pub mod code;
pub mod faults;
mod host;
mod interp;
mod intrinsics;
pub mod memory;
pub mod oracle;
mod predecode;

pub use caps::{Capabilities, Grant, Scope};
pub use faults::{Fault, FaultKind, FrameLine, PanicReport, VmFault};
pub use host::{HostFn, Output};

use interp::{Machine, Stop, Value};
use memory::{Kind, Memory, Val};

/// A program ready to run: `Send + Sync`, so every thread of `enrang test` shares it.
pub struct PreparedProgram {
    codes: Vec<code::Code>,
    /// The memory every run starts with: each function's address, then the statics.
    image: Memory,
    host: Vec<Option<HostFn>>,
    host_names: Vec<String>,
    entry: Option<InstanceId>,
    tests: Vec<TestEntry>,
    pub map: Arc<SourceMap>,
    user_unsafe: bool,
    ptr: u64,
    block_count: u32,
}

impl PreparedProgram {
    fn pointer(&self) -> code::Num {
        code::Num::Ptr {
            bits: self.ptr as u8 * 8,
        }
    }
}

/// Predecodes `m` (D:62).
pub fn prepare(m: &MonoProgram) -> Arc<PreparedProgram> {
    let ptr = m.ptr();
    let mut image = Memory::new(ptr);
    let make = |image: &mut Memory, kind, size, align| {
        let at = image.alloc(kind, size, align, Span::DUMMY);
        at.expect("room for the program's own statics")
    };
    let functions: Vec<_> = (m.bodies.indices())
        .map(|i| make(&mut image, Kind::Fn(i), 0, 16))
        .collect();
    // Each static is written before it becomes read-only.
    let mut statics = Vec::new();
    for s in m.statics.iter() {
        statics.push(match s.fixed {
            // As an address made from a number: the VM has nothing there.
            Some(at) => Val::int(at).ptr(),
            None => make(&mut image, Kind::Static, s.bytes.len() as u64, s.align),
        });
    }
    for (s, &at) in m.statics.iter().zip(&statics) {
        if s.fixed.is_some() {
            continue;
        }
        let wrote = image.write_bytes(at, &s.bytes);
        wrote.expect("a static of its own size");
        for &(offset, reloc) in &s.relocs {
            let to = match reloc {
                Reloc::Static(t) => statics[t.index()],
                Reloc::Inst(i) => functions[i.index()],
            };
            let wrote = image.store(at.add(u64::from(offset)), ptr, 1, Val::from(to));
            wrote.expect("an address inside its static");
        }
        if s.rodata {
            image.freeze(at);
        }
    }
    let at = predecode::Addresses { statics, functions };
    let mut codes = Vec::new();
    let mut block_count = 0;
    for i in m.bodies.indices() {
        codes.push(predecode::predecode(m, &at, i, block_count));
        block_count += m.bodies[i].body.blocks.len() as u32;
    }
    Arc::new(PreparedProgram {
        codes,
        image,
        host: m.host_names.iter().map(|n| HostFn::named(n)).collect(),
        host_names: m.host_names.clone(),
        entry: m.entry,
        tests: m.tests.clone(),
        map: Arc::clone(&m.map),
        user_unsafe: m.user_unsafe,
        ptr,
        block_count,
    })
}

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum VmAllocator {
    /// Each block is an allocation of the VM's, so every misuse is caught.
    #[default]
    Host,
    /// The library's `FreeListHeap` over regions of the VM's.
    Enrang,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Bytes of the heap, the frames and the statics together.
    pub max_memory: u64,
    pub max_stack: u64,
    pub fuel: Option<u64>,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_memory: 1 << 30,
            max_stack: 8 << 20,
            fuel: None,
        }
    }
}

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum StartAt {
    /// The `Start` shim.
    #[default]
    Entry,
    /// Test `index` of the program's, on element `case` of a `test.each`.
    Test { index: usize, case: u64 },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Io {
    /// The process's own streams.
    #[default]
    Real,
    /// Kept for [`Vm::output`].
    Captured { stdin: Vec<u8> },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VmConfig {
    pub allocator: VmAllocator,
    pub oracle: bool,
    pub limits: Limits,
    pub caps: Capabilities,
    pub start: StartAt,
    /// The program's arguments.
    pub args: Vec<String>,
    pub io: Io,
    /// The variables `os.env` may be granted.
    pub env: Vec<(String, String)>,
    /// What the program's paths and the grants' are relative to, when it is not the
    /// process's own directory.
    pub dir: PathBuf,
}

/// How a run ended, or why it paused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmEvent {
    Exited(i32),
    Panicked(PanicReport),
    Fault(VmFault),
    OutOfFuel,
    /// [`RunUntil::Fuel`]'s units are used.
    Paused,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum RunUntil {
    Exit,
    Fuel(u64),
}

/// The heap of a run: the blocks it made, and what it left behind.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct AllocCounters {
    pub made: u64,
    pub blocks: u64,
    pub bytes: u64,
}

pub struct Vm {
    m: Machine,
    /// Why the entry could not start.
    failed: Option<Stop>,
}

impl Vm {
    pub fn new(p: Arc<PreparedProgram>, cfg: VmConfig) -> Vm {
        let start = match cfg.start {
            StartAt::Entry => p.entry.map(|i| (i, Vec::new())),
            StartAt::Test { index, case } => {
                (p.tests.get(index)).map(|t| (t.run, vec![(1, Value::Scalar(Val::int(case)))]))
            }
        };
        let mut m = Machine::new(Arc::clone(&p), cfg);
        let failed = match start {
            Some((inst, mut args)) => m.enter(&p, inst, &mut args).err(),
            None => Some(Stop::Fault(Fault::internal("nothing to start"))),
        };
        Vm { m, failed }
    }

    pub fn run(&mut self, until: RunUntil) -> VmEvent {
        let stop = match (self.failed.take(), until) {
            (Some(stop), _) => stop,
            (None, RunUntil::Exit) => self.m.run(None),
            (None, RunUntil::Fuel(n)) => self.m.run(Some(n)),
        };
        match stop {
            Stop::Exit(code) => VmEvent::Exited(code),
            Stop::Panic(message) => VmEvent::Panicked(PanicReport {
                message,
                stack: self.m.user_stack(),
            }),
            Stop::Fault(fault) => VmEvent::Fault(VmFault {
                fault,
                stack: self.m.user_stack(),
                soundness: !self.m.prog.user_unsafe,
            }),
            Stop::OutOfFuel => VmEvent::OutOfFuel,
            Stop::Paused => VmEvent::Paused,
        }
    }

    /// What the run wrote, with [`Io::Captured`], and its test frames.
    pub fn output(&mut self) -> Output {
        std::mem::take(&mut self.m.host.output)
    }

    pub fn counters(&self) -> AllocCounters {
        AllocCounters {
            made: self.m.mem.heap_made,
            blocks: self.m.mem.heap_blocks,
            bytes: self.m.mem.heap_bytes,
        }
    }

    /// The live heap blocks: size, and where each was allocated.
    pub fn leaks(&self) -> Vec<(u64, Span)> {
        self.m.mem.heap().into_iter().map(|b| (b.1, b.2)).collect()
    }

    /// Where the run is: its user frames, innermost first.
    pub fn stack(&self) -> Vec<FrameLine> {
        self.m.user_stack()
    }

    pub fn fuel_used(&self) -> u64 {
        self.m.fuel
    }

    /// How often each block of each instance ran (D:70).
    pub fn coverage(&self) -> IdVec<InstanceId, Vec<u64>> {
        let mut out = IdVec::new();
        let mut at = 0;
        for code in &self.m.prog.codes {
            let n = code
                .ops
                .iter()
                .filter(|op| matches!(op, code::Op::Fuel { .. }))
                .count();
            out.push(self.m.blocks[at..at + n].to_vec());
            at += n;
        }
        out
    }
}
