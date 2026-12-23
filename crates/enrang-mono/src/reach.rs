//! What a program for the VM may not reach (A:644; D:136-150; M4 plan b.10):
//! inline assembly, a raw system call or foreign function, port I/O and interrupt
//! handlers. Each is an error with the calls that lead to it, or, in a test run,
//! makes the tests that reach it `native-only` (S:1798).

use std::collections::{BTreeSet, VecDeque};

use enrang_base::Span;
use enrang_diag::{Code, Diagnostic, Help};
use enrang_mir::{BodyOwner, Callee, InstanceId, StatementKind, TerminatorKind};
use enrang_target::OsLayer;

use crate::program::{MonoBody, Native};
use crate::worklist::{Mono, MonoError, Res};

const PORT: &str = "core/port";
const CPU: &str = "core/cpu";

/// Something in an instance that the VM cannot run.
#[derive(Copy, Clone)]
struct Machine {
    code: Code,
    span: Span,
    /// Whether only a program with no system below it can run this.
    bare: bool,
}

impl Mono<'_> {
    pub fn check_reach(&mut self) -> Res<()> {
        let on_vm = self.tcx.target().os == OsLayer::Vm;
        let all: Vec<_> = (0..self.out.instances.len() as u32)
            .map(|i| self.native(InstanceId(i)).filter(|_| on_vm))
            .collect();
        if self.out.entry.is_none() {
            for t in 0..self.out.tests.len() {
                self.test_facts(t, &all);
            }
            return Ok(());
        }
        let mut told = BTreeSet::new();
        for (i, found) in all.into_iter().enumerate() {
            let Some(Machine { code, span, bare }) = found.filter(|f| told.insert(f.code)) else {
                continue;
            };
            let (what, label) = match code {
                Code::EN1202 => (
                    "a raw system call or foreign function is reachable",
                    "the VM has no system below it to call",
                ),
                Code::EN1203 => ("port I/O is reachable", "the VM has no ports"),
                Code::EN1205 => (
                    "an interrupt handler is reachable",
                    "the VM takes no interrupts",
                ),
                _ => (
                    "inline assembly is reachable",
                    "inline assembly cannot be interpreted",
                ),
            };
            let text = format!("this program cannot run in the VM: {what}");
            let mut d = Diagnostic::new(code, text, span, label);
            let via = self.chain_to(InstanceId(i as u32));
            if via.len() > 1 {
                d = d.note(format!("reached through {}", via.join(" -> ")));
            }
            let native = match (bare, self.tcx.target().name) {
                (true, _) => "i386-none",
                (false, "vm32") => "i386-linux",
                (false, _) => "x86_64-linux",
            };
            d = d.with_help(Help::text(format!(
                "build it natively: enrang build --target={native}"
            )));
            self.dcx.emit(d);
        }
        match told.is_empty() {
            true => Ok(()),
            false => Err(MonoError::Aborted),
        }
    }

    /// Whether test `t` is `native-only`, and whether its own code is all safe.
    fn test_facts(&mut self, t: usize, native: &[Option<Machine>]) {
        let mut queue = VecDeque::from([self.out.tests[t].run]);
        let mut seen: BTreeSet<_> = queue.iter().copied().collect();
        while let Some(id) = queue.pop_front() {
            if let (None, Some(Machine { code, span, .. })) =
                (&self.out.tests[t].native, native[id.0 as usize])
            {
                self.out.tests[t].native = Some(Native {
                    code,
                    span,
                    via: self.chain_to(id),
                });
            }
            self.out.tests[t].safe &= !self.may_leak(id);
            queue.extend(self.out.calls[id].iter().filter(|&&e| seen.insert(e)));
        }
    }

    /// Whether an instance is the program's own, and `unsafe` or a caller of
    /// `mem.forget`.
    fn may_leak(&self, id: InstanceId) -> bool {
        let owner = self.out.instances[id].owner;
        let Some(source) = owner.source(self.tcx) else {
            return false;
        };
        let made = self.made_body(id);
        let has_unsafe = made.is_some_and(|b| !b.body.unsafe_regions.is_empty());
        self.is_user(owner) && (has_unsafe || self.program.forgets.contains(&source))
    }

    /// What in one instance the VM cannot run, and where.
    fn native(&self, id: InstanceId) -> Option<Machine> {
        let machine = |code, span, bare| Some(Machine { code, span, bare });
        let site = self.out.reach[id].span;
        if let BodyOwner::Fn(def) = self.out.instances[id].owner {
            let data = self.tcx.def(def);
            if data.attrs.interrupt.is_some() {
                return machine(Code::EN1205, site, true);
            }
            match self.tcx.module(data.module).path.to_string().as_str() {
                PORT => return machine(Code::EN1203, site, true),
                CPU => return machine(Code::EN1201, site, false),
                _ => {}
            }
        }
        let made: &MonoBody = self.made_body(id)?;
        made.body.blocks.iter().find_map(|b| {
            let asm = b.stmts.iter().find_map(|st| match &st.kind {
                StatementKind::Asm(asm) => {
                    let text = asm.template.text.as_str();
                    match is_system_call(text) {
                        true => machine(Code::EN1202, st.span, false),
                        false => machine(Code::EN1201, st.span, is_privileged(text)),
                    }
                }
                _ => None,
            });
            asm.or(match b.term.kind {
                TerminatorKind::Call {
                    callee: Callee::Foreign(_),
                    ..
                } => machine(Code::EN1202, b.term.span, false),
                _ => None,
            })
        })
    }

    /// The named functions from a root to `id`.
    fn chain_to(&self, id: InstanceId) -> Vec<String> {
        let mut out = Vec::new();
        let mut at = Some(id);
        while let Some(id) = at {
            out.extend(self.site_name(id));
            at = self.out.reach[id].parent;
        }
        out.reverse();
        out
    }
}

/// Whether an instruction of `text` enters the system.
fn is_system_call(text: &str) -> bool {
    text.split(['\n', ';']).any(|line| {
        let mut words = line.split_whitespace();
        match (words.next(), words.next()) {
            (Some("syscall" | "sysenter"), _) => true,
            (Some("int"), Some(n)) => matches!(n, "0x80" | "$0x80" | "80h" | "128"),
            _ => false,
        }
    })
}

/// Whether an instruction of `text` is one a system keeps to itself.
fn is_privileged(text: &str) -> bool {
    const NAMES: [&str; 22] = [
        "in", "out", "insb", "insw", "insd", "outsb", "outsw", "outsd", "cli", "sti", "hlt",
        "lgdt", "lidt", "lldt", "ltr", "lmsw", "clts", "invd", "wbinvd", "invlpg", "rdmsr",
        "wrmsr",
    ];
    text.split(['\n', ';'])
        .filter_map(|line| line.split_whitespace().next())
        .any(|word| NAMES.contains(&word))
}
