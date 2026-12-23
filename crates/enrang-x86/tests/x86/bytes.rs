//! The byte oracle (TESTING 15.1): every form in every mode, against `as`.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use enrang_target::{Feature, FeatureSet, Reg};
use enrang_testkit::{Harness, skip_oracle, tool};
use enrang_x86::{
    Assembler, EmitError, Form, InlineErrorKind, InlineOptions, Mnemonic, Mode, Operand, Prefix,
    Width, forms, parse_inline,
};

use crate::gas::{self, Outcome};
use crate::instances::{MODES, every_address, mode_name, of_form};
use crate::text::{Instance, with_percent};

pub const EVERYTHING: FeatureSet = FeatureSet::of(Feature::ALL);

/// Our bytes for one instruction.
pub fn ours(instance: &Instance, mode: Mode, allowed: FeatureSet) -> Result<Vec<u8>, EmitError> {
    let mut code = Assembler::new(mode, allowed);
    match instance.prefix {
        Some(prefix) => code.emit_with(prefix, instance.m, &instance.ops)?,
        None => code.emit(instance.m, &instance.ops)?,
    }
    Ok(code.finish().bytes)
}

type Tried = BTreeMap<Mnemonic, Vec<(Instance, Outcome)>>;

/// Every instruction tried in `mode`, with what `as` makes of it. One run of `as`, made by
/// whichever case comes first.
fn tried(mode: Mode) -> &'static Tried {
    static TRIED: [OnceLock<Tried>; 3] = [const { OnceLock::new() }; 3];
    TRIED[mode as usize].get_or_init(|| {
        let mut instances: Vec<Instance> = forms()
            .iter()
            .filter(|form| form.valid_in(mode))
            .flat_map(|form| of_form(form, mode))
            .collect();
        for mem in every_address(mode) {
            instances.push(Instance::new(
                Mnemonic::Movzx,
                &[
                    Operand::Reg(Reg::Cx, Width::D),
                    Operand::Mem(mem.sized(Width::W)),
                ],
            ));
        }
        instances.extend(prefixed(mode));
        let lines: Vec<String> = instances.iter().map(|i| i.text(mode)).collect();
        let run = gas::assemble(
            mode == Mode::M64,
            None,
            &gas::directives(mode),
            &lines,
            None,
        );
        assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
        let mut tried: Tried = BTreeMap::new();
        for (instance, outcome) in instances.into_iter().zip(run.outcomes) {
            tried
                .entry(instance.m)
                .or_default()
                .push((instance, outcome));
        }
        tried
    })
}

/// `lock`, `rep` and `repne`, before what takes them and what does not.
fn prefixed(mode: Mode) -> Vec<Instance> {
    let mut all = Vec::new();
    for form in forms().iter().filter(|form| form.valid_in(mode)) {
        let instances = of_form(form, mode);
        let memory = instances.iter().find(|i| {
            i.ops
                .iter()
                .any(|op| matches!(op, Operand::Mem(mem) if mem.size.is_some()))
        });
        for instance in instances.first().into_iter().chain(memory) {
            for prefix in [Prefix::Lock, Prefix::Rep, Prefix::Repne] {
                all.push(Instance {
                    prefix: Some(prefix),
                    ..instance.clone()
                });
            }
        }
    }
    all
}

fn hex(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|b| format!("{b:02X}"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The disagreements about one mnemonic, in full for the first few.
fn check(mode: Mode, m: Mnemonic) -> Result<(), String> {
    let mut wrong = Vec::new();
    for (instance, outcome) in &tried(mode)[&m] {
        let bytes = ours(instance, mode, EVERYTHING);
        // `as` lets `rep` stand before `ret` and `bsf`, and `repne` before any string
        // instruction. We take them only where they repeat something.
        let stricter = matches!(instance.prefix, Some(Prefix::Rep | Prefix::Repne));
        if bytes.is_err() && stricter {
            continue;
        }
        if bytes.as_ref().ok() != outcome.as_ref().ok() {
            wrong.push(format!(
                "{}\n    ours: {}\n    `as`: {}",
                instance.text(mode),
                bytes.map_or_else(|e| format!("{e:?}"), |b| hex(&b)),
                outcome.as_ref().map_or_else(|e| e.join("; "), |b| hex(b)),
            ));
        }
    }
    if wrong.is_empty() {
        return Ok(());
    }
    let count = wrong.len();
    wrong.truncate(12);
    Err(format!("{count} differ from `as`:\n{}", wrong.join("\n")))
}

/// Forms that `as` has in a mode where we do not, by the start of their text.
const LEFT_OUT: [(Mode, &str, &[&str]); 5] = [
    (
        Mode::M16,
        "SSE is for generated code, which is never 16-bit (ARCHITECTURE 7.12)",
        &[
            "addsd",
            "addss",
            "clflush",
            "cmpsd xmm",
            "cmpss",
            "comis",
            "cvt",
            "divsd",
            "divss",
            "fxrstor",
            "fxsave",
            "ldmxcsr",
            "lfence",
            "maxs",
            "mfence",
            "mins",
            "movd",
            "movnti",
            "movq",
            "movsd xmm",
            "movss",
            "mulsd",
            "mulss",
            "prefetch",
            "rcpss",
            "rsqrtss",
            "sfence",
            "sqrts",
            "stmxcsr",
            "subsd",
            "subss",
            "ucomis",
        ],
    ),
    (
        Mode::M16,
        "`as` cuts the immediate to 16 bits; `pushd` has all of it",
        &["push imm32"],
    ),
    (
        Mode::M16,
        "System calls are made from 32- and 64-bit code",
        &["syscall", "sysenter", "sysexit", "sysretd"],
    ),
    (
        Mode::M32,
        "Only AMD has them outside 64-bit code",
        &["syscall", "sysretd"],
    ),
    (
        Mode::M64,
        "Intel ignores the size of a near branch, AMD does not, and far ones take 16:32; and \
         only Intel has `sysenter` in 64-bit code",
        &[
            "call m32",
            "call r/m16",
            "call r/m32",
            "jmp m32",
            "jmp r/m16",
            "jmp r/m32",
            "sysenter",
        ],
    ),
];

/// The forms we say `mode` lacks, which `as` has to refuse there as well.
fn check_absent(mode: Mode) -> Result<(), String> {
    let absent: Vec<(&Form, Instance)> = (forms().iter())
        .filter(|form| !form.valid_in(mode))
        .flat_map(|form| of_form(form, mode).into_iter().map(move |i| (form, i)))
        .filter(|(_, instance)| ours(instance, mode, EVERYTHING).is_err())
        .collect();
    let lines: Vec<String> = (absent.iter())
        .map(|(_, i)| with_percent(&i.text(mode)))
        .collect();
    let wide = mode == Mode::M64;
    let run = gas::assemble(wide, None, &gas::strict_directives(mode), &lines, None);
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
    let mut accepted: BTreeMap<String, &str> = BTreeMap::new();
    for (((form, _), line), outcome) in absent.iter().zip(&lines).zip(&run.outcomes) {
        if outcome.is_ok() {
            accepted.entry(form.to_string()).or_insert(line);
        }
    }
    let recorded = || {
        LEFT_OUT
            .iter()
            .filter(|row| row.0 == mode)
            .flat_map(|row| row.2)
    };
    let stale: Vec<&&str> = recorded()
        .filter(|start| !accepted.keys().any(|form| form.starts_with(**start)))
        .collect();
    accepted.retain(|form, _| !recorded().any(|start| form.starts_with(start)));
    if accepted.is_empty() && stale.is_empty() {
        return Ok(());
    }
    Err(format!(
        "`as` has {accepted:#?} too, and does not have {stale:?}"
    ))
}

/// The same text through our own inline assembler, which has to give the same bytes as the
/// operands it was written from, or refuse them too.
fn check_inline(mode: Mode) -> Result<(), String> {
    let mut wrong = Vec::new();
    for form in forms().iter().filter(|form| form.valid_in(mode)) {
        let mut instances = of_form(form, mode);
        instances.retain(|instance| !instance.address_size_is_unwritten(mode));
        for instance in instances {
            let text = instance.text(mode);
            let read = parse_inline(&text, &InlineOptions::new(mode, EVERYTHING));
            if form.compiler_only() {
                let refused = matches!(&read, Err(errors)
                    if matches!(&errors[..], [e] if matches!(e.kind, InlineErrorKind::X87 { .. })));
                if !refused {
                    wrong.push(format!("{text}: {read:?}"));
                }
                continue;
            }
            let direct = ours(&instance, mode, EVERYTHING).ok();
            let inline = read.as_ref().ok().map(|code| {
                let mut out = Assembler::new(mode, EVERYTHING);
                out.inline(code);
                out.finish().bytes
            });
            if direct != inline {
                wrong.push(format!(
                    "{text}\n    direct: {direct:02X?}\n    inline: {inline:02X?} {read:?}"
                ));
            }
        }
    }
    let count = wrong.len();
    wrong.truncate(12);
    if count == 0 {
        Ok(())
    } else {
        Err(format!("{count} differ:\n{}", wrong.join("\n")))
    }
}

pub fn register(h: &mut Harness) {
    for mode in MODES {
        h.case(
            format!("inline/{}/reads what the forms write", mode_name(mode)),
            move || check_inline(mode),
        );
    }
    let mut cases = Vec::new();
    for mode in MODES {
        let mut mnemonics: Vec<Mnemonic> = forms()
            .iter()
            .filter(|form| form.valid_in(mode) && !of_form(form, mode).is_empty())
            .map(|form| form.mnemonic())
            .collect();
        mnemonics.dedup();
        cases.extend(mnemonics.into_iter().map(|m| (mode, m)));
    }
    if tool("as").is_none() {
        skip_oracle("as", MODES.len() + cases.len(), "not found");
        return;
    }
    for mode in MODES {
        let name = format!("bytes/{}/no form is missing", mode_name(mode));
        h.case(name, move || check_absent(mode));
    }
    for (mode, m) in cases {
        h.case(
            format!("bytes/{}/{}", mode_name(mode), case_name(m)),
            move || check(mode, m),
        );
    }
}

/// The two `movsd` and the two `cmpsd` need names of their own.
pub fn case_name(m: Mnemonic) -> String {
    match m {
        Mnemonic::MovsdX | Mnemonic::CmpsdX => format!("{} (sse2)", m.name()),
        _ => m.name().to_owned(),
    }
}
