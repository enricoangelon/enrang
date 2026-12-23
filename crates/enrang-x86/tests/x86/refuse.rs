//! Level enforcement from the inside (TESTING 15.4, item 1): the assembler refuses each
//! form without each of the features it is tagged with, and at each level below its tag.

use enrang_target::{Arch, CpuLevel, Feature, FeatureSet};
use enrang_testkit::Harness;
use enrang_x86::{
    Assembler, EmitError, Form, InlineErrorKind, InlineOptions, Kind, Mode, Operand, SymbolRef,
    forms, parse_inline, select,
};

use crate::bytes::{EVERYTHING, ours};
use crate::instances::{MODES, mode_name, of_form};
use crate::text::Instance;

/// An instruction that takes this very form, and of those one that needs least, for an
/// operand such as `fs` adds to it, and has no memory operand if it can.
pub fn typical(form: &Form, mode: Mode) -> Option<Instance> {
    if let [Kind::Rel] = form.kinds() {
        return Some(Instance::new(
            form.mnemonic(),
            &[Operand::Sym(SymbolRef(0))],
        ));
    }
    (of_form(form, mode).into_iter())
        .filter(|i| !i.address_size_is_unwritten(mode))
        .filter(|i| select(i.m, &i.ops, mode).is_some_and(|chosen| std::ptr::eq(chosen, form)))
        .min_by_key(|i| {
            let memory = i.ops.iter().any(|op| matches!(op, Operand::Mem(_)));
            (needs(i, mode).iter().count(), memory)
        })
}

pub fn needs(instance: &Instance, mode: Mode) -> FeatureSet {
    let mut code = Assembler::new(mode, EVERYTHING);
    code.emit(instance.m, &instance.ops)
        .expect("it was selected");
    code.finish().records[0].features
}

fn without(set: FeatureSet, feature: Feature) -> FeatureSet {
    FeatureSet::of(&set.iter().filter(|&f| f != feature).collect::<Vec<_>>())
}

fn check(form: &Form, mode: Mode) -> Result<(), String> {
    let instance = typical(form, mode).ok_or_else(|| format!("{form}: nothing selects it"))?;
    let needs = needs(&instance, mode);
    let text = instance.text(mode);
    let refused = |allowed: FeatureSet| -> Result<(), String> {
        let missing = allowed.missing(needs);
        let expected = if missing.is_empty() {
            Ok(())
        } else {
            Err(EmitError::Level(missing))
        };
        let got = ours(&instance, mode, allowed).map(|_| ());
        if got != expected {
            return Err(format!("{text} with {allowed}: {got:?}, not {expected:?}"));
        }
        // Inline assembly says the same, but for branches to symbols, which it needs a
        // function for.
        if form.compiler_only() || matches!(form.kinds(), [Kind::Rel]) {
            return Ok(());
        }
        let read = parse_inline(&text, &InlineOptions::new(mode, allowed)).map(|_| ());
        let told = match read {
            Ok(()) => FeatureSet::EMPTY,
            Err(errors) => match &errors[..] {
                [error] => match &error.kind {
                    InlineErrorKind::Level { name, missing, .. } if *name == instance.m.name() => {
                        *missing
                    }
                    kind => return Err(format!("{text}: {kind:?}")),
                },
                errors => return Err(format!("{text}: {errors:?}")),
            },
        };
        if told != missing {
            return Err(format!(
                "inline {text} with {allowed}: {told}, not {missing}"
            ));
        }
        Ok(())
    };
    for feature in needs.iter() {
        refused(without(EVERYTHING, feature))?;
    }
    let arch = if mode == Mode::M64 {
        Arch::X86_64
    } else {
        Arch::I386
    };
    for level in CpuLevel::for_arch(arch) {
        refused(level.features(arch))?;
    }
    refused(FeatureSet::EMPTY)
}

pub fn register(h: &mut Harness) {
    for mode in MODES {
        h.case(
            format!("refuse/{}/each form below its tag", mode_name(mode)),
            move || {
                let wrong: Vec<String> = forms()
                    .iter()
                    .filter(|form| form.valid_in(mode) && !matches!(form.kinds(), [Kind::Rel8]))
                    .filter_map(|form| check(form, mode).err())
                    .collect();
                if wrong.is_empty() {
                    Ok(())
                } else {
                    Err(wrong.join("\n"))
                }
            },
        );
    }
}
