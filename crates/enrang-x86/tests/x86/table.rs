//! The table itself: that every row is reached, and that names lead to it and back.

use std::collections::{BTreeMap, BTreeSet};

use enrang_testkit::{Harness, skip_oracle, tool};
use enrang_x86::{Cond, Form, Kind, Mnemonic, Mode, forms, select};

use crate::gas;
use crate::instances::{MODES, mode_name, of_form};

/// Rows that a shorter or an earlier one always beats: none. A form that nothing selects
/// is one that no oracle has seen.
fn every_form_is_selected(mode: Mode) {
    let mut reached: BTreeSet<*const Form> = BTreeSet::new();
    let valid: Vec<&Form> = forms().iter().filter(|form| form.valid_in(mode)).collect();
    for form in &valid {
        for instance in of_form(form, mode) {
            if let Some(form) = select(instance.m, &instance.ops, mode) {
                reached.insert(form);
            }
        }
    }
    let missed: Vec<String> = valid
        .iter()
        .filter(|form| !matches!(form.kinds(), [Kind::Rel8 | Kind::Rel]))
        .filter(|form| !reached.contains(&std::ptr::from_ref(**form)))
        .map(|form| form.to_string())
        .collect();
    assert!(missed.is_empty(), "never selected:\n{}", missed.join("\n"));
}

fn names() {
    let with_forms: BTreeSet<Mnemonic> = forms().iter().map(Form::mnemonic).collect();
    let mut spelled: BTreeMap<&str, usize> = BTreeMap::new();
    for name in Mnemonic::names() {
        *spelled.entry(name).or_default() += 1;
        for operands in [0, 1] {
            let m = Mnemonic::from_name(name, operands).expect(name);
            assert!(with_forms.contains(&m), "`{name}` has no forms");
        }
    }
    for m in &with_forms {
        let operands = usize::from(matches!(m, Mnemonic::MovsdX | Mnemonic::CmpsdX));
        assert_eq!(Mnemonic::from_name(m.name(), operands), Some(*m));
        spelled.remove(m.name());
    }
    // What is left are the other spellings, none of which is anyone's own name.
    assert!(spelled.values().all(|&count| count == 1), "{spelled:?}");
    for name in ["", "j", "set", "cmov", "jq", "movsdx", "MOV", "sysret"] {
        assert_eq!(Mnemonic::from_name(name, 1), None, "`{name}`");
    }
}

/// The spellings of [`Mnemonic::from_name`] that [`Mnemonic::name`] does not give, checked
/// by whether `as` writes the same bytes for both.
fn aliases() {
    let conditions = [
        "z", "nz", "c", "nc", "nae", "nb", "na", "nbe", "pe", "po", "nge", "nl", "ng", "nle",
    ];
    let mut spellings: Vec<(String, &str)> = Vec::new();
    for cc in conditions {
        spellings.push((format!("j{cc}"), " .+2"));
        spellings.push((format!("set{cc}"), " al"));
        spellings.push((format!("cmov{cc}"), " eax, ecx"));
    }
    for (name, operands) in [
        ("sal", " eax, 3"),
        ("loopz", " .+2"),
        ("loopnz", " .+2"),
        ("xlatb", ""),
        ("wait", ""),
    ] {
        spellings.push((name.to_owned(), operands));
    }
    let mut lines = Vec::new();
    for (name, operands) in &spellings {
        let m = Mnemonic::from_name(name, 1).unwrap_or_else(|| panic!("`{name}` is unknown"));
        lines.push(format!("{name}{operands}"));
        lines.push(format!("{}{operands}", m.name()));
    }
    let run = gas::assemble(false, None, &gas::directives(Mode::M32), &lines, None);
    for (pair, lines) in run.outcomes.chunks(2).zip(lines.chunks(2)) {
        assert!(pair[0].is_ok(), "{lines:?}: {:?}", pair[0]);
        assert_eq!(pair[0], pair[1], "{lines:?}");
    }
}

pub fn register(h: &mut Harness) {
    // A row or a width that got lost is one no oracle asks about.
    h.case("table/how many forms", || {
        let valid = |mode| forms().iter().filter(|form| form.valid_in(mode)).count();
        assert_eq!((forms().len(), MODES.map(valid)), (963, [713, 764, 872]));
    });
    for mode in MODES {
        h.case(
            format!("table/{}/every form is selected", mode_name(mode)),
            move || every_form_is_selected(mode),
        );
    }
    h.case("table/names", names);
    h.case("table/conditions", || {
        for cc in Cond::ALL {
            for m in [Mnemonic::J(cc), Mnemonic::Set(cc), Mnemonic::Cmov(cc)] {
                assert_eq!(Mnemonic::from_name(m.name(), 1), Some(m));
            }
        }
    });
    match tool("as") {
        Some(_) => h.case("table/aliases", aliases),
        None => skip_oracle("as", 1, "not found"),
    }
}
