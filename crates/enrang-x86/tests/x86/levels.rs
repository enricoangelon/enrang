//! The level oracle (TESTING 15.2 and 15.3): whether `as -march=X` accepts an instruction
//! exactly when the level `X` stands for provides its features, but for the disagreements
//! that `tests/oracle_exceptions.txt` records.

use std::collections::BTreeSet;
use std::fs;
use std::sync::LazyLock;

use enrang_target::{Arch, CpuLevel, Feature, FeatureSet};
use enrang_testkit::{Harness, skip_oracle, tool, workspace_root};
use enrang_x86::{Form, Kind, Mnemonic, Mode, forms};

use crate::gas;
use crate::instances::{MODES, mode_name};
use crate::refuse::{needs, typical};
use crate::text::with_percent;

/// A `-march` name, and what we say the chip it stands for provides.
struct Chip {
    march: &'static str,
    level: CpuLevel,
    /// Whether the name includes an FPU that the level does not.
    fpu: bool,
}

const fn chip(march: &'static str, level: CpuLevel) -> Chip {
    Chip {
        march,
        level,
        fpu: false,
    }
}

const fn with_fpu(march: &'static str, level: CpuLevel) -> Chip {
    Chip {
        march,
        level,
        fpu: true,
    }
}

/// The levels first, then the chips by the level their owners would ask for (SPEC 10.1).
const CHIPS: [Chip; 23] = [
    chip("i386", CpuLevel::I386),
    with_fpu("i386+387", CpuLevel::I386),
    chip("i486", CpuLevel::I486),
    with_fpu("i486+387", CpuLevel::I486),
    chip("i586", CpuLevel::I586),
    chip("i686", CpuLevel::I686),
    chip("pentium4", CpuLevel::Sse2),
    chip("generic64", CpuLevel::X86_64),
    chip("generic32", CpuLevel::I386),
    chip("pentium", CpuLevel::I586),
    chip("k6", CpuLevel::I586),
    chip("k6_2", CpuLevel::I586),
    chip("pentiumpro", CpuLevel::I686),
    chip("pentiumii", CpuLevel::I686),
    chip("pentiumiii", CpuLevel::I686),
    chip("athlon", CpuLevel::I686),
    chip("prescott", CpuLevel::Sse2),
    chip("core", CpuLevel::Sse2),
    chip("nocona", CpuLevel::X86_64),
    chip("k8", CpuLevel::X86_64),
    chip("opteron", CpuLevel::X86_64),
    chip("core2", CpuLevel::X86_64),
    chip("corei7", CpuLevel::X86_64),
];

impl Chip {
    fn wide(&self) -> bool {
        self.level == CpuLevel::X86_64
    }

    fn modes(&self) -> &'static [Mode] {
        if self.wide() {
            &[Mode::M64]
        } else {
            &[Mode::M16, Mode::M32]
        }
    }

    fn provides(&self) -> FeatureSet {
        let arch = if self.wide() {
            Arch::X86_64
        } else {
            Arch::I386
        };
        let fpu: &[Feature] = if self.fpu { &[Feature::Fpu] } else { &[] };
        self.level.features(arch).union(FeatureSet::of(fpu))
    }
}

/// One form as a line for `as`, with the features it needs.
struct Line {
    form: &'static Form,
    text: String,
    needs: FeatureSet,
}

fn lines(mode: Mode) -> &'static [Line] {
    static LINES: [LazyLock<Vec<Line>>; 3] = [
        LazyLock::new(|| make_lines(Mode::M16)),
        LazyLock::new(|| make_lines(Mode::M32)),
        LazyLock::new(|| make_lines(Mode::M64)),
    ];
    &LINES[mode as usize]
}

fn make_lines(mode: Mode) -> Vec<Line> {
    (forms().iter().filter(|form| form.valid_in(mode)))
        .map(|form| match form.kinds() {
            [Kind::Rel8] => Line {
                form,
                text: format!("{} .+2", form.mnemonic().name()),
                needs: form.features(),
            },
            _ => {
                let instance = typical(form, mode).expect("every form is selected");
                Line {
                    form,
                    text: instance.text(mode),
                    needs: needs(&instance, mode),
                }
            }
        })
        .collect()
}

/// Whether `as` accepts each line for `march`, after `head`. A refusal has to be about the
/// level; any other error, a bad `-march` included, is this harness's own mistake.
fn accepted(wide: bool, march: Option<&str>, head: &str, lines: &[Line]) -> Vec<bool> {
    let mut text = vec!["nop".to_owned()];
    text.extend(lines.iter().map(|line| with_percent(&line.text)));
    let run = gas::assemble(wide, march, head, &text, None);
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
    assert_eq!(run.outcomes[0], Ok(vec![0x90]), "the canary");
    (run.outcomes[1..].iter().zip(lines))
        .map(|(outcome, line)| match outcome {
            Ok(_) => true,
            Err(messages) => {
                let level = messages.iter().all(|m| is_about_the_level(line, m));
                assert!(level, "{}: {}", line.text, messages.join("; "));
                false
            }
        })
        .collect()
}

fn is_about_the_level(line: &Line, message: &str) -> bool {
    message.contains("is not supported on `")
        || message.starts_with("unsupported instruction `")
        // A register the chip lacks.
        || message == "bad expression"
        || message.starts_with("junk `") && message.ends_with("' after expression")
        // Two names with an older instruction, which takes no SSE register.
        || matches!(line.form.mnemonic(), Mnemonic::Movd | Mnemonic::Movq)
            && message.starts_with("operand type mismatch for `mov")
}

/// One row of `tests/oracle_exceptions.txt`.
struct Exception {
    number: usize,
    instruction: String,
    marches: Vec<String>,
    /// Whether `as` accepts what we refuse, rather than the reverse.
    accepted: bool,
}

fn exceptions() -> &'static [Exception] {
    static ROWS: LazyLock<Vec<Exception>> = LazyLock::new(|| {
        let path = workspace_root().join("tests/oracle_exceptions.txt");
        let text = fs::read_to_string(&path).expect("tests/oracle_exceptions.txt");
        (text.lines().zip(1..))
            .filter(|(line, _)| !line.is_empty() && !line.starts_with('#'))
            .map(|(line, number)| {
                let columns: Vec<&str> = line.split('|').map(str::trim).collect();
                let [instruction, marches, theirs, ours, reason] = columns[..] else {
                    panic!("line {number} does not have five columns");
                };
                assert!(!reason.is_empty(), "line {number} gives no reason");
                Exception {
                    number,
                    instruction: instruction.to_owned(),
                    marches: marches.split_whitespace().map(str::to_owned).collect(),
                    accepted: match (theirs, ours) {
                        ("accepts", "refuses") => true,
                        ("refuses", "accepts") => false,
                        _ => panic!("line {number} is no disagreement"),
                    },
                }
            })
            .collect()
    });
    &ROWS
}

impl Exception {
    fn names(&self, form: &Form) -> bool {
        let name = form.mnemonic().name();
        if let Some(features) = self.instruction.strip_prefix('[') {
            let named = features.trim_end_matches(']').split(' ').chain(["ia32"]);
            let named: BTreeSet<&str> = named.collect();
            return named == form.features().iter().map(Feature::name).collect();
        }
        match self.instruction.strip_suffix('*') {
            Some(start) => name.starts_with(start),
            None if self.instruction.contains(' ') => self.instruction == form.to_string(),
            None => self.instruction == name,
        }
    }
}

/// Compares every form at `march`: each disagreement has to be recorded, and each row for
/// this `march` has to be a disagreement for all it names.
fn compare(march: &str, provides: FeatureSet, checked: &[(&Line, bool)]) -> Result<(), String> {
    let mut wrong = Vec::new();
    let rows: Vec<&Exception> = (exceptions().iter())
        .filter(|row| row.marches.iter().any(|m| m == march))
        .collect();
    for (line, accepted) in checked {
        let disagree = provides.contains_all(line.needs) != *accepted;
        let recorded: Vec<&&Exception> = rows.iter().filter(|r| r.names(line.form)).collect();
        let theirs = if *accepted { "accepts" } else { "refuses" };
        let what = format!("`{}` ({}): `as` {theirs} it", line.text, line.form);
        match (disagree, &recorded[..]) {
            (false, []) => {}
            (true, [row]) if row.accepted == *accepted => {}
            (true, []) => wrong.push(format!("{what}, we do not, and no row says so")),
            (true, [row]) => wrong.push(format!("{what}, and line {} the reverse", row.number)),
            (false, [row, ..]) => {
                wrong.push(format!("{what}, so do we: line {} is stale", row.number))
            }
            (true, rows) => wrong.push(format!("{what}: {} rows are about it", rows.len())),
        }
    }
    for row in rows {
        if !checked.iter().any(|(line, _)| row.names(line.form)) {
            wrong.push(format!("line {} is stale: it names no form", row.number));
        }
    }
    if wrong.is_empty() {
        Ok(())
    } else {
        Err(wrong.join("\n"))
    }
}

fn check(chip: &Chip) -> Result<(), String> {
    let mut checked = Vec::new();
    for &mode in chip.modes() {
        let lines = lines(mode);
        let accepted = accepted(
            chip.wide(),
            Some(chip.march),
            &gas::strict_directives(mode),
            lines,
        );
        checked.extend(lines.iter().zip(accepted));
    }
    compare(chip.march, chip.provides(), &checked)
}

/// Stage 1 of the boot code, whose allowed set lacks even `ia32`, against an 8086. `as`
/// words its refusals in many ways there, but the same lines pass with every CPU allowed.
///
/// A far `jcc` is left out: `as` writes a short one around a `jmp`, and we refuse it, which
/// `relax` tests.
fn check_stage_1() -> Result<(), String> {
    let lines: Vec<&Line> = (lines(Mode::M16).iter())
        .filter(|line| {
            !matches!(
                (line.form.mnemonic(), line.form.kinds()),
                (Mnemonic::J(_), [Kind::Rel])
            )
        })
        .collect();
    let text: Vec<String> = lines.iter().map(|line| with_percent(&line.text)).collect();
    let head = format!("{}.arch i8086\n", gas::strict_directives(Mode::M16));
    let run = gas::assemble(false, None, &head, &text, None);
    assert!(run.fatal.is_empty(), "{}", run.fatal.join("\n"));
    let accepted = run.outcomes.iter().map(Result::is_ok);
    let checked: Vec<(&Line, bool)> = lines.into_iter().zip(accepted).collect();
    compare("i8086", FeatureSet::EMPTY, &checked)
}

/// Without a `-march` every line passes, so no refusal comes from the way a line is written.
fn check_lines(mode: Mode) {
    let accepted = accepted(
        mode == Mode::M64,
        None,
        &gas::strict_directives(mode),
        lines(mode),
    );
    for (line, accepted) in lines(mode).iter().zip(accepted) {
        assert!(accepted, "{}", line.text);
    }
}

pub fn register(h: &mut Harness) {
    h.case("levels/every exception is about a chip we try", || {
        for row in exceptions() {
            for march in &row.marches {
                let known = march == "i8086" || CHIPS.iter().any(|chip| chip.march == march);
                assert!(known, "line {}: `{march}`", row.number);
            }
        }
    });
    if tool("as").is_none() {
        skip_oracle("as", CHIPS.len() + MODES.len() + 1, "not found");
        return;
    }
    for mode in MODES {
        h.case(format!("levels/lines/{}", mode_name(mode)), move || {
            check_lines(mode)
        });
    }
    for chip in &CHIPS {
        h.case(format!("levels/{}", chip.march), move || check(chip));
    }
    h.case("levels/i8086 (stage 1)", check_stage_1);
}
