//! Why a test failed (SPEC 12.4's codes; TESTING 9): what a run did, as a `fail[...]`
//! block.

use std::fmt::Write as _;

use enrang_base::Span;
use enrang_diag::{Code, Diagnostic, Edit, Help, RenderOpts, Severity, render_text};
use enrang_driver::Matcher;
use enrang_mono::{Native, Site, frame};
use enrang_vm::{FrameLine, faults};

use crate::channel::Message;
use crate::exec::{End, Ran};
use crate::file::{Run, Test, TestFile};
use crate::process::signal_name;
use crate::snapshots::Taken;
use crate::value::{Value, cut, difference, line_difference};
use crate::{Outcome, Reporter, Status, TestConfig};

/// The lines a value, or what a failing test printed, may take.
const PRINTED_LINES: usize = 40;
/// How many places that leaked are shown.
const SITES: usize = 4;

/// What `ran`, a run of `test`, comes to.
pub fn judge(
    cfg: &TestConfig,
    file: &TestFile,
    (test, run): (&Test, &Run),
    id: String,
    ran: &Ran,
) -> Outcome {
    let mut out = Outcome::new(id, Status::Pass);
    out.fuel = ran.fuel;
    let judge = Judge {
        cfg,
        file,
        test,
        run,
        id: &out.id,
        ran,
    };
    match judge.verdict() {
        Ok(taken) => out.snapshots = taken,
        Err(mut d) => {
            if !ran.printed.is_empty() {
                let lines: Vec<_> = ran.printed.lines().collect();
                d = d.note(format!("it printed:\n{}", first_lines(&lines)));
            }
            if ran.listing {
                d = d.note("no case ran: this is the function that lists them");
            }
            let row = file.cell.target.name;
            let how = match ran.fuel {
                Some(fuel) => format!("ran on {row}, used {fuel} of {} fuel", ran.limit),
                None => format!("ran on {row}"),
            };
            fail(cfg, file, &mut out, d.note(how));
        }
    }
    out
}

/// `text` as one word of a shell's command line, in quotes when it needs them.
pub fn shell_word(text: &str) -> String {
    let plain = |c: char| c.is_alphanumeric() || "_-./=:+,@%".contains(c);
    match text.chars().all(plain) {
        true => text.to_owned(),
        false => shell_quoted(text),
    }
}

fn shell_quoted(text: &str) -> String {
    let mut word = String::from("\"");
    for c in text.chars() {
        if "\\\"$`".contains(c) {
            word.push('\\');
        }
        word.push(c);
    }
    word + "\""
}

/// Marks `out` as failed for the reason `d` gives.
pub fn fail(cfg: &TestConfig, file: &TestFile, out: &mut Outcome, d: Diagnostic) {
    let (path, id) = (shell_word(&file.path), shell_quoted(&out.id));
    let command = format!("enrang test {path} -t {id}{}{}", file.cell.flags, cfg.again);
    let help = Help::suggest("rerun this test", vec![Edit::command(command)]);
    let mut d = d.with_help(help);
    d.severity = Severity::Fail;
    out.status = Status::Fail;
    out.code = Some(d.code);
    let paint = matches!(cfg.reporter, Reporter::Pretty | Reporter::Dots) && cfg.color_blocks;
    out.block = render_text(&[d], &file.map, &RenderOpts { color: paint });
}

/// A `native-only` test under `--strict`.
pub fn native(test: &Test, native: &Native) -> Diagnostic {
    let text = "the test reaches code the VM cannot run";
    let mut d = Diagnostic::new(
        native.code,
        text,
        native.span,
        "only a native run gets here",
    )
    .with_secondary(test.name, "this test");
    if native.via.len() > 1 {
        d = d.note(format!("reached through {}", native.via.join(" -> ")));
    }
    d
}

struct Judge<'a> {
    cfg: &'a TestConfig,
    file: &'a TestFile,
    test: &'a Test,
    run: &'a Run,
    id: &'a str,
    ran: &'a Ran,
}

impl Judge<'_> {
    /// The snapshots of a test that passed, or why it failed.
    fn verdict(&self) -> Result<Vec<Taken>, Diagnostic> {
        let ran = self.ran;
        for m in &ran.messages {
            if let Message::Fail { code, site, text } = m {
                return Err(match code {
                    7 => Diagnostic::new(
                        Code::T0007,
                        "the test returned an error",
                        self.test.name,
                        "",
                    )
                    .note(text.trim_end()),
                    _ => self.unequal(*site),
                });
            }
        }
        match &ran.end {
            End::Panicked(p) => match &self.run.panics {
                Some(want) if p.message.contains(want.as_str()) => return Ok(Vec::new()),
                Some(want) => {
                    let text = "the test panicked with another message";
                    let d = self.at_stack(Code::T0005, text, &p.stack, "panicked here");
                    return Err(d
                        .note(format!("expected a message that contains {}", quoted(want)))
                        .note(format!("actual message: {}", quoted(&p.message))));
                }
                None => {
                    let text = format!("the test panicked: {}", p.message);
                    return Err(self.at_stack(Code::T0002, text, &p.stack, "panicked here"));
                }
            },
            End::Fault(f) => return Err(self.fault(f)),
            End::Signal(signal) => {
                let text = format!("the test crashed, with {}", signal_name(*signal));
                let d = Diagnostic::new(Code::T0002, text, self.test.name, "");
                let note = "the VM says what is wrong, unless only a native run can run the test";
                return Err(d.note(note));
            }
            End::OutOfTime => {
                let text = format!("the test ran for {:?}, and was stopped", self.cfg.time);
                return Err(Diagnostic::new(Code::T0008, text, self.test.name, ""));
            }
            End::OutOfFuel => {
                let text = format!("the test used all its {} units of fuel", ran.limit);
                let d = self.at_stack(Code::T0004, text, &ran.stack, "it was still running here");
                let help = "a test that needs more can say so: `{ fuel: 2000000000 }` as its last argument";
                return Err(d.with_help(Help::text(help)));
            }
            End::Exited(code) if ran.messages.last() != Some(&Message::Done) => {
                let text = format!("the test ended the program, with status {code}");
                let d = self.at_stack(Code::T0002, text, &ran.stack, "it ended here");
                return Err(d.note("a test ends by returning"));
            }
            End::Exited(_) => {}
        }
        if let Some(want) = &self.run.panics {
            let text = "the test did not panic";
            let d = Diagnostic::new(Code::T0005, text, self.test.name, "");
            return Err(d.note(format!("expected a message that contains {}", quoted(want))));
        }
        if ran.left.blocks > 0 {
            return Err(self.leak());
        }
        self.snapshots()
    }

    /// A failure where a stack's innermost frame is, or at the test's name.
    fn at_stack(
        &self,
        code: Code,
        text: impl Into<String>,
        stack: &[FrameLine],
        label: &str,
    ) -> Diagnostic {
        let Some(first) = stack.first().filter(|f| !f.at.is_dummy()) else {
            return Diagnostic::new(code, text, self.test.name, "");
        };
        self.with_stack(Diagnostic::new(code, text, first.at, label), stack)
    }

    /// The stack, when there is more to it than one frame.
    fn with_stack(&self, d: Diagnostic, stack: &[FrameLine]) -> Diagnostic {
        if stack.len() < 2 {
            return d;
        }
        let lines = faults::stack_lines(&self.file.map, stack);
        d.note(format!("stack:\n{}", lines.join("\n")))
    }

    fn fault(&self, f: &enrang_vm::VmFault) -> Diagnostic {
        let (kind, message) = (f.fault.kind.name(), &f.fault.message);
        let text = format!("the test failed a memory check: {kind}: {message}");
        let mut d = self.at_stack(Code::T0002, text, &f.stack, "found here");
        for (span, what) in [
            (f.fault.allocated, "allocated here"),
            (f.fault.freed, "freed here"),
        ] {
            if let Some(span) = span.filter(|s| !s.is_dummy()) {
                d = d.with_secondary(span, what);
            }
        }
        match f.soundness {
            true => {
                d.note("no code here is `unsafe`, so this is a bug in the compiler or its library")
            }
            false => d,
        }
    }

    fn leak(&self) -> Diagnostic {
        let left = &self.ran.left;
        let blocks = match left.blocks {
            1 => "1 allocation".to_owned(),
            n => format!("{n} allocations"),
        };
        let text = format!("the test passed but left {blocks} of {} bytes", left.bytes);
        let mut known: Vec<(Span, u64)> = Vec::new();
        for &(n, at) in left.at.iter().filter(|l| !l.1.is_dummy()) {
            match known.iter_mut().find(|k| k.0 == at) {
                Some(k) => k.1 += n,
                None => known.push((at, n)),
            }
        }
        let mut known = known.into_iter().take(SITES);
        let mut d = match known.next() {
            Some((at, n)) => {
                let label = format!("{n} bytes allocated here were never freed");
                Diagnostic::new(Code::T0003, text, at, label)
            }
            None => Diagnostic::new(Code::T0003, text, self.test.name, ""),
        };
        for (at, n) in known {
            d = d.with_secondary(at, format!("and {n} here"));
        }
        if self.file.cell.native.is_some() {
            d = d.note("a run in the VM says where they were made");
        }
        match self.run.entry.safe {
            true => d.note(
                "the test reaches no `unsafe` code of its own and no `mem.forget`, so this is a \
                 bug in the compiler or its library",
            ),
            false => d,
        }
    }

    /// What the matcher at `at` showed in the role `wanted`.
    fn value(&self, at: usize, wanted: u8) -> Option<&Value> {
        self.ran.messages.iter().find_map(|m| match m {
            Message::Value { role, site, value } if (*role, *site) == (wanted, at) => Some(value),
            _ => None,
        })
    }

    /// The matcher at `site` does not hold.
    fn unequal(&self, at: usize) -> Diagnostic {
        let program = self.file.program.as_ref().expect("the program that ran");
        let site = &program.sites[at];
        let value = |role| self.value(at, role);
        let (Some(actual), expected) = (value(frame::ACTUAL), value(frame::EXPECTED)) else {
            return Diagnostic::new(Code::T0001, "an `expect` does not hold", site.span, "");
        };
        let name = site.matcher.name();
        let compared = (expected.filter(|_| !site.negated))
            .and_then(|e| Some((e, same_case(site.matcher, actual)?)));
        let text = match (compared, site.matcher) {
            (Some(_), _) => format!("`{name}` found different values"),
            (None, Matcher::Be) => format!("`not.{name}` found equal values"),
            (None, _) if site.negated => format!("`not.{name}` does not hold"),
            (None, _) => format!("`{name}` does not hold"),
        };
        let mut d = Diagnostic::new(Code::T0001, text, site.actual, "actual");
        if let Some(&arg) = site.args.first() {
            d = d.with_secondary(arg, "expected");
        }
        d = match compared {
            Some((expected, actual)) => differs(d, expected, actual),
            None => {
                let wanted = phrase(site, self.argument(site), expected, value(frame::MARGIN));
                let not = if site.negated { "not " } else { "" };
                let of = measure(site.matcher, actual);
                d.note(format!("expected: {not}{wanted}"))
                    .note(format!("actual:{of}{}", block(actual)))
            }
        };
        if let Some(ty) = &site.nullable
            && *actual != Value::Null
        {
            let place = self.file.map.text(site.actual);
            let of = match place.contains('\n') {
                true => "the value".to_owned(),
                false => format!("`{}`", cut(place, 40)),
            };
            d = d.note(format!(
                "{of} has type `{ty}`; the non-null payload was compared."
            ));
        }
        self.with_stack(d, &self.ran.stack)
    }

    /// The text of a matcher's argument, as it is written.
    fn argument(&self, site: &Site) -> &str {
        site.args.first().map_or("", |&a| self.file.map.text(a))
    }

    /// Each snapshot against the one on record.
    fn snapshots(&self) -> Result<Vec<Taken>, Diagnostic> {
        let Some(program) = &self.file.program else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        let mut entries = 0;
        for m in &self.ran.messages {
            let Message::Value {
                role: frame::SNAPSHOT,
                site,
                value,
            } = m
            else {
                continue;
            };
            let site = &program.sites[*site];
            let taken = match site.matcher {
                Matcher::InlineSnapshot => Taken::inline(site, value, &self.file.map),
                _ => {
                    entries += 1;
                    Taken::entry(self.id, entries, &value.lines().join("\n"))
                }
            };
            let known = self.file.store.known(&taken, site.text.as_deref());
            let same = known.as_deref() == Some(taken.text.as_str());
            let held = match (site.negated, &known) {
                // Nothing records one for it, so it would never fail.
                (true, None) => false,
                (true, Some(_)) => !same,
                (false, None) => !self.cfg.ci,
                (false, Some(_)) => same || self.cfg.update && taken.fits(),
            };
            if !held {
                return Err(self.mismatch(site, known.as_deref(), &taken));
            }
            if !site.negated && !(same && taken.is_inline()) {
                out.push(taken);
            }
        }
        Ok(out)
    }

    fn mismatch(&self, site: &Site, known: Option<&str>, taken: &Taken) -> Diagnostic {
        let text = match (site.negated, known) {
            (true, None) => "there is no snapshot for this value to differ from",
            (true, Some(_)) => "the value is the same as its snapshot",
            (false, None) => "there is no snapshot of this value, and `--ci` writes none",
            (false, Some(_)) => "the value is not the same as its snapshot",
        };
        let d = Diagnostic::new(Code::T0006, text, site.actual, "actual");
        let d = match known {
            Some(known) if !site.negated => d.note(text_difference(known, &taken.text)),
            _ => d.note(format!("actual:{}", aligned(taken.text.lines()))),
        };
        if site.negated {
            return d;
        }
        if !taken.fits() {
            return d
                .note("a `raw` literal can't hold a backtick, so this takes `toMatchSnapshot`");
        }
        let command = format!("enrang test {} -u", shell_word(&self.file.path));
        d.with_help(Help::suggest(
            "accept the new value",
            vec![Edit::command(command)],
        ))
    }
}

/// How a snapshot's text and the one it should be differ, as a note.
pub fn text_difference(expected: &str, actual: &str) -> String {
    let lines = line_difference(expected, actual).join("\n");
    format!("difference, `-` the snapshot and `+` the value:\n{lines}")
}

/// What of `actual` to set against the expected value: all of it, or what is under
/// the case that `toBeOk(v)` or `toBeErr(v)` names, when it is that case.
fn same_case(matcher: Matcher, actual: &Value) -> Option<&Value> {
    let case = match matcher {
        Matcher::Be => return Some(actual),
        Matcher::Ok => "Ok",
        Matcher::Err => "Err",
        _ => return None,
    };
    match actual {
        Value::Object { name, fields } if name == case => fields.first().map(|f| &f.1),
        _ => None,
    }
}

fn differs(d: Diagnostic, expected: &Value, actual: &Value) -> Diagnostic {
    let found = difference(expected, actual);
    let at: Vec<String> = (found.paths.iter().take(8))
        .filter(|p| !p.is_empty())
        .map(|p| format!("`{p}`"))
        .collect();
    let more = if found.paths.len() > 8 { ", …" } else { "" };
    let mut text = match at.is_empty() {
        true => "difference:".to_owned(),
        false => format!("difference at {}{more}:", at.join(", ")),
    };
    for line in &found.lines {
        let _ = write!(text, "\n{line}");
    }
    let d = d.note(text);
    // Two floats that print alike.
    match (expected, actual) {
        (
            Value::Float { text, bits, size },
            Value::Float {
                text: other,
                bits: found,
                ..
            },
        ) if text == other => {
            let width = 2 * size + 2;
            d.note(format!(
                "expected the bits {bits:#0width$x}, and the actual ones are {found:#0width$x}"
            ))
        }
        _ => d,
    }
}

/// What a matcher asks for, in words.
fn phrase(site: &Site, written: &str, expected: Option<&Value>, margin: Option<&Value>) -> String {
    let value = |v: Option<&Value>| v.map_or(String::new(), |v| cut(&v.to_string(), 200));
    let given = value(expected);
    match site.matcher {
        Matcher::Be => given,
        Matcher::True => "true".to_owned(),
        Matcher::False => "false".to_owned(),
        Matcher::Null => "null".to_owned(),
        Matcher::Ok | Matcher::Err => {
            let case = if site.matcher == Matcher::Ok {
                "Ok"
            } else {
                "Err"
            };
            match expected {
                Some(_) => format!("`{case}` with {given}"),
                None => format!("`{case}`"),
            }
        }
        Matcher::Pattern => format!("`{written}`"),
        Matcher::Greater => format!("more than {given}"),
        Matcher::GreaterOrEqual => format!("at least {given}"),
        Matcher::Less => format!("less than {given}"),
        Matcher::LessOrEqual => format!("at most {given}"),
        Matcher::CloseTo => format!("{given}, give or take {}", value(margin)),
        Matcher::NaN => "NaN".to_owned(),
        Matcher::HasBits => match given.parse::<u64>() {
            Ok(bits) => format!("the bits {bits:#x}"),
            Err(_) => given,
        },
        Matcher::HasLength => format!("a length of {given}"),
        Matcher::Contain => format!("something that contains {given}"),
        Matcher::StartWith => format!("text that starts with {given}"),
        Matcher::EndWith => format!("text that ends with {given}"),
        Matcher::Snapshot | Matcher::InlineSnapshot => "its snapshot".to_owned(),
    }
}

/// What a matcher looked at that the value does not show by itself.
fn measure(matcher: Matcher, actual: &Value) -> String {
    match (matcher, actual) {
        (Matcher::HasLength, Value::List(items)) => format!(" a length of {}:", items.len()),
        (Matcher::HasLength, Value::Text(text)) => format!(" a length of {}:", text.len()),
        (Matcher::HasBits, Value::Float { bits, .. }) => format!(" the bits {bits:#x}, of"),
        _ => String::new(),
    }
}

/// A value in a note: after a space on the note's own line, or on lines of its own.
fn block(value: &Value) -> String {
    let lines = value.lines();
    aligned(lines.iter().map(String::as_str))
}

fn aligned<'a>(lines: impl Iterator<Item = &'a str>) -> String {
    let lines: Vec<&str> = lines.collect();
    match lines.as_slice() {
        [line] => format!(" {line}"),
        _ => format!("\n{}", first_lines(&lines)),
    }
}

fn first_lines(lines: &[&str]) -> String {
    let more = lines.len().saturating_sub(PRINTED_LINES);
    let mut text = lines[..lines.len() - more].join("\n");
    if more > 0 {
        let _ = write!(text, "\n… {more} more lines");
    }
    text
}

fn quoted(text: &str) -> String {
    Value::Text(text.to_owned()).to_string()
}
