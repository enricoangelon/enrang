//! The common flags of `build`, `run`, `check` and `test` (ARCHITECTURE 11), and the
//! deferred flags of SPEC 16 that a compile command refuses with a code.
//!
//! A flag takes its value after `=`, as the tables of ARCHITECTURE 11 write it. Values
//! that `TargetSpec` resolution rejects are diagnostics with codes, so `--target`,
//! `--cpu` and `--float` take any word here; the other values, and every malformed
//! flag, are usage messages (SPEC 13.1).

use enrang_diag::{Code, Diagnostic, Help, Milestone, did_you_mean, shown};
use enrang_driver::vm::Scope;
use enrang_testrun::shell_word;

use crate::outcome::Outcome;
use crate::report::{complaint, later_feature, noted_complaint};
use crate::table::table;

/// When diagnostics are painted.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub(crate) enum Color {
    /// As the caller decided from what stderr is.
    Auto,
    Always,
    Never,
}

impl Color {
    pub(crate) fn paints(self, auto: bool) -> bool {
        match self {
            Color::Auto => auto,
            Color::Always => true,
            Color::Never => false,
        }
    }
}

/// The common flags as given.
#[derive(Clone, Eq, PartialEq, Debug)]
pub(crate) struct Common {
    pub target: Option<String>,
    pub cpu: Option<String>,
    pub float: Option<String>,
    /// `--format=` and `--trace=`, of the commands that write a program.
    pub format: Option<String>,
    pub trace: Option<String>,
    pub color: Color,
    pub json: bool,
    /// `--emit=`'s value as written; the command checks it (M3 plan D23).
    pub emit: Option<String>,
    /// The deferred flags given, in order.
    pub deferred: Vec<&'static str>,
}

/// The flags that take a value.
const VALUED: &[&str] = &[
    "--target",
    "--cpu",
    "--float",
    "--color",
    "--error-format",
    "--emit",
];

/// Flags of SPEC 16's deferred features: `--debug-info` is EN1034, the others EN1041.
const DEFERRED_FLAGS: &[&str] = &["--debug-info", "--multiboot", "--coverage"];

const COLORS: &[&str] = &["auto", "always", "never"];
const ERROR_FORMATS: &[&str] = &["human", "json"];

/// `a`, `b` and `c`, each in backticks.
pub(crate) fn listed(names: &[&str]) -> String {
    let mut text = String::new();
    for (index, name) in names.iter().enumerate() {
        if index > 0 {
            text.push_str(if index + 1 == names.len() {
                " and "
            } else {
                ", "
            });
        }
        text.push('`');
        text.push_str(name);
        text.push('`');
    }
    text
}

/// `help`, when `args` ask for it: `--help` stands alone.
pub(crate) fn help(args: &[String], usage: &str, help: fn() -> String) -> Option<Outcome> {
    let flag = args.iter().find(|a| *a == "--help" || *a == "-h")?;
    Some(match args.len() {
        1 => Outcome::print(help()),
        _ => complaint(
            &format!("`{flag}` takes no other arguments"),
            None,
            Some(usage),
        ),
    })
}

/// Splits `args` into the common flags and the other arguments, `-` among those. Any
/// other word starting with `-` that is no flag here is a usage message, with a
/// did-you-mean over these flags and `extra`, the command's own.
pub(crate) fn parse<'a>(
    args: &'a [String],
    command: &str,
    usage: &str,
    extra: &[&str],
) -> Result<(Common, Vec<&'a str>), Outcome> {
    let mut common = Common {
        target: None,
        cpu: None,
        float: None,
        format: None,
        trace: None,
        color: Color::Auto,
        json: false,
        emit: None,
        deferred: Vec::new(),
    };
    let mut seen: Vec<&str> = Vec::new();
    let mut rest = Vec::new();
    for arg in args {
        if !arg.starts_with('-') || arg == "-" {
            rest.push(arg.as_str());
            continue;
        }
        let (name, value) = match arg.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (arg.as_str(), None),
        };
        let Some(known) = VALUED
            .iter()
            .chain(DEFERRED_FLAGS)
            .find(|flag| **flag == name)
        else {
            return Err(unknown_flag(name, value, command, usage, extra));
        };
        if seen.contains(known) {
            return Err(complaint(
                &format!("`{known}` is given twice"),
                None,
                Some(usage),
            ));
        }
        seen.push(known);
        if DEFERRED_FLAGS.contains(known) {
            common.deferred.push(known);
            continue;
        }
        let value = match value {
            Some(value) if !value.is_empty() => value,
            _ => {
                return Err(complaint(
                    &format!("`{known}` needs a value"),
                    Some(&format!("write it as `{known}=<value>`")),
                    Some(usage),
                ));
            }
        };
        match *known {
            "--target" => common.target = Some(value.to_owned()),
            "--cpu" => common.cpu = Some(value.to_owned()),
            "--float" => common.float = Some(value.to_owned()),
            "--emit" => common.emit = Some(value.to_owned()),
            "--color" => {
                common.color = match value {
                    "auto" => Color::Auto,
                    "always" => Color::Always,
                    "never" => Color::Never,
                    _ => return Err(bad_value(known, value, COLORS, usage)),
                }
            }
            _ => {
                common.json = match value {
                    "human" => false,
                    "json" => true,
                    _ => return Err(bad_value(known, value, ERROR_FORMATS, usage)),
                }
            }
        }
    }
    Ok((common, rest))
}

fn unknown_flag(
    name: &str,
    value: Option<&str>,
    command: &str,
    usage: &str,
    extra: &[&str],
) -> Outcome {
    let written = match value {
        Some(value) => format!("{name}={value}"),
        None => name.to_owned(),
    };
    let mut candidates: Vec<&str> = VALUED.iter().chain(DEFERRED_FLAGS).copied().collect();
    candidates.extend_from_slice(extra);
    let help = did_you_mean(name, &candidates).map(|close| match value {
        Some(value) if VALUED.contains(&close) => format!("did you mean `{close}={value}`?"),
        _ => format!("did you mean `{close}`?"),
    });
    complaint(
        &format!("`{}` is not a flag of `enrang {command}`", shown(&written)),
        help.as_deref(),
        Some(usage),
    )
}

fn bad_value(flag: &str, value: &str, values: &[&str], usage: &str) -> Outcome {
    let help = did_you_mean(value, values).map(|close| format!("did you mean `{flag}={close}`?"));
    noted_complaint(
        &format!("`{flag}={}` is not a value of `{flag}`", shown(value)),
        help.as_deref(),
        Some(&format!("the values of `{flag}` are {}", listed(values))),
        Some(usage),
    )
}

/// The diagnostics of the deferred flags given: EN1034, then one EN1041 naming every
/// flag it covers, since its message head is the same for each (SPEC 16).
pub(crate) fn deferred_diagnostics(deferred: &[&str]) -> Vec<Diagnostic> {
    let mut diags = Vec::new();
    if deferred.contains(&"--debug-info") {
        diags.push(
            Diagnostic::spanless(Code::EN1034, "DWARF output is not supported yet")
                .note("debug information in the DWARF format is outside the prototype")
                .with_help(Help::text("`--symbols` plus stack traces")),
        );
    }
    let later: Vec<&str> = deferred
        .iter()
        .copied()
        .filter(|flag| *flag != "--debug-info")
        .collect();
    if !later.is_empty() {
        let verb = if later.len() == 1 { "is" } else { "are" };
        let instead = |flag: &&str| match *flag {
            "--multiboot" => "Boot through `--image`",
            _ => "the VM counts blocks internally but reports no coverage yet",
        };
        let help: Vec<&str> = later.iter().map(instead).collect();
        diags.push(
            Diagnostic::spanless(Code::EN1041, "this flag is not supported yet")
                .note(format!("{} {verb} outside the prototype", listed(&later)))
                .with_help(Help::text(help.join("; "))),
        );
    }
    diags
}

/// A flag of one command, as its help shows it: `--bail`, `--fuel=<n>`,
/// `--allow-read[=<paths>]` or `-t <pattern>`.
#[derive(Copy, Clone)]
pub(crate) struct Flag(pub &'static str, pub &'static str);

/// A flag that a later milestone delivers: its name, when, and what will do it.
pub(crate) struct LaterFlag(pub &'static str, pub Milestone, pub &'static str);

impl Flag {
    pub(crate) fn name(&self) -> &'static str {
        let end = self.0.find(['=', '[', ' ']);
        &self.0[..end.unwrap_or(self.0.len())]
    }

    /// What follows the name: `=` for a value, `[` for one that may be left out,
    /// a space for one that is the next word, or nothing.
    fn takes(&self) -> Option<char> {
        self.0[self.name().len()..].chars().next()
    }
}

/// `flags` and `--help`, for a help page.
pub(crate) fn rows(flags: &[Flag], common: &[(&str, &str)]) -> String {
    let own = flags.iter().map(|f| (f.0, f.1));
    let all = own.chain(common.iter().copied());
    listed_rows(all.chain([("-h, --help", "Print this help")]))
}

/// `flags`, for a second list of them on a help page.
pub(crate) fn more_rows(flags: &[Flag]) -> String {
    listed_rows(flags.iter().map(|f| (f.0, f.1)))
}

fn listed_rows<'a>(rows: impl Iterator<Item = (&'a str, &'a str)>) -> String {
    let rows: Vec<Vec<String>> = rows
        .map(|(form, what)| vec![format!("  {form}"), what.to_owned()])
        .collect();
    table(&rows)
}

/// What a command was given of its own flags.
pub(crate) struct Given {
    values: Vec<(&'static str, Option<String>)>,
    usage: &'static str,
}

/// Takes a command's own `flags` out of `args`; the rest is for [`parse`].
pub(crate) fn split(
    args: &[String],
    command: &str,
    usage: &'static str,
    flags: &[Flag],
    later: &[LaterFlag],
) -> Result<(Given, Vec<String>), Outcome> {
    let mut given = Given {
        values: Vec::new(),
        usage,
    };
    let mut rest = Vec::new();
    let mut words = args.iter();
    while let Some(word) = words.next() {
        let (name, value) = match word.split_once('=') {
            Some((name, value)) => (name, Some(value.to_owned())),
            None => (word.as_str(), None),
        };
        if let Some(LaterFlag(_, since, delivers)) = later.iter().find(|f| f.0 == name) {
            return Err(later_feature(
                &format!("{command} {name}"),
                *since,
                delivers,
            ));
        }
        let Some(flag) = flags.iter().find(|f| f.name() == name) else {
            rest.push(word.clone());
            continue;
        };
        let takes = flag.takes();
        if takes != Some('[') && given.has(name) {
            return Err(complaint(
                &format!("`{name}` is given twice"),
                None,
                Some(usage),
            ));
        }
        let value = match (takes, value) {
            (Some(' '), None) => words.next().cloned(),
            (_, value) => value,
        };
        // An empty name in a list, as an unset shell variable leaves, is no name: read
        // as no list, `--allow-read=` would allow every path.
        if takes == Some('[')
            && let Some(list) = &value
            && list.split(',').any(str::is_empty)
        {
            return Err(complaint(
                &format!("`{name}={list}` has an empty name in its list"),
                Some(&format!("write it as `{}`", flag.0)),
                Some(usage),
            ));
        }
        let value = value.filter(|v| !v.is_empty());
        match (takes, &value) {
            (Some('=' | ' '), None) => {
                return Err(complaint(
                    &format!("`{name}` needs a value"),
                    Some(&format!("write it as `{}`", flag.0)),
                    Some(usage),
                ));
            }
            (None, Some(_)) => {
                let text = format!("`{name}` takes no value");
                return Err(complaint(&text, None, Some(usage)));
            }
            _ => given.values.push((flag.name(), value)),
        }
    }
    Ok((given, rest))
}

impl Given {
    /// Those of `names` that were given, as they are written, with a space before each.
    pub(crate) fn again(&self, names: &[&str]) -> String {
        let given = self.values.iter().filter(|(name, _)| names.contains(name));
        given
            .map(|(name, value)| match value {
                None => format!(" {name}"),
                Some(v) => format!(" {name}={}", shell_word(v)),
            })
            .collect()
    }

    pub(crate) fn has(&self, name: &str) -> bool {
        self.values.iter().any(|v| v.0 == name)
    }

    pub(crate) fn value(&self, name: &str) -> Option<&str> {
        self.values.iter().find(|v| v.0 == name)?.1.as_deref()
    }

    /// The paths or names a grant lists; all of them for a flag with no list.
    pub(crate) fn scope(&self, name: &str) -> Scope {
        let mut listed = Vec::new();
        for (_, value) in self.values.iter().filter(|v| v.0 == name) {
            match value {
                None => return Scope::All,
                Some(names) => listed.extend(names.split(',').map(str::to_owned)),
            }
        }
        match listed.is_empty() {
            true => Scope::None,
            false => Scope::Only(listed),
        }
    }

    pub(crate) fn one_of(
        &self,
        name: &str,
        values: &[&'static str],
    ) -> Result<Option<&'static str>, Outcome> {
        let Some(value) = self.value(name) else {
            return Ok(None);
        };
        match values.iter().find(|v| **v == value) {
            Some(known) => Ok(Some(known)),
            None => Err(bad_value(name, value, values, self.usage)),
        }
    }

    pub(crate) fn number(&self, name: &str) -> Result<Option<u64>, Outcome> {
        let digits = |v: &str| v.replace('_', "").parse().ok();
        self.read(name, "a whole number", digits)
    }

    /// A number of bytes: `65536`, `64K`, `64M` or `1G`.
    pub(crate) fn size(&self, name: &str) -> Result<Option<u64>, Outcome> {
        self.read(name, "a size such as `64M`", |v| {
            let (digits, unit) = match v.char_indices().next_back()? {
                (at, 'K') => (&v[..at], 1 << 10),
                (at, 'M') => (&v[..at], 1 << 20),
                (at, 'G') => (&v[..at], 1 << 30),
                _ => (v, 1),
            };
            digits.parse::<u64>().ok()?.checked_mul(unit)
        })
    }

    pub(crate) fn read<T>(
        &self,
        name: &str,
        what: &str,
        read: impl Fn(&str) -> Option<T>,
    ) -> Result<Option<T>, Outcome> {
        let Some(value) = self.value(name) else {
            return Ok(None);
        };
        match read(value) {
            Some(n) => Ok(Some(n)),
            None => {
                let text = format!("`{name}={}` is not {what}", shown(value));
                Err(complaint(&text, None, Some(self.usage)))
            }
        }
    }
}
