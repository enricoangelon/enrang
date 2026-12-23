//! `as`, which assembles a list of lines in one run and says for each what it made of it.

use std::collections::BTreeMap;
use std::path::Path;

use enrang_testkit::elf::Elf;
use enrang_testkit::{TempDir, tool};
use enrang_x86::Mode;

/// What `as` made of one line: its bytes, or the errors.
pub type Outcome = Result<Vec<u8>, Vec<String>>;

/// A run of `as`.
pub struct Run {
    /// One for each line, in order.
    pub outcomes: Vec<Outcome>,
    /// Errors about no line, such as a `-march` that does not exist.
    pub fatal: Vec<String>,
}

pub fn directives(mode: Mode) -> String {
    let bits = match mode {
        Mode::M16 => 16,
        Mode::M32 => 32,
        Mode::M64 => 64,
    };
    format!(".intel_syntax noprefix\n.code{bits}\n")
}

/// The same with a `%` before each register, so that a name is never taken for a symbol.
pub fn strict_directives(mode: Mode) -> String {
    directives(mode).replace("noprefix", "prefix")
}

/// Assembles `lines` after `head`, for `march` if one is given. The object goes to `object`
/// if there is one, and exists only if no line has an error.
pub fn assemble(
    wide: bool,
    march: Option<&str>,
    head: &str,
    lines: &[String],
    object: Option<&Path>,
) -> Run {
    let dir = TempDir::new("gas");
    let source = dir.write("in.s", &format!("{head}{}\n", lines.join("\n")));
    let listing = dir.join("out.lst");
    let mut command = tool("as").expect("`as` was there").command();
    command
        .arg(if wide { "--64" } else { "--32" })
        .arg("--listing-lhs-width=8")
        .arg(format!("-aln={}", listing.display()))
        .arg("-o")
        .arg(object.map_or_else(|| dir.join("out.o"), Path::to_owned))
        .arg(&source);
    if let Some(march) = march {
        command.arg(format!("-march={march}"));
    }
    let ran = command.output().expect("cannot run `as`");

    let first = head.lines().count() + 1;
    let mut errors: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    let mut fatal = Vec::new();
    let place = format!("{}:", source.display());
    for line in String::from_utf8_lossy(&ran.stderr).lines() {
        let numbered = (line.strip_prefix(&place)).and_then(|rest| rest.split_once(": "));
        let error = numbered.and_then(|(n, message)| Some((n, message.strip_prefix("Error: ")?)));
        match error {
            Some((n, message)) => {
                let n: usize = n.parse().expect("a line number");
                errors.entry(n).or_default().push(message.to_owned());
            }
            None if line.contains("Assembler messages:") || line.contains(": Warning: ") => {}
            None => fatal.push(line.to_owned()),
        }
    }

    let mut outcomes = vec![Ok(Vec::new()); lines.len()];
    let listing = std::fs::read_to_string(listing).unwrap_or_default();
    for line in listing.lines() {
        // `   3 0000 668CD8   \tmov ax, ds`. A warning has asterisks for a number.
        let Some((left, _)) = line.split_once('\t') else {
            continue;
        };
        let mut words = left.split_whitespace();
        let Some(n) = words.next().and_then(|n| n.parse::<usize>().ok()) else {
            continue;
        };
        if let (Some(i), Some(_)) = (n.checked_sub(first), words.next())
            && let Some(Ok(bytes)) = outcomes.get_mut(i)
        {
            bytes.extend(words.flat_map(hex));
        }
    }
    for (n, messages) in errors {
        outcomes[n - first] = Err(messages);
    }
    Run { outcomes, fatal }
}

/// The object file `as` makes of `source`, whose sections and symbols [`Elf`] finds.
///
/// `-n` keeps it from filling an alignment with long `nop`s.
pub fn object(wide: bool, source: &str) -> (Elf, Vec<u8>) {
    let dir = TempDir::new("gas-object");
    let object = dir.join("out.o");
    let ran = (tool("as").expect("`as` was there").command())
        .args([if wide { "--64" } else { "--32" }, "-n", "-o"])
        .args([&object, &dir.write("in.s", source)])
        .output()
        .expect("cannot run `as`");
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    let bytes = std::fs::read(object).expect("`as` wrote it");
    (Elf::parse(&bytes).expect("a sound object file"), bytes)
}

fn hex(digits: &str) -> Vec<u8> {
    (0..digits.len() / 2)
        .map(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).expect("hexadecimal"))
        .collect()
}
