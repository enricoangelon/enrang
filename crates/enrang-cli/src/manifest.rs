//! `enrang.json` (ARCHITECTURE 11): `{"name":"hello","entry":"src/main.en",
//! "target":"x86_64-linux"}`, optionally `cpu`, `float` and `base`.
//!
//! It is read from the working directory. Its `entry` is the file a command takes
//! when it is given none, and `target`, `cpu` and `float` are defaults that the
//! flags of the same names override. A malformed file is a usage message: SPEC 13.2
//! has no code for it.

use std::fs;
use std::io;
use std::path::Path;

use enrang_diag::{did_you_mean, shown};

use crate::flags::listed;
use crate::json::{Value, parse};
use crate::outcome::Outcome;
use crate::report::{complaint, noted_complaint};

/// The file's name.
pub(crate) const FILE: &str = "enrang.json";

/// Its keys, in the order ARCHITECTURE 11 names them.
const KEYS: &[&str] = &["name", "entry", "target", "cpu", "float", "base"];

/// What a command reads from the file. `base` is for the flat and image outputs of
/// `build`, so no command reads it yet; its type is still checked.
#[derive(Clone, Default, Eq, PartialEq, Debug)]
pub(crate) struct Manifest {
    pub name: Option<String>,
    pub entry: Option<String>,
    pub target: Option<String>,
    pub cpu: Option<String>,
    pub float: Option<String>,
}

/// The manifest in `dir`, or `None` when there is no such file.
pub(crate) fn read(dir: &Path) -> Result<Option<Manifest>, Outcome> {
    let bytes = match fs::read(dir.join(FILE)) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => {
            return Err(complaint(
                &format!("cannot read {FILE}: {}", error.kind()),
                None,
                None,
            ));
        }
    };
    let invalid = |text: &str, at: usize| {
        let (line, column) = line_and_column(text, at);
        let last = text[..at].trim_end().ends_with(',');
        let help = match text[at..].chars().next() {
            Some('}' | ']') if last => Some("JSON takes no comma after the last value"),
            Some('/') => Some("JSON has no comments"),
            _ => None,
        };
        complaint(
            &format!("{FILE} is not valid JSON: line {line}, column {column}"),
            help,
            None,
        )
    };
    let text = match std::str::from_utf8(&bytes) {
        Ok(text) => text,
        Err(error) => {
            let valid = std::str::from_utf8(&bytes[..error.valid_up_to()]).unwrap_or_default();
            return Err(invalid(valid, valid.len()));
        }
    };
    // The mark some editors put first, as in a source file.
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let value = parse(text).map_err(|at| invalid(text, at))?;
    let Value::Object(fields) = value else {
        return Err(complaint(
            &format!("{FILE} must hold one object"),
            None,
            None,
        ));
    };
    let mut manifest = Manifest::default();
    for (key, value) in fields {
        if !KEYS.contains(&key.as_str()) {
            return Err(unknown_key(&key));
        }
        let text = match value {
            Value::Str(text) => text,
            Value::Number if key == "base" => continue,
            _ if key == "base" => return Err(wrong_type(&key, "a string or a number")),
            _ => return Err(wrong_type(&key, "a string")),
        };
        match key.as_str() {
            "name" => manifest.name = Some(text),
            "entry" => manifest.entry = Some(text),
            "target" => manifest.target = Some(text),
            "cpu" => manifest.cpu = Some(text),
            "float" => manifest.float = Some(text),
            _ => {}
        }
    }
    Ok(Some(manifest))
}

fn wrong_type(key: &str, wanted: &str) -> Outcome {
    complaint(
        &format!("`{}` in {FILE} must be {wanted}", shown(key)),
        None,
        None,
    )
}

fn unknown_key(key: &str) -> Outcome {
    let help = did_you_mean(key, KEYS).map(|close| format!("did you mean `{close}`?"));
    noted_complaint(
        &format!("`{}` in {FILE} is not one of its keys", shown(key)),
        help.as_deref(),
        Some(&format!("the keys of {FILE} are {}", listed(KEYS))),
        None,
    )
}

/// The line and column of a byte offset, both from 1, columns in characters.
fn line_and_column(text: &str, at: usize) -> (usize, usize) {
    let before = &text[..at.min(text.len())];
    let line = before.matches('\n').count() + 1;
    let start = before.rfind('\n').map_or(0, |newline| newline + 1);
    (line, before[start..].chars().count() + 1)
}

#[cfg(test)]
mod tests {
    use super::line_and_column;

    #[test]
    fn positions_count_lines_and_characters() {
        assert_eq!(line_and_column("ab", 1), (1, 2));
        assert_eq!(line_and_column("a\néb", 4), (2, 2));
        assert_eq!(line_and_column("a\n", 2), (2, 1));
    }
}
