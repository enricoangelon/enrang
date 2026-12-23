//! The values a report shows, as SPEC 4.4 prints one inside another, and how two of
//! them differ (TESTING 5, 9).

use std::fmt;

/// The width past which a value takes a line for each part.
const WIDTH: usize = 72;
/// The lines a difference may take, and those that only one side has in a row.
const MOST_LINES: usize = 60;
const MOST_ALIKE: usize = 24;
/// The lines both sides have that stand around a difference.
const AROUND: usize = 3;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    /// A number but a float, a `bool` or an address, as it prints.
    Plain(String),
    Float {
        text: String,
        bits: u64,
        size: usize,
    },
    Text(String),
    /// What a written `fmt` printed.
    Printed(String),
    /// An object type's value has no name; a case's is `Shape.Circle`.
    Object {
        name: String,
        fields: Vec<(String, Value)>,
    },
    List(Vec<Value>),
    Null,
    /// `void`.
    Nothing,
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Plain(text) | Value::Printed(text) | Value::Float { text, .. } => {
                f.write_str(text)
            }
            Value::Text(text) => quoted(text, f),
            Value::Object { name, fields } if fields.is_empty() => {
                f.write_str(if name.is_empty() { "{}" } else { name })
            }
            Value::Object { name, fields } => {
                f.write_str(&opening(name))?;
                for (i, (field, value)) in fields.iter().enumerate() {
                    write!(f, "{}{field}: {value}", if i > 0 { ", " } else { " " })?;
                }
                f.write_str(" }")
            }
            Value::List(items) => {
                f.write_str("[")?;
                for (i, item) in items.iter().enumerate() {
                    write!(f, "{}{item}", if i > 0 { ", " } else { "" })?;
                }
                f.write_str("]")
            }
            Value::Null => f.write_str("null"),
            Value::Nothing => f.write_str("void"),
        }
    }
}

fn opening(name: &str) -> String {
    match name {
        "" => "{".to_owned(),
        _ => format!("{name} {{"),
    }
}

/// `text` in single quotes (SPEC 4.4).
fn quoted(text: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str("'")?;
    for c in text.chars() {
        match c {
            '\\' => f.write_str("\\\\")?,
            '\'' => f.write_str("\\'")?,
            '\n' => f.write_str("\\n")?,
            '\t' => f.write_str("\\t")?,
            '\r' => f.write_str("\\r")?,
            '\0' => f.write_str("\\0")?,
            c if c < ' ' || c == '\u{7f}' => write!(f, "\\x{:02X}", u32::from(c))?,
            c => write!(f, "{c}")?,
        }
    }
    f.write_str("'")
}

/// `text`, cut to about `most` characters.
pub fn cut(text: &str, most: usize) -> String {
    match text.char_indices().nth(most) {
        Some((at, _)) => format!("{}…", &text[..at]),
        None => text.to_owned(),
    }
}

impl Value {
    /// The value on one line, or, when that is too long, with a line for each part.
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.lay("", "", 0, &mut out);
        out
    }

    fn lay(&self, before: &str, after: &str, depth: usize, out: &mut Vec<String>) {
        let indent = "  ".repeat(depth);
        let line = format!("{indent}{before}{self}{after}");
        let fits = line.chars().count() <= WIDTH;
        match self {
            Value::Object { name, fields } if !fits && !fields.is_empty() => {
                out.push(format!("{indent}{before}{}", opening(name)));
                for (field, value) in fields {
                    value.lay(&format!("{field}: "), ",", depth + 1, out);
                }
                out.push(format!("{indent}}}{after}"));
            }
            Value::List(items) if !fits && !items.is_empty() => {
                out.push(format!("{indent}{before}["));
                for item in items {
                    item.lay("", ",", depth + 1, out);
                }
                out.push(format!("{indent}]{after}"));
            }
            _ => out.extend(line.split('\n').map(str::to_owned)),
        }
    }
}

/// Where two values differ, and both written as one: a line both have after two
/// spaces, the expected one's after `- ` and the actual one's after `+ `.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Difference {
    pub paths: Vec<String>,
    pub lines: Vec<String>,
}

pub fn difference(expected: &Value, actual: &Value) -> Difference {
    let mut out = Difference::default();
    let place = Place {
        path: String::new(),
        before: String::new(),
        after: "",
        depth: 0,
    };
    out.walk(expected, actual, &place);
    if out.lines.len() > MOST_LINES {
        out.focus();
    }
    out
}

fn more(mark: char, lines: usize) -> String {
    format!("{mark} … {lines} more lines")
}

fn shorten(lines: &mut Vec<String>, most: usize, mark: char) {
    if lines.len() > most {
        let rest = lines.split_off(most).len();
        lines.push(more(mark, rest));
    }
}

/// Where a part stands: how it is reached, what its line has around it, and how
/// deep it is.
struct Place {
    path: String,
    before: String,
    after: &'static str,
    depth: usize,
}

impl Place {
    fn part(&self, path: String, before: String) -> Place {
        Place {
            path,
            before,
            after: ",",
            depth: self.depth + 1,
        }
    }

    fn line(&self, mark: char, text: &str) -> String {
        let indent = "  ".repeat(self.depth);
        format!("{mark} {indent}{}{text}", self.before)
    }
}

impl Difference {
    /// Leaves out what stands far from where they differ, and starts what is left at
    /// the margin.
    fn focus(&mut self) {
        let differs = |l: &String| !l.starts_with(' ');
        let first = self.lines.iter().position(differs).unwrap_or(0);
        let last = self.lines.iter().rposition(differs).unwrap_or(0);
        let mut kept = self.lines.split_off(first.saturating_sub(AROUND));
        let before = self.lines.len();
        let after = kept
            .split_off(kept.len().min(last + 1 + AROUND - before))
            .len();
        shorten(&mut kept, MOST_LINES, ' ');
        // Each line starts with its mark and a space.
        let indents = kept.iter().map(|l| l.len() - l[2..].trim_start().len() - 2);
        let shared = indents.min().unwrap_or(0);
        let kept = kept
            .iter()
            .map(|l| format!("{}{}", &l[..2], &l[2 + shared..]));
        self.lines = Vec::from_iter((before > 0).then(|| more(' ', before)));
        self.lines.extend(kept);
        self.lines.extend((after > 0).then(|| more(' ', after)));
    }

    fn walk(&mut self, expected: &Value, actual: &Value, at: &Place) {
        if expected == actual {
            let text = cut(&expected.to_string(), WIDTH);
            self.lines
                .push(at.line(' ', &format!("{text}{}", at.after)));
            return;
        }
        match (expected, actual) {
            (
                Value::Object { name, fields },
                Value::Object {
                    name: other,
                    fields: others,
                },
            ) if name == other && !fields.is_empty() => {
                self.lines.push(at.line(' ', &opening(name)));
                for ((field, x), (_, y)) in fields.iter().zip(others) {
                    let place = at.part(format!("{}.{field}", at.path), format!("{field}: "));
                    self.walk(x, y, &place);
                }
                self.close('}', at);
            }
            (Value::List(x), Value::List(y)) if !x.is_empty() && !y.is_empty() => {
                self.lines.push(at.line(' ', "["));
                self.lists(x, y, at);
                self.close(']', at);
            }
            _ => {
                self.paths.push(at.path.clone());
                self.one('-', expected, "expected", at);
                self.one('+', actual, "actual", at);
            }
        }
    }

    fn close(&mut self, end: char, at: &Place) {
        let indent = "  ".repeat(at.depth);
        self.lines.push(format!("  {indent}{end}{}", at.after));
    }

    /// One side's own value, with a note of whose it is.
    fn one(&mut self, mark: char, value: &Value, whose: &str, at: &Place) {
        let mut lines = value.lines();
        if let Some(last) = lines.last_mut() {
            last.push_str(at.after);
        }
        lines[0] = at.line(mark, &format!("{}   {whose}", lines[0]));
        let indent = "  ".repeat(at.depth);
        for line in &mut lines[1..] {
            *line = format!("{mark} {indent}{line}");
        }
        shorten(&mut lines, MOST_ALIKE, mark);
        self.lines.extend(lines);
    }

    /// Two lists: what both start and end with, and between them pairs, then what
    /// one has alone.
    fn lists(&mut self, x: &[Value], y: &[Value], at: &Place) {
        let start = (x.iter().zip(y)).take_while(|(a, b)| a == b).count();
        let rest = (x[start..].iter().rev()).zip(y[start..].iter().rev());
        let end = rest.take_while(|(a, b)| a == b).count();
        self.same(&x[..start], at);
        let (x_end, y_end) = (x.len() - end, y.len() - end);
        for i in start..x_end.max(y_end) {
            let place = at.part(format!("{}[{i}]", at.path), String::new());
            match (i < x_end, i < y_end) {
                (true, true) => self.walk(&x[i], &y[i], &place),
                (true, false) => {
                    self.paths.push(place.path.clone());
                    self.one('-', &x[i], "expected", &place);
                }
                _ => {
                    self.paths.push(place.path.clone());
                    self.one('+', &y[i], "actual", &place);
                }
            }
        }
        self.same(&x[x_end..], at);
    }

    /// Elements both lists have, a long run of them as its first and last.
    fn same(&mut self, items: &[Value], at: &Place) {
        let place = at.part(String::new(), String::new());
        let line = |v: &Value| place.line(' ', &format!("{},", cut(&v.to_string(), WIDTH)));
        match items {
            [first, .., last] if items.len() > 4 => {
                self.lines.push(line(first));
                let between = format!("… {} equal elements", items.len() - 2);
                self.lines.push(place.line(' ', &between));
                self.lines.push(line(last));
            }
            _ => self.lines.extend(items.iter().map(line)),
        }
    }
}

/// How two texts differ, line by line: the lines that do, with a few of those around
/// them, marked as [`Difference::lines`] are.
pub fn line_difference(expected: &str, actual: &str) -> Vec<String> {
    let (x, y): (Vec<&str>, Vec<&str>) = (expected.lines().collect(), actual.lines().collect());
    let start = (x.iter().zip(&y)).take_while(|(a, b)| a == b).count();
    let rest = x[start..].iter().rev().zip(y[start..].iter().rev());
    let end = rest.take_while(|(a, b)| a == b).count();
    let mut out = Vec::new();
    let mut add = |mark: char, lines: &[&str]| {
        let mut lines: Vec<String> = lines.iter().map(|l| format!("{mark} {l}")).collect();
        shorten(&mut lines, MOST_ALIKE, mark);
        out.extend(lines);
    };
    add(' ', &x[start.saturating_sub(AROUND)..start]);
    add('-', &x[start..x.len() - end]);
    add('+', &y[start..y.len() - end]);
    add(' ', &x[x.len() - end..][..end.min(AROUND)]);
    out
}
