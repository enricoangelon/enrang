//! The `[places]` section of an interface file: where each part of the stored code was
//! in the module's source, so an error found in it can still name a line and a column.
//! The file has none of the source's text.
//!
//! One line per body, one word per span in the order of `Body::spans_mut`: `4:3-17` on
//! one line, `4:3-6:2` over several, `-` for a part that was nowhere. A reader gets a
//! blank text that has all those places, so a span of stored code is a span like any
//! other, in a file of its own ([`FileOrigin::Stored`](enrang_base::FileOrigin)).

use std::collections::BTreeMap;

use enrang_base::{BytePos, FileId, SourceFile, SourceMap, Span};
use enrang_mir::Body;

/// The most a blank text may take. A source of this size would be compiled in minutes,
/// and only a made-up file names places further on.
const LIMIT: usize = 1 << 26;

/// The line of `body`, whose code comes from `file`.
pub fn line(map: &SourceMap, file: FileId, body: &Body) -> String {
    let mut body = body.clone();
    let words = body.spans_mut().into_iter().map(|span| {
        let source = map.file(file);
        if span.is_dummy() || span.lo < source.start || span.hi > source.end() {
            return "-".to_owned();
        }
        let (lo, hi) = (map.loc(span.lo), map.loc(span.hi));
        match lo.line == hi.line {
            true => format!("{}:{}-{}", lo.line, lo.col, hi.col),
            false => format!("{}:{}-{}:{}", lo.line, lo.col, hi.line, hi.col),
        }
    });
    let words: Vec<String> = words.collect();
    format!("{}\n", words.join(" "))
}

/// A line and a column, from 1.
type Loc = (usize, usize);

/// The two ends of a word; `None` for `-`.
fn ends(word: &str) -> Result<Option<(Loc, Loc)>, String> {
    if word == "-" {
        return Ok(None);
    }
    let read = || {
        let number = |s: &str| s.parse::<usize>().ok().filter(|&n| n > 0);
        let loc = |s: &str| -> Option<Loc> {
            let (line, col) = s.split_once(':')?;
            Some((number(line)?, number(col)?))
        };
        let (lo, hi) = word.split_once('-')?;
        let lo = loc(lo)?;
        let hi = match hi.contains(':') {
            true => loc(hi)?,
            false => (lo.0, number(hi)?),
        };
        (lo <= hi && hi.0 <= LIMIT && hi.1 <= LIMIT && lo.1 <= LIMIT).then_some((lo, hi))
    };
    (read().map(Some)).ok_or_else(|| format!("names a place `{word}`, which is none"))
}

/// A blank text with every place `section` names.
pub fn blank(section: &str) -> Result<String, String> {
    let mut widths: BTreeMap<usize, usize> = BTreeMap::new();
    for word in section.split_whitespace() {
        if let Some((lo, hi)) = ends(word)? {
            for (line, col) in [lo, hi] {
                let width = widths.entry(line).or_default();
                *width = (*width).max(col - 1);
            }
        }
    }
    let lines = widths.last_key_value().map_or(1, |(line, _)| *line);
    let size = widths.values().fold(lines, |a, w| a.saturating_add(*w));
    if size > LIMIT {
        return Err("names places past the end of any source".to_owned());
    }
    let mut out = String::with_capacity(size);
    for line in 1..=lines {
        if line > 1 {
            out.push('\n');
        }
        out.extend(std::iter::repeat_n(
            ' ',
            widths.get(&line).copied().unwrap_or(0),
        ));
    }
    Ok(out)
}

/// Gives each body its spans in `file`, the blank text of `section`.
pub fn set(bodies: &mut [Body], section: &str, file: &SourceFile) -> Result<(), String> {
    let mut lines = section.lines();
    for body in &mut *bodies {
        let mut spans = body.spans_mut().into_iter();
        for word in lines.next().unwrap_or_default().split(' ') {
            let Some(span) = spans.next() else {
                return Err("names more places than its code has".to_owned());
            };
            *span = match ends(word)? {
                None => Span::DUMMY,
                Some((lo, hi)) => Span {
                    lo: at(file, lo)?,
                    hi: at(file, hi)?,
                },
            };
        }
        if spans.next().is_some() {
            return Err("names fewer places than its code has".to_owned());
        }
    }
    match lines.next() {
        Some(_) => Err("names the places of code it does not have".to_owned()),
        None => Ok(()),
    }
}

fn at(file: &SourceFile, (line, col): Loc) -> Result<BytePos, String> {
    let start = file.line_starts.get(line - 1).copied();
    let at = start.map(|s| s as usize + col - 1);
    let at = at.filter(|&at| at <= file.text.len());
    let at = at.ok_or_else(|| format!("names a place `{line}:{col}`, which is none"))?;
    Ok(file.start + at as u32)
}
