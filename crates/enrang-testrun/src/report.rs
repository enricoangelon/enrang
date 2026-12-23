//! What a run prints (TESTING 8 and 9): on stdout how the tests went, on stderr what
//! compiling them reported.

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::time::Duration;

use crate::{FileOutcome, Outcome, Report, Reporter, Status, TestConfig, Trouble};

struct Counts {
    passed: usize,
    failed: usize,
    skipped: usize,
    todo: usize,
    native_only: usize,
    total: usize,
}

pub fn render(cfg: &TestConfig, files: &[FileOutcome], time: Option<Duration>) -> Report {
    let count = |status| {
        let all = files.iter().flat_map(|f| &f.tests);
        all.filter(|t| t.status == status).count()
    };
    let broken = files.iter().filter(|f| f.trouble.is_some()).count();
    let mut counts = Counts {
        passed: count(Status::Pass),
        // A file with no results is one failure.
        failed: count(Status::Fail) + broken,
        skipped: count(Status::Skip),
        todo: count(Status::Todo),
        native_only: count(Status::NativeOnly),
        total: 0,
    };
    counts.total =
        counts.passed + counts.failed + counts.skipped + counts.todo + counts.native_only;
    let mut stderr = String::new();
    // What the compiler says of a file is mostly the same for every target.
    let mut said = BTreeSet::new();
    for f in files {
        if f.stderr.is_empty() || !said.insert((&f.path, &f.stderr)) {
            continue;
        }
        if !stderr.is_empty() {
            stderr.push('\n');
        }
        stderr.push_str(&f.stderr);
    }
    let stdout = match cfg.reporter {
        Reporter::Pretty => pretty(cfg, files, &counts, time),
        Reporter::Dots => dots(files, &counts, time),
        Reporter::Json => json(cfg, files, &counts),
        Reporter::Junit => junit(cfg, files, &counts),
    };
    Report {
        stdout,
        stderr,
        failed: counts.failed > 0,
    }
}

/// A file's name, with the target it was built for when there is more than one.
fn named(cfg: &TestConfig, f: &FileOutcome) -> String {
    match cfg.cells.len() {
        1 => f.path.clone(),
        _ => format!("{} on {}", f.path, f.cell),
    }
}

fn pretty(
    cfg: &TestConfig,
    files: &[FileOutcome],
    counts: &Counts,
    time: Option<Duration>,
) -> String {
    let mut out = String::new();
    for f in files {
        let word = if f.failed() { "FAIL" } else { "PASS" };
        let how = f.trouble.map_or("", Trouble::shown);
        let _ = writeln!(out, "{word} {}{how}", named(cfg, f));
        for t in &f.tests {
            let how = match t.status {
                Status::Pass => "",
                Status::Fail => "  FAILED",
                Status::Skip => "  SKIPPED",
                Status::Todo => "  TODO",
                Status::NativeOnly => "  NATIVE ONLY",
            };
            let _ = writeln!(out, "  {}{how}{}", t.id, t.remark);
        }
    }
    if !files.is_empty() {
        out.push('\n');
    }
    out + &blocks(files) + &totals(counts, time)
}

/// One character for each test, and what failed after them.
fn dots(files: &[FileOutcome], counts: &Counts, time: Option<Duration>) -> String {
    let mut out = String::new();
    for f in files {
        if f.trouble.is_some() {
            out.push('F');
        }
        out.extend(f.tests.iter().map(|t| match t.status {
            Status::Pass => '.',
            Status::Fail => 'F',
            Status::Skip => 's',
            Status::Todo => 't',
            Status::NativeOnly => 'n',
        }));
    }
    format!("{out}\n\n{}{}", blocks(files), totals(counts, time))
}

/// Each failure's block, a blank line after it.
fn blocks(files: &[FileOutcome]) -> String {
    let all = files.iter().flat_map(|f| &f.tests);
    let failed = all.filter(|t| !t.block.is_empty());
    failed.map(|t| format!("{}\n", t.block)).collect()
}

fn totals(c: &Counts, time: Option<Duration>) -> String {
    let mut parts = Vec::new();
    for (n, what, always) in [
        (c.failed, "failed", false),
        (c.passed, "passed", true),
        (c.skipped, "skipped", false),
        (c.todo, "todo", false),
        (c.native_only, "native-only", false),
        (c.total, "total", true),
    ] {
        if always || n > 0 {
            parts.push(format!("{n} {what}"));
        }
    }
    let mut out = format!("Tests  {}\n", parts.join(", "));
    if let Some(time) = time {
        let _ = writeln!(out, "Time  {} ms", time.as_millis());
    }
    out
}

/// Version 1 of the events, one JSON object a line.
fn json(cfg: &TestConfig, files: &[FileOutcome], c: &Counts) -> String {
    let row = match cfg.cells.as_slice() {
        [cell] => cell.target.name,
        _ => "matrix",
    };
    let mut out = format!(
        "{{\"v\":1,\"event\":\"run_start\",\"target\":\"{row}\",\"files\":{}}}\n",
        files.len()
    );
    let mut line = |f: &FileOutcome, t: Option<&Outcome>| {
        let status = match t.map(|t| t.status) {
            Some(Status::Pass) => "pass",
            Some(Status::Fail) | None => "fail",
            Some(Status::Skip) => "skip",
            Some(Status::Todo) => "todo",
            Some(Status::NativeOnly) => "native_only",
        };
        let id = string(t.map_or("", |t| &t.id));
        let _ = write!(
            out,
            "{{\"v\":1,\"event\":\"test\",\"id\":{id},\"file\":{},\"status\":\"{status}\"",
            string(&f.path)
        );
        if let Some(code) = t.and_then(|t| t.code) {
            let _ = write!(out, ",\"code\":\"{code}\"");
        }
        if let Some(fuel) = t.and_then(|t| t.fuel) {
            let _ = write!(out, ",\"fuel\":{fuel}");
        }
        let _ = writeln!(out, ",\"cell\":\"{}\"}}", f.cell);
    };
    for f in files {
        if f.trouble.is_some() {
            line(f, None);
        }
        for t in &f.tests {
            line(f, Some(t));
        }
    }
    let _ = writeln!(
        out,
        "{{\"v\":1,\"event\":\"run_end\",\"passed\":{},\"failed\":{},\"skipped\":{},\"native_only\":{},\"total\":{}}}",
        c.passed,
        c.failed,
        c.skipped + c.todo,
        c.native_only,
        c.total
    );
    out
}

fn string(text: &str) -> String {
    let mut out = "\"".to_owned();
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn junit(cfg: &TestConfig, files: &[FileOutcome], c: &Counts) -> String {
    let mut out = "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n".to_owned();
    let _ = writeln!(
        out,
        "<testsuites tests=\"{}\" failures=\"{}\" skipped=\"{}\">",
        c.total,
        c.failed,
        c.skipped + c.todo + c.native_only
    );
    for f in files {
        let count = |status| f.tests.iter().filter(|t| t.status == status).count();
        let broken = usize::from(f.trouble.is_some());
        let _ = writeln!(
            out,
            "  <testsuite name=\"{}\" tests=\"{}\" failures=\"{}\">",
            xml(&named(cfg, f)),
            f.tests.len() + broken,
            count(Status::Fail) + broken
        );
        if f.trouble.is_some() {
            let _ = writeln!(
                out,
                "    <testcase name=\"{0}\" classname=\"{0}\">\n      <failure>{1}</failure>\n    </testcase>",
                xml(&f.path),
                xml(&f.stderr)
            );
        }
        for t in &f.tests {
            let _ = write!(
                out,
                "    <testcase name=\"{}\" classname=\"{}\"",
                xml(&t.id),
                xml(&f.path)
            );
            match t.status {
                Status::Pass => out.push_str("/>\n"),
                Status::Fail => {
                    let code = t.code.map_or("", |c| c.name());
                    let _ = writeln!(
                        out,
                        ">\n      <failure type=\"{code}\">{}</failure>\n    </testcase>",
                        xml(&t.block)
                    );
                }
                _ => out.push_str(">\n      <skipped/>\n    </testcase>\n"),
            }
        }
        out.push_str("  </testsuite>\n");
    }
    out.push_str("</testsuites>\n");
    out
}

/// `text` in XML, which has no way at all to write most control characters, nor the
/// last two of Unicode's first plane.
fn xml(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\u{FFFE}' | '\u{FFFF}' => out.push('\u{FFFD}'),
            c if c.is_control() && c != '\n' && c != '\t' => out.push('\u{FFFD}'),
            c => out.push(c),
        }
    }
    out
}
