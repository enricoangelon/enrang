//! `compileFails`, `compileOk` and `x.fail.en` files (SPEC 12.3; TESTING 7): a
//! snippet goes through the compiler, and must report what its anchors say, on their
//! lines, and nothing else.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;

use enrang_base::{BytePos, FileId, Span};
use enrang_diag::{
    Applicability, Code, Diagnostic, Edit, RenderOpts, Severity, apply_fixes, render_text,
};
use enrang_driver::{CheckError, CheckOptions, CompileKind, Internal, ParseMode, Session};
use enrang_target::{TargetOpts, TargetSpec, resolve};

use crate::file::{Test, TestFile};
use crate::snapshots::Taken;
use crate::{Outcome, Problem, Status, TestConfig, verdict};

pub struct Snippet {
    pub kind: CompileKind,
    pub text: Arc<str>,
    /// What a report of the whole snippet points at.
    pub literal: Span,
    /// Where `text` starts in the test file: with `literal`, for a whole `.fail.en`.
    pub start: BytePos,
    pub snapshot: bool,
    pub fixes: bool,
}

/// `//~ EN0601 "a piece of the message"`.
struct Anchor<'a> {
    line: usize,
    code: Code,
    piece: Option<&'a str>,
    span: Span,
}

/// A place in the test file, and what is wrong with it.
type Wrong = (Span, String);

pub fn run(
    cfg: &TestConfig,
    file: &TestFile,
    test: &Test,
    s: &Snippet,
) -> Result<Outcome, Problem> {
    let mut out = Outcome::new(test.id.clone(), Status::Pass);
    match s.check(cfg, file)? {
        Err(d) => verdict::fail(cfg, file, &mut out, d),
        Ok(rendered) if s.snapshot => {
            let taken = Taken::entry(&test.id, 1, rendered.trim_end());
            match file.store.known(&taken, None) {
                Some(known) if known != taken.text && !cfg.update => {
                    let text = "the snippet's diagnostics are not the same as their snapshot";
                    let d = Diagnostic::new(Code::T0006, text, test.name, "");
                    let d = d.note(verdict::text_difference(&known, &taken.text));
                    verdict::fail(cfg, file, &mut out, d);
                }
                None if cfg.ci => {
                    let text = "there is no snapshot of these diagnostics, and `--ci` writes none";
                    let d = Diagnostic::new(Code::T0006, text, test.name, "");
                    verdict::fail(cfg, file, &mut out, d);
                }
                _ => out.snapshots.push(taken),
            }
        }
        Ok(_) => {}
    }
    Ok(out)
}

/// What compiling a snippet reported.
struct Reported {
    session: Session,
    diags: Vec<Diagnostic>,
    /// Where the snippet starts in the session's own map, and its end.
    own: Span,
}

impl Snippet {
    fn name(&self) -> &'static str {
        match self.kind {
            _ if self.start == self.literal.lo => "file",
            CompileKind::Fails => "`compileFails`",
            CompileKind::Ok => "`compileOk`",
        }
    }

    /// The rendered diagnostics when they are what the anchors say, else EN1107.
    fn check(
        &self,
        cfg: &TestConfig,
        file: &TestFile,
    ) -> Result<Result<String, Diagnostic>, Problem> {
        let mut wrong = Vec::new();
        let anchors = self.anchors(&mut wrong);
        let target = self.target(cfg, &mut wrong);
        self.right_kind(&anchors, &mut wrong);
        let Some(target) = target.filter(|_| wrong.is_empty()) else {
            return Ok(Err(self.mismatch(wrong)));
        };
        let got = match self.compile(cfg, file, &self.text, &target)? {
            Ok(got) => got,
            Err(later) => return Ok(Err(self.whole(later))),
        };
        self.compare(&anchors, &got, &mut wrong);
        if !wrong.is_empty() {
            return Ok(Err(self.mismatch(wrong)));
        }
        if self.fixes
            && let Err(d) = self.fix(cfg, file, &got, &target)?
        {
            return Ok(Err(d));
        }
        let opts = RenderOpts { color: false };
        Ok(Ok(render_text(&got.diags, &got.session.map, &opts)))
    }

    fn whole(&self, label: String) -> Diagnostic {
        let text = format!("this {} can't be checked", self.name());
        Diagnostic::new(Code::EN1107, text, self.literal, label)
    }

    fn mismatch(&self, mut wrong: Vec<Wrong>) -> Diagnostic {
        wrong.sort();
        let text = format!("this {} and its anchors do not agree", self.name());
        let mut wrong = wrong.into_iter();
        let (span, label) = wrong.next().expect("something wrong");
        let first = Diagnostic::new(Code::EN1107, text, span, label);
        wrong.fold(first, |d, (span, label)| d.with_secondary(span, label))
    }

    /// `n` bytes at offset `at` of the snippet, in the test file.
    fn span(&self, at: usize, n: usize) -> Span {
        let lo = self.start + at as u32;
        Span {
            lo,
            hi: lo + n as u32,
        }
    }

    /// Each line's number, from 1, its offset, and its text.
    fn lines(&self) -> impl Iterator<Item = (usize, usize, &str)> {
        let mut at = 0;
        self.text.split('\n').enumerate().map(move |(i, line)| {
            let here = at;
            at += line.len() + 1;
            (i + 1, here, line.trim_end())
        })
    }

    fn anchors(&self, wrong: &mut Vec<Wrong>) -> Vec<Anchor<'_>> {
        let mut out = Vec::new();
        for (line, at, text) in self.lines() {
            let mut from = 0;
            while let Some(found) = text[from..].find("//~") {
                let begin = from + found;
                let end = text[begin + 3..]
                    .find("//~")
                    .map_or(text.len(), |n| begin + 3 + n);
                let whole = text[begin..end].trim_end();
                let span = self.span(at + begin, whole.len());
                match parse_anchor(&whole[3..]) {
                    Some((code, piece)) => out.push(Anchor {
                        line,
                        code,
                        piece,
                        span,
                    }),
                    None => {
                        let text =
                            "an anchor is a code and maybe a piece of its message in double quotes";
                        wrong.push((span, text.to_owned()));
                    }
                }
                from = end;
            }
        }
        out
    }

    /// `compileFails` anchors an error; `compileOk` only warnings.
    fn right_kind(&self, anchors: &[Anchor<'_>], wrong: &mut Vec<Wrong>) {
        let is_error = |a: &&Anchor<'_>| a.code.severity() == Severity::Error;
        let errors = anchors.iter().filter(is_error);
        match self.kind {
            CompileKind::Ok => wrong.extend(errors.map(|a| {
                let text = "`compileOk` holds no error: this takes `compileFails`";
                (a.span, text.to_owned())
            })),
            CompileKind::Fails if errors.count() == 0 && wrong.is_empty() => {
                let text = "nothing here says which error to expect: `//~` and a code, on its line";
                wrong.push((self.literal, text.to_owned()));
            }
            CompileKind::Fails => {}
        }
    }

    /// The target its `//!` lines ask for.
    fn target(&self, cfg: &TestConfig, wrong: &mut Vec<Wrong>) -> Option<Arc<TargetSpec>> {
        let mut name = None;
        let mut opts = TargetOpts::default();
        let mut given = None;
        for (_, at, text) in self.lines() {
            let start = text.len() - text.trim_start().len();
            let Some(header) = text[start..].strip_prefix("//!") else {
                continue;
            };
            let span = self.span(at + start, text.len() - start);
            for part in header.split(',') {
                let (key, value) = part.split_once(':').unwrap_or((part, ""));
                let value = Some(value.trim().to_owned()).filter(|v| !v.is_empty());
                match (key.trim(), value) {
                    ("target", Some(v)) => name = Some(v),
                    ("cpu", Some(v)) => opts.cpu = Some(v),
                    ("float", Some(v)) => opts.float = Some(v),
                    _ => {
                        let text = "a `//!` line sets `target: …`, `cpu: …` or `float: …`";
                        wrong.push((span, text.to_owned()));
                        return None;
                    }
                }
            }
            given = Some(span);
        }
        let Some(span) = given else {
            return Some(Arc::clone(&cfg.snippets));
        };
        match resolve(name.as_deref().unwrap_or(cfg.snippets.name), &opts) {
            Ok((spec, _)) => Some(Arc::new(spec)),
            Err(d) => {
                wrong.push((span, d.message));
                None
            }
        }
    }

    /// Compiles `text` as a module beside the test file; the inner error is what this
    /// compiler can't build yet.
    fn compile(
        &self,
        cfg: &TestConfig,
        file: &TestFile,
        text: &Arc<str>,
        target: &Arc<TargetSpec>,
    ) -> Result<Result<Reported, String>, Problem> {
        // A name no module beside the test has: the snippet may import any of them.
        let beside = Path::new(&file.path);
        let entry = (1..)
            .map(|n| match n {
                1 => beside.with_file_name("snippet.en"),
                _ => beside.with_file_name(format!("snippet{n}.en")),
            })
            .find(|entry| !cfg.dir.join(entry).exists())
            .expect("a directory's files are finite");
        let options = CheckOptions {
            mode: ParseMode::Build,
            text: Some(Arc::clone(text)),
            ..CheckOptions::default()
        };
        let mut session = Session::new();
        let target = Arc::clone(target);
        let made = enrang_driver::check_with(&mut session, &cfg.dir, &entry, target, &options)
            .and_then(|checked| enrang_driver::check_root(&mut session, &checked));
        match made {
            Ok(_) | Err(CheckError::Aborted(_)) => {}
            Err(CheckError::Later(_, text)) => {
                return Ok(Err(format!("not supported yet: {text}")));
            }
            Err(CheckError::Internal(Internal(text))) => return Err(Problem::Internal(text)),
            Err(CheckError::Unreadable { path, error }) => {
                return Ok(Err(format!("cannot read `{}`: {error}", path.display())));
            }
        }
        let mut diags = session.dcx.take();
        diags.retain(|d| matches!(d.severity, Severity::Error | Severity::Warning));
        // The entry is the first file loaded.
        let own = session.map.file(FileId(0));
        let own = Span {
            lo: own.start,
            hi: own.end(),
        };
        Ok(Ok(Reported {
            session,
            diags,
            own,
        }))
    }

    fn compare(&self, anchors: &[Anchor<'_>], got: &Reported, wrong: &mut Vec<Wrong>) {
        let mut reported = BTreeSet::new();
        for d in &got.diags {
            let at = d.primary.span;
            if at.is_dummy() || at.lo < got.own.lo || at.hi > got.own.hi {
                wrong.push((
                    self.literal,
                    format!("{}, elsewhere: {}", d.code, d.message),
                ));
                continue;
            }
            let line = got.session.map.loc(at.lo).line as usize;
            reported.insert((line, d.code));
            let mut same = anchors
                .iter()
                .filter(|a| (a.line, a.code) == (line, d.code));
            if same.clone().next().is_none() {
                let offset = (at.lo.0 - got.own.lo.0) as usize;
                let place = self.span(offset, (at.hi.0 - at.lo.0) as usize);
                wrong.push((place, format!("no anchor for {}: {}", d.code, d.message)));
            }
            if let Some(a) = same.find(|a| a.piece.is_some_and(|p| !d.message.contains(p))) {
                let other = got.diags.iter().any(|o| {
                    let l = got.session.map.loc(o.primary.span.lo).line as usize;
                    let piece = a.piece.unwrap_or("");
                    (l, o.code) == (line, a.code) && o.message.contains(piece)
                });
                if !other {
                    wrong.push((a.span, format!("the message is: {}", d.message)));
                }
            }
        }
        for a in anchors
            .iter()
            .filter(|a| !reported.contains(&(a.line, a.code)))
        {
            wrong.push((a.span, format!("{} is not reported here", a.code)));
        }
    }

    /// The snippet with its fixes applied must compile (SPEC 12.3).
    fn fix(
        &self,
        cfg: &TestConfig,
        file: &TestFile,
        got: &Reported,
        target: &Arc<TargetSpec>,
    ) -> Result<Result<(), Diagnostic>, Problem> {
        let sure = |d: &Diagnostic| {
            let mut helps = d.helps.iter();
            helps
                .find(|h| h.applicability == Applicability::MachineApplicable)
                .cloned()
        };
        let edits: Vec<Edit> = (got.diags.iter().filter_map(sure))
            .flat_map(|h| h.edits)
            .filter(|e| got.own.lo <= e.span.lo && e.span.hi <= got.own.hi)
            .collect();
        if edits.is_empty() {
            return Ok(Err(
                self.whole("no diagnostic has a fix to apply".to_owned())
            ));
        }
        let fixed: Arc<str> = match apply_fixes(&self.text, got.own.lo, &edits) {
            Ok(text) => Arc::from(text),
            Err(e) => {
                return Ok(Err(
                    self.whole(format!("its fixes can't all be applied: {e}"))
                ));
            }
        };
        let again = match self.compile(cfg, file, &fixed, target)? {
            Ok(again) => again,
            Err(later) => return Ok(Err(self.whole(later))),
        };
        if again.diags.iter().all(|d| d.severity != Severity::Error) {
            return Ok(Ok(()));
        }
        let opts = RenderOpts { color: false };
        let text = render_text(&again.diags, &again.session.map, &opts);
        let d = self.whole("with its fixes applied, it still does not compile".to_owned());
        Ok(Err(d.note(format!(
            "the fixed snippet reports:\n{}",
            text.trim_end()
        ))))
    }
}

fn parse_anchor(text: &str) -> Option<(Code, Option<&str>)> {
    let text = text.trim();
    let (code, rest) = text.split_once(char::is_whitespace).unwrap_or((text, ""));
    let code = Code::from_name(code)?;
    match rest.trim() {
        "" => Some((code, None)),
        rest => {
            let piece = rest.strip_prefix('"')?.strip_suffix('"')?;
            (!piece.is_empty()).then_some((code, Some(piece)))
        }
    }
}
