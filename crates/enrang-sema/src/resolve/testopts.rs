//! The options of a test, `{ fuel: 1000, memory: "64MB", allow: ["read:data/"] }`,
//! and of a compile test, `{ snapshot: true, fixes: true }` (SPEC 12.1, 12.3): each
//! value is a literal, and nothing else is an option (EN0434, EN0401).

use enrang_diag::{Code, Diagnostic, Help, did_you_mean};
use enrang_hir::{AllowedPath, TestOptions};
use enrang_syntax::ast;

use crate::cx::Sema;

const TEST: &[&str] = &["fuel", "memory", "allow"];
const COMPILE: &[&str] = &["snapshot", "fixes"];

pub(super) fn of_test(sema: &mut Sema, literal: Option<&ast::Expr>) -> TestOptions {
    let mut out = TestOptions::default();
    for (field, value) in fields(literal) {
        let wanted = match (field.name.name.as_str(), &value.kind) {
            ("fuel", kind) => {
                out.fuel = match kind {
                    ast::ExprKind::Int { value, .. } => u64::try_from(*value).ok(),
                    _ => None,
                };
                (out.fuel.is_none()).then_some("a number, as in `fuel: 1000000`")
            }
            ("memory", kind) => {
                out.memory = match kind {
                    ast::ExprKind::Str(s) => bytes(s.as_str()),
                    _ => None,
                };
                (out.memory.is_none()).then_some("a size, as in `memory: \"64MB\"`")
            }
            ("allow", kind) => {
                let paths = allowed(kind);
                let wrong = paths.is_none();
                out.allow = paths.unwrap_or_default();
                wrong.then_some("a list of paths, as in `allow: [\"read:data/\"]`")
            }
            _ => {
                unknown(sema, field, "a test", TEST);
                None
            }
        };
        if let Some(wanted) = wanted {
            mistyped(sema, field, value, wanted);
        }
    }
    out
}

/// `snapshot` and `fixes`.
pub(super) fn of_compile_test(sema: &mut Sema, literal: Option<&ast::Expr>) -> (bool, bool) {
    let mut out = (false, false);
    for (field, value) in fields(literal) {
        let to = match field.name.name.as_str() {
            "snapshot" => &mut out.0,
            "fixes" => &mut out.1,
            _ => {
                unknown(sema, field, "a compile test", COMPILE);
                continue;
            }
        };
        match value.kind {
            ast::ExprKind::Bool(b) => *to = b,
            _ => mistyped(sema, field, value, "`true` or `false`"),
        }
    }
    out
}

/// The fields that give a value; the parser reports any other.
fn fields(literal: Option<&ast::Expr>) -> impl Iterator<Item = (&ast::FieldInit, &ast::Expr)> {
    let fields = match literal.map(|e| &e.kind) {
        Some(ast::ExprKind::ObjectLit(fields)) => fields.as_slice(),
        _ => &[],
    };
    fields.iter().filter_map(|f| Some((f, f.value.as_ref()?)))
}

fn unknown(sema: &mut Sema, field: &ast::FieldInit, of: &str, known: &[&str]) {
    let name = field.name.name.as_str();
    let text = format!("`{name}` is not an option of {of}");
    let mut d = Diagnostic::new(Code::EN0434, text, field.name.span, "not an option");
    let (last, first) = known.split_last().expect("options exist");
    d = d.note(format!(
        "the options are `{}` and `{last}`",
        first.join("`, `")
    ));
    if let Some(close) = did_you_mean(name, known) {
        d = d.with_help(Help::text(format!("did you mean `{close}`?")));
    }
    sema.emit(d);
}

fn mistyped(sema: &mut Sema, field: &ast::FieldInit, value: &ast::Expr, wanted: &str) {
    let text = format!("the option `{}` takes {wanted}", field.name.name);
    let label = "not that, written as a literal";
    sema.emit(Diagnostic::new(Code::EN0401, text, value.span, label));
}

/// `["read:data/", "write:out/"]`.
fn allowed(list: &ast::ExprKind) -> Option<Vec<AllowedPath>> {
    let ast::ExprKind::Array(items) = list else {
        return None;
    };
    let path = |item: &ast::ArrayElem| match item {
        ast::ArrayElem::Item(e) => match &e.kind {
            ast::ExprKind::Str(s) => {
                let (kind, path) = s.as_str().split_once(':')?;
                let write = match kind {
                    "read" => false,
                    "write" => true,
                    _ => return None,
                };
                Some(AllowedPath {
                    write,
                    path: path.to_owned(),
                    span: e.span,
                })
            }
            _ => None,
        },
        _ => None,
    };
    items.iter().map(path).collect()
}

/// `"64MB"`: a whole number of bytes, or of `KB`, `MB` or `GB` of 1024.
fn bytes(text: &str) -> Option<u64> {
    let digits = text.trim_end_matches(|c: char| c.is_ascii_uppercase());
    let unit = match &text[digits.len()..] {
        "" => 1,
        "KB" => 1 << 10,
        "MB" => 1 << 20,
        "GB" => 1 << 30,
        _ => return None,
    };
    digits.parse::<u64>().ok()?.checked_mul(unit)
}
