//! A module's declarations alone, as its interface file holds them (ARCHITECTURE
//! 6.8): every import and item in the canonical style, with an empty body where a
//! body was and `_` where a parameter's default was, which its function evaluates.
//!
//! The text depends on the declarations and nothing else: imports are sorted by
//! their path, the names inside one and items by their text, comments and blank
//! lines are gone, and a top-level `assert`, which its own module's compile answered,
//! is left out. A class's members keep their order, which is its layout.

use std::sync::Arc;

use enrang_base::{BytePos, FileId, FileOrigin, SourceFile, Span, intern};

use crate::ast::{
    Block, ClassMemberKind, CtorParam, Expr, ExprKind, File, Import, ImportKind, Item, ItemKind,
    MethodDecl, Param,
};

/// What a printed declaration says of a field's default.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FieldDefaults {
    /// Its value, which the class's own module needs: the stored text.
    Written,
    /// Only that there is one, `_`, which is all an importer depends on: the text an
    /// importer's file has a hash of.
    LeftOut,
}

/// The declarations of `file` as text.
pub fn print_declarations(file: &File, defaults: FieldDefaults) -> String {
    let mut imports: Vec<(&str, String)> = file
        .imports
        .iter()
        .map(|i| {
            (
                i.path.value.as_str(),
                print(vec![sorted(i.clone())], Vec::new()),
            )
        })
        .collect();
    let mut items: Vec<String> = file
        .items
        .iter()
        .filter(|i| !matches!(i.kind, ItemKind::StaticAssert { .. }))
        .map(|i| print(Vec::new(), vec![without_bodies(i.clone(), defaults)]))
        .collect();
    imports.sort();
    items.sort();
    let mut out: String = imports.into_iter().map(|(_, text)| text).collect();
    for item in items {
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(&item);
    }
    out
}

/// One declaration in the canonical style, with no source behind it.
fn print(imports: Vec<Import>, items: Vec<Item>) -> String {
    let file = File {
        imports,
        stmts: Vec::new(),
        items,
        span: Span::DUMMY,
    };
    let none = SourceFile {
        id: FileId(0),
        path: Default::default(),
        text: Arc::from(""),
        start: BytePos(0),
        line_starts: vec![0],
        origin: FileOrigin::User,
    };
    crate::print_file(&none, &file)
}

fn sorted(mut import: Import) -> Import {
    if let ImportKind::Named(names) = &mut import.kind {
        names.sort_by_key(|n| (n.name.name.as_str(), n.alias.map(|a| a.name.as_str())));
    }
    import
}

fn empty(block: &mut Block) {
    block.stmts.clear();
    block.span = Span::DUMMY;
}

fn left_out(default: &mut Option<Expr>) {
    if let Some(e) = default {
        e.kind = ExprKind::Ident(intern("_"));
    }
}

fn params(params: &mut [Param]) {
    for p in params {
        left_out(&mut p.default);
    }
}

fn method(m: &mut MethodDecl) {
    params(&mut m.params);
    if let Some(body) = &mut m.body {
        empty(body);
    }
}

fn without_bodies(mut item: Item, defaults: FieldDefaults) -> Item {
    match &mut item.kind {
        ItemKind::Function(f) => {
            params(&mut f.params);
            empty(&mut f.body);
        }
        ItemKind::DeclareFn(f) => params(&mut f.params),
        ItemKind::Class(c) => {
            for member in &mut c.members {
                match &mut member.kind {
                    ClassMemberKind::Field(f) => match defaults {
                        FieldDefaults::Written => {}
                        FieldDefaults::LeftOut => left_out(&mut f.default),
                    },
                    ClassMemberKind::Constructor(c) => {
                        for CtorParam { default, .. } in &mut c.params {
                            left_out(default);
                        }
                        empty(&mut c.body);
                    }
                    ClassMemberKind::Destructor(d) => empty(&mut d.body),
                    ClassMemberKind::Method(m) => method(m),
                }
            }
        }
        ItemKind::Enum(e) => e.methods.iter_mut().for_each(method),
        ItemKind::Extend(e) => e.members.iter_mut().for_each(|m| method(&mut m.method)),
        _ => {}
    }
    item
}
