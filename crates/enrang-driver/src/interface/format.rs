//! The text of an interface file (ARCHITECTURE 6.8): a header, one line per fact the
//! file depends on, then four sections, each headed by its name and its number of
//! lines, `[bodies 40]`, so a reader takes a section whole and none can hold another.
//!
//! ```text
//! enrang-interface 2
//! compiler enrang 0.1.0 5f0c...
//! target x86_64-linux
//! import "./lib" 91ab... 07d2...
//! name "./lib"::grow "./list"::grow
//! uses "./list"::grow 33e1...
//! content c4d9...
//!
//! [declarations 4]
//! ...
//! ```
//!
//! `content` is a hash of every other line, so a file cut short or edited by hand is
//! known for what it is. Every hash is the compiler's own (ARCHITECTURE 1).

use std::fmt::Write as _;

use super::stable_hash;

/// The first line of every interface file: the format and its version.
pub const FORMAT: &str = "enrang-interface 2";

/// A direct import of the module, by the name the module has for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// The name as the file writes it, in quotes.
    pub name: String,
    /// A hash of what the import declares, with what its own imports declare.
    pub declarations: u64,
    /// The same of its contracts too.
    pub api: u64,
}

/// A name of a module that stood for something of another, which the code uses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Name {
    /// The name as the file writes it: `"./lib"::grow`.
    pub name: String,
    /// The item, `"./list"::grow`, or the module, `"./list"`.
    pub to: String,
}

impl Name {
    /// The user module the name stood for, if it was one.
    pub fn module(&self) -> Option<&str> {
        let module = !self.to.contains("\"::") && self.to.starts_with("\".");
        module.then_some(&self.to)
    }
}

/// A name of another module that the stored code was compiled against.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    /// The name as the file writes it: `"./lib"::grow`.
    pub item: String,
    /// A hash of everything about what has it but its contracts
    /// (`enrang_mir::print_used`).
    pub hash: u64,
}

/// An interface file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FileText {
    pub compiler: String,
    pub target: String,
    pub imports: Vec<Import>,
    pub names: Vec<Name>,
    pub uses: Vec<Use>,
    /// The module's declarations as Enrang source, with no body
    /// (`enrang_syntax::print_declarations`).
    pub declarations: String,
    /// The contract of each function and the flag of each class with references.
    pub contracts: String,
    /// The compiled code (`enrang_mir::print_stored_body`).
    pub bodies: String,
    /// Where each part of the code was in the source (`places.rs`).
    pub places: String,
}

const SECTIONS: [&str; 4] = ["declarations", "contracts", "bodies", "places"];

pub(super) fn hex(h: u64) -> String {
    format!("{h:016x}")
}

impl FileText {
    fn sections(&self) -> [&str; 4] {
        [
            &self.declarations,
            &self.contracts,
            &self.bodies,
            &self.places,
        ]
    }

    /// The file's text.
    pub fn render(&self) -> String {
        let mut head = format!(
            "{FORMAT}\ncompiler {}\ntarget {}\n",
            self.compiler, self.target
        );
        for i in &self.imports {
            let (d, a) = (hex(i.declarations), hex(i.api));
            let _ = writeln!(head, "import {} {d} {a}", i.name);
        }
        for n in &self.names {
            let _ = writeln!(head, "name {} {}", n.name, n.to);
        }
        for u in &self.uses {
            let _ = writeln!(head, "uses {} {}", u.item, hex(u.hash));
        }
        let mut rest = String::new();
        for (name, text) in SECTIONS.iter().zip(self.sections()) {
            debug_assert!(text.is_empty() || text.ends_with('\n'), "[{name}]");
            let _ = write!(rest, "\n[{name} {}]\n{text}", text.lines().count());
        }
        let content = hex(stable_hash(&format!("{head}{rest}")));
        format!("{head}content {content}\n{rest}")
    }

    /// Reads a file of this format, with the line its declarations start at, counted
    /// from 0; or says why it is none.
    pub fn parse(text: &str) -> Result<(FileText, usize), String> {
        let mut lines = Lines { rest: text, at: 0 };
        let first = lines.next().unwrap_or_default();
        if first != FORMAT {
            return Err(match first.starts_with("enrang-interface ") {
                true => {
                    let first: String = first.chars().take(40).collect();
                    format!("it is in the format `{first}`, and this compiler reads `{FORMAT}`")
                }
                false => "it is no interface file".to_owned(),
            });
        }
        let damaged = || "it is damaged: its contents don't match its `content` line".to_owned();
        let mut out = FileText {
            compiler: lines.field("compiler").ok_or_else(damaged)?.to_owned(),
            target: lines.field("target").ok_or_else(damaged)?.to_owned(),
            ..FileText::default()
        };
        let hash = |s: &str| u64::from_str_radix(s, 16).ok().filter(|&h| hex(h) == s);
        while let Some(import) = lines.field("import") {
            let mut parts = import.rsplitn(3, ' ');
            let (api, declarations) = (parts.next(), parts.next());
            let (Some(api), Some(declarations), Some(name)) = (
                api.and_then(hash),
                declarations.and_then(hash),
                parts.next(),
            ) else {
                return Err(damaged());
            };
            out.imports.push(Import {
                name: name.to_owned(),
                declarations,
                api,
            });
        }
        while let Some(name) = lines.field("name") {
            // A module's path may hold spaces, and a name may not.
            let end = name
                .find("\"::")
                .and_then(|q| Some(q + name[q..].find(' ')?));
            let (name, to) = name.split_at(end.ok_or_else(damaged)?);
            out.names.push(Name {
                name: name.to_owned(),
                to: to[1..].to_owned(),
            });
        }
        while let Some(used) = lines.field("uses") {
            let Some((item, h)) = used.rsplit_once(' ') else {
                return Err(damaged());
            };
            out.uses.push(Use {
                item: item.to_owned(),
                hash: hash(h).ok_or_else(damaged)?,
            });
        }
        let before = text.len() - lines.rest.len();
        let content = lines.field("content").and_then(hash).ok_or_else(damaged)?;
        if stable_hash(&format!("{}{}", &text[..before], lines.rest)) != content {
            return Err(damaged());
        }
        let mut sections = Vec::new();
        let mut declarations_at = 0;
        for name in SECTIONS {
            let head = (lines.next() == Some("")).then(|| lines.next()).flatten();
            let count = head
                .and_then(|h| h.strip_prefix(&format!("[{name} ")))
                .and_then(|h| h.strip_suffix(']')?.parse::<usize>().ok())
                .ok_or_else(damaged)?;
            if name == SECTIONS[0] {
                declarations_at = lines.at;
            }
            sections.push(lines.take(count).ok_or_else(damaged)?.to_owned());
        }
        if !lines.rest.is_empty() {
            return Err(damaged());
        }
        [out.declarations, out.contracts, out.bodies, out.places] =
            sections.try_into().expect("four sections");
        Ok((out, declarations_at))
    }
}

/// The lines of a text not read yet.
struct Lines<'t> {
    rest: &'t str,
    /// How many were read.
    at: usize,
}

impl<'t> Lines<'t> {
    fn next(&mut self) -> Option<&'t str> {
        let (line, rest) = self.rest.split_once('\n')?;
        self.rest = rest;
        self.at += 1;
        Some(line)
    }

    /// What follows `name` on the next line, when that line starts with it.
    fn field(&mut self, name: &str) -> Option<&'t str> {
        let line = self.rest.split_once('\n')?.0;
        let value = line.strip_prefix(name)?.strip_prefix(' ')?;
        self.next();
        Some(value)
    }

    /// The next `count` lines, each with its end.
    fn take(&mut self, count: usize) -> Option<&'t str> {
        let whole = self.rest;
        for _ in 0..count {
            self.next()?;
        }
        Some(&whole[..whole.len() - self.rest.len()])
    }
}
