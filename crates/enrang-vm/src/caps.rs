//! What a run may reach outside itself (M4 plan c.8; D:157-191): nothing but its
//! standard streams, unless it is granted. A denial wins over any grant.

use std::path::{Path, PathBuf};

/// Which paths or names a flag covers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Scope {
    #[default]
    None,
    All,
    Only(Vec<String>),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Grant {
    pub allow: Scope,
    pub deny: Scope,
}

/// What a grant says of one path or name.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Allowed,
    NotAllowed,
    /// By a `--deny-` flag, whatever is allowed.
    Denied,
}

impl Grant {
    fn covers(&self, in_scope: impl Fn(&Scope) -> bool) -> Answer {
        match (in_scope(&self.deny), in_scope(&self.allow)) {
            (true, _) => Answer::Denied,
            (false, true) => Answer::Allowed,
            (false, false) => Answer::NotAllowed,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Capabilities {
    pub read: Grant,
    pub write: Grant,
    pub env: Grant,
    /// The real clock; else a virtual one that fuel and `sleep` move (D:172).
    pub clock: bool,
}

impl Capabilities {
    pub fn may_read_env(&self, name: &str) -> Answer {
        self.env.covers(|s| match s {
            Scope::None => false,
            Scope::All => true,
            Scope::Only(names) => names.iter().any(|n| n == name),
        })
    }
}

/// Whether `grant`, whose paths are relative to `dir`, covers `path`, which is
/// canonical.
pub fn may_open(grant: &Grant, dir: &Path, path: &Path) -> Answer {
    grant.covers(|s| match s {
        Scope::None => false,
        Scope::All => true,
        Scope::Only(roots) => roots.iter().any(|root| {
            let root = dir.join(root);
            let root = canonical(&root).unwrap_or(root);
            under(&root, path)
        }),
    })
}

/// The canonical `path` as a flag may name it: relative to `dir` when it is inside.
pub fn shown(dir: &Path, path: &Path) -> String {
    let root = canonical(dir);
    let inside = root.and_then(|root| Some(path.strip_prefix(root).ok()?.to_owned()));
    let inside = inside.filter(|p| !p.as_os_str().is_empty());
    inside
        .as_deref()
        .unwrap_or(path)
        .to_string_lossy()
        .into_owned()
}

/// A path under `/mnt/<drive>` is a Windows one under WSL, whose names have no case.
fn on_windows_drive(path: &Path) -> bool {
    path.starts_with("/mnt")
}

/// How many links to nothing a path may go through, as Linux allows.
const LINKS: u32 = 40;

fn followed(path: &Path, links: u32) -> Option<PathBuf> {
    if let Ok(found) = path.canonicalize() {
        return Some(found);
    }
    let parent = match path.parent()? {
        p if p.as_os_str().is_empty() => Path::new("."),
        p => p,
    };
    // A link to a file that does not exist: writing to it makes the file there.
    if let Ok(to) = path.read_link() {
        return followed(&parent.join(to), links.checked_sub(1)?);
    }
    Some(followed(parent, links)?.join(path.file_name()?))
}

/// Whether `path` is `root` or inside it, component by component.
fn under(root: &Path, path: &Path) -> bool {
    let folded = |p: &Path| PathBuf::from(p.to_string_lossy().to_lowercase());
    match on_windows_drive(root) && on_windows_drive(path) {
        true => folded(path).starts_with(folded(root)),
        false => path.starts_with(root),
    }
}

/// `path` with no link and no `..`, its last parts allowed not to exist yet. A path
/// on a Windows drive with a `:` names an alternate stream, and is refused.
pub fn canonical(given: &Path) -> Option<PathBuf> {
    let found = followed(given, LINKS)?;
    let stream = on_windows_drive(&found) && found.to_string_lossy().contains(':');
    (!stream).then_some(found)
}
