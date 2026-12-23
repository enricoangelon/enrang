//! The host calls of `os/vm` (M4 plan c.8; D:152-202). Every guest pointer is
//! checked as a guest access before the host reads or writes through it, and no
//! host address enters guest memory.

use std::fs::File;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::arith;
use crate::caps::{self, Answer, Grant};
use crate::code::Num;
use crate::faults::{Fault, FaultKind};
use crate::interp::{Machine, Stop};
use crate::memory::{Access, Kind, Ptr, Val};
use crate::{Io, VmAllocator, VmConfig};

type Run<T> = Result<T, Stop>;

macro_rules! host_calls {
    ($($name:literal $variant:ident $args:literal,)*) => {
        #[derive(Copy, Clone, Debug, PartialEq, Eq)]
        pub enum HostFn {
            $($variant,)*
        }

        impl HostFn {
            /// Every host call's name and number of arguments.
            pub const ALL: &'static [(&'static str, HostFn, usize)] =
                &[$(($name, HostFn::$variant, $args),)*];
        }
    };
}

host_calls! {
    "write" Write 3,
    "read" Read 3,
    "fs.open" Open 3,
    "fs.close" Close 1,
    "fs.delete" Delete 2,
    "env.len" EnvLen 2,
    "env.copy" EnvCopy 4,
    "args.count" ArgsCount 0,
    "args.len" ArgsLen 1,
    "args.copy" ArgsCopy 3,
    "clock.now" Now 0,
    "sleep" Sleep 1,
    "exit" Exit 1,
    "vm.alloc" Alloc 3,
    "vm.dealloc" Dealloc 3,
    "vm.config" Config 1,
    "panic" Panic 2,
    "test.frame" TestFrame 2,
}

impl HostFn {
    pub fn named(name: &str) -> Option<HostFn> {
        HostFn::ALL.iter().find(|h| h.0 == name).map(|h| h.1)
    }
}

/// What a run wrote.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Output {
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    /// The frames a test sent its runner (T:111).
    pub frames: Vec<Vec<u8>>,
    /// With [`Io::Real`], why some of the output is lost.
    pub lost: Option<String>,
}

pub struct Host {
    pub output: Output,
    stdin: Option<std::io::Cursor<Vec<u8>>>,
    files: Vec<Option<File>>,
    /// The virtual clock's milliseconds that `sleep` added.
    slept: u64,
}

/// The first handle a file gets, after the standard streams.
const FIRST_FILE: i128 = 3;
/// `fs.open`'s results that are no handle; an `errno` is `OTHER - errno`.
const NOT_FOUND: i128 = -1;
const EINVAL: i128 = 22;
const DENIED: i128 = -2;
const OTHER: i128 = -3;
/// Units of fuel to a millisecond of the virtual clock.
const FUEL_PER_MS: u64 = 1_000_000;

impl Host {
    pub fn new(cfg: &VmConfig) -> Host {
        Host {
            output: Output::default(),
            stdin: match &cfg.io {
                Io::Real => None,
                Io::Captured { stdin } => Some(std::io::Cursor::new(stdin.clone())),
            },
            files: Vec::new(),
            slept: 0,
        }
    }

    fn file(&mut self, fd: i128) -> Option<&mut File> {
        let index = usize::try_from(fd - FIRST_FILE).ok()?;
        self.files.get_mut(index)?.as_mut()
    }
}

fn number(v: i128) -> Val {
    Val::int(v as u64)
}

fn failure(e: &std::io::Error) -> i128 {
    match e.kind() {
        std::io::ErrorKind::NotFound => NOT_FOUND,
        std::io::ErrorKind::PermissionDenied => DENIED,
        // What the host's library refuses before it asks the system: a path with a
        // zero byte.
        std::io::ErrorKind::InvalidInput => OTHER - EINVAL,
        _ => OTHER - i128::from(e.raw_os_error().unwrap_or(0)),
    }
}

/// The place `path` names, seen from `dir`. The empty path names none, and a `/` at
/// the end stays: only a folder has one.
fn found(dir: &Path, path: &str) -> Option<PathBuf> {
    let found = (!path.is_empty()).then(|| caps::canonical(&dir.join(path)))??;
    Some(match path.ends_with('/') {
        true => found.join(""),
        false => found,
    })
}

/// Why `path` names no place: as the system says, for links that lead to themselves.
fn nowhere(dir: &Path, path: &str) -> i128 {
    let asked = dir.join(path).canonicalize();
    asked.map_or_else(|e| failure(&e), |_| NOT_FOUND)
}

impl Machine {
    /// Bytes the guest gives the host.
    fn given(&mut self, p: Val, n: u64) -> Run<Vec<u8>> {
        self.mem.bytes(p.ptr(), n).map_err(host_pointer)
    }

    fn give(&mut self, p: Ptr, bytes: &[u8]) -> Run<()> {
        self.mem.write_bytes(p, bytes).map_err(host_pointer)
    }

    /// Whether the guest may be given the `n` bytes at `p`, however many come.
    fn room(&mut self, p: Val, n: u64) -> Run<()> {
        if n == 0 {
            return Ok(());
        }
        let room = self.mem.check(p.ptr(), n, 1, Access::Write);
        room.map(|_| ()).map_err(host_pointer)
    }

    fn text(&mut self, p: Val, n: u64) -> Run<String> {
        Ok(String::from_utf8_lossy(&self.given(p, n)?).into_owned())
    }

    /// Milliseconds: the real clock's when granted, else fuel's and `sleep`'s.
    fn now(&self) -> i128 {
        if self.cfg.caps.clock {
            let since = SystemTime::now().duration_since(UNIX_EPOCH);
            return since.map_or(0, |d| d.as_millis() as i128);
        }
        let at = (self.fuel / FUEL_PER_MS).saturating_add(self.host.slept);
        // It stops at the last time an `i64` holds.
        i128::from(at.min(i64::MAX as u64))
    }

    fn print(&mut self, fd: i128, bytes: &[u8]) -> std::io::Result<()> {
        match (&self.cfg.io, fd) {
            (Io::Captured { .. }, 1) => self.host.output.stdout.extend_from_slice(bytes),
            (Io::Captured { .. }, _) => self.host.output.stderr.extend_from_slice(bytes),
            (Io::Real, 1) => {
                let mut out = std::io::stdout().lock();
                out.write_all(bytes)?;
                out.flush()?;
            }
            (Io::Real, _) => std::io::stderr().lock().write_all(bytes)?,
        }
        Ok(())
    }

    /// One line on stderr for what the run may not do (D:171, D:186); `what` ends the
    /// names of its flags.
    fn denied(&mut self, what: &str, name: &str, answer: Answer) {
        let shown: String = name.chars().flat_map(char::escape_debug).collect();
        let at = crate::faults::at(&self.prog.map, self.user_span());
        let why = match answer {
            Answer::Denied => format!("--deny-{what} refuses it"),
            _ => format!("grant it with --allow-{what}"),
        };
        let line = format!("capability denied: {what} \"{shown}\" ({at}); {why}\n");
        // A closed stderr has nobody to tell.
        let _ = self.print(2, line.as_bytes());
    }

    fn open(&mut self, path: &str, mode: u64) -> i128 {
        let writes = mode != 0;
        let (grant, what): (&Grant, _) = match writes {
            true => (&self.cfg.caps.write, "write"),
            false => (&self.cfg.caps.read, "read"),
        };
        let dir = &self.cfg.dir;
        let found = found(dir, path);
        let answer = match &found {
            Some(p) => caps::may_open(grant, dir, p),
            None if grant.allow == caps::Scope::All => Answer::Allowed,
            None => Answer::NotAllowed,
        };
        if answer != Answer::Allowed {
            let shown = found.map_or(path.to_owned(), |p| caps::shown(dir, &p));
            self.denied(what, &shown, answer);
            return DENIED;
        }
        let Some(path) = found else {
            return nowhere(dir, path);
        };
        let file = match writes {
            true => File::create(path),
            false => File::open(path),
        };
        match file {
            Ok(file) => {
                let files = &mut self.host.files;
                let index = files
                    .iter()
                    .position(Option::is_none)
                    .unwrap_or(files.len());
                files.resize_with(files.len().max(index + 1), || None);
                files[index] = Some(file);
                index as i128 + FIRST_FILE
            }
            Err(e) => failure(&e),
        }
    }

    fn delete(&mut self, path: &str) -> i128 {
        let dir = &self.cfg.dir;
        let Some(found) = found(dir, path) else {
            return nowhere(dir, path);
        };
        let answer = caps::may_open(&self.cfg.caps.write, dir, &found);
        if answer != Answer::Allowed {
            let shown = caps::shown(dir, &found);
            self.denied("write", &shown, answer);
            return DENIED;
        }
        std::fs::remove_file(found).map_or_else(|e| failure(&e), |()| 0)
    }

    fn variable(&mut self, name: &str) -> Option<String> {
        let answer = self.cfg.caps.may_read_env(name);
        if answer != Answer::Allowed {
            self.denied("env", name, answer);
            return None;
        }
        let vars = self.cfg.env.iter();
        vars.clone().find(|v| v.0 == name).map(|v| v.1.clone())
    }

    /// Runs host call `id` with its scalar arguments.
    pub(crate) fn host_call(&mut self, id: usize, args: &[Val]) -> Run<Val> {
        let Some(call) = self.prog.host.get(id).copied().flatten() else {
            let name = self.prog.host_names.get(id).cloned().unwrap_or_default();
            let text = format!("no host call `{name}`");
            return Err(Stop::Fault(Fault::internal(text)));
        };
        let arity = HostFn::ALL.iter().find(|h| h.1 == call).map_or(0, |h| h.2);
        if args.len() != arity {
            let text = format!("{} arguments to a host call of {arity}", args.len());
            return Err(Stop::Fault(Fault::internal(text)));
        }
        let bits = |i: usize| args[i].bits;
        let int = |i: usize| {
            let num = Num::Int {
                bits: 32,
                signed: true,
            };
            arith::wide(args[i].bits, num)
        };
        Ok(match call {
            HostFn::Write => {
                let bytes = self.given(args[1], bits(2))?;
                let fd = int(0);
                let done = match (fd, self.host.file(fd)) {
                    (1 | 2, _) => {
                        let done = self.print(fd, &bytes);
                        if let Err(e) = &done {
                            // Its reader is gone, as in `enrang run --vm x.en | head`.
                            if e.kind() == std::io::ErrorKind::BrokenPipe {
                                return Err(Stop::Exit(0));
                            }
                            let to = if fd == 1 { "stdout" } else { "stderr" };
                            let lost = || format!("cannot write to {to}: {e}");
                            self.host.output.lost.get_or_insert_with(lost);
                        }
                        done
                    }
                    (_, Some(file)) => file.write_all(&bytes),
                    _ => return Ok(number(OTHER)),
                };
                number(done.map_or_else(|e| failure(&e), |()| bytes.len() as i128))
            }
            HostFn::Read => {
                self.room(args[1], bits(2))?;
                let mut buffer = vec![0; bits(2).min(1 << 20) as usize];
                let fd = int(0);
                let got = match (fd, &mut self.host.stdin) {
                    (0, Some(text)) => text.read(&mut buffer),
                    (0, None) => std::io::stdin().lock().read(&mut buffer),
                    _ => match self.host.file(fd) {
                        Some(file) => file.read(&mut buffer),
                        None => return Ok(number(OTHER)),
                    },
                };
                match got {
                    Ok(n) => {
                        self.give(args[1].ptr(), &buffer[..n])?;
                        number(n as i128)
                    }
                    Err(e) => number(failure(&e)),
                }
            }
            HostFn::Open => {
                let path = self.text(args[0], bits(1))?;
                number(self.open(&path, bits(2)))
            }
            HostFn::Close => {
                let index = usize::try_from(int(0) - FIRST_FILE).ok();
                if let Some(file) = index.and_then(|i| self.host.files.get_mut(i)) {
                    *file = None;
                }
                Val::default()
            }
            HostFn::Delete => {
                let path = self.text(args[0], bits(1))?;
                number(self.delete(&path))
            }
            HostFn::EnvLen => {
                let name = self.text(args[0], bits(1))?;
                number(self.variable(&name).map_or(-1, |v| v.len() as i128))
            }
            HostFn::EnvCopy => {
                self.room(args[2], bits(3))?;
                let name = self.text(args[0], bits(1))?;
                match self.variable(&name) {
                    Some(v) => {
                        let n = v.len().min(bits(3) as usize);
                        self.give(args[2].ptr(), &v.as_bytes()[..n])?;
                        number(n as i128)
                    }
                    None => number(-1),
                }
            }
            HostFn::ArgsCount => Val::int(self.cfg.args.len() as u64),
            HostFn::ArgsLen => {
                let arg = self.cfg.args.get(bits(0) as usize);
                Val::int(arg.map_or(0, |a| a.len() as u64))
            }
            HostFn::ArgsCopy => {
                self.room(args[1], bits(2))?;
                let arg = self.cfg.args.get(bits(0) as usize).cloned();
                let arg = arg.unwrap_or_default();
                let n = arg.len().min(bits(2) as usize);
                self.give(args[1].ptr(), &arg.as_bytes()[..n])?;
                Val::int(n as u64)
            }
            HostFn::Now => number(self.now()),
            HostFn::Sleep => {
                let ms = bits(0) as i64;
                let ms = u64::try_from(ms).unwrap_or(0);
                match self.cfg.caps.clock {
                    true => {
                        let until = Instant::now() + Duration::from_millis(ms);
                        std::thread::sleep(until.saturating_duration_since(Instant::now()));
                    }
                    false => self.host.slept = self.host.slept.saturating_add(ms),
                }
                Val::default()
            }
            HostFn::Exit => return Err(Stop::Exit(int(0) as i32)),
            HostFn::Alloc => {
                let (size, align) = (bits(0), bits(1));
                if !align.is_power_of_two() {
                    let text = format!("an allocation aligned to {align}");
                    return Err(Stop::Fault(Fault::new(FaultKind::InvalidValue, text)));
                }
                let site = self.user_span();
                let kind = match bits(2) {
                    0 => Kind::Heap,
                    _ => Kind::Region,
                };
                let fits = self.mem.live_bytes.checked_add(size);
                match fits.is_some_and(|n| n <= self.cfg.limits.max_memory) {
                    true => self.mem.alloc(kind, size, align, site),
                    false => None,
                }
                .map_or(Val::default(), Val::from)
            }
            HostFn::Dealloc => {
                let site = self.user_span();
                self.mem.dealloc(args[0].ptr(), bits(1), bits(2), site)?;
                Val::default()
            }
            HostFn::Config => Val::int(match bits(0) {
                0 => u64::from(self.cfg.allocator == VmAllocator::Enrang),
                _ => 0,
            }),
            HostFn::Panic => return Err(Stop::Panic(self.text(args[0], bits(1))?)),
            HostFn::TestFrame => {
                let frame = self.given(args[0], bits(1))?;
                self.host.output.frames.push(frame);
                Val::default()
            }
        })
    }
}

/// A guest pointer the host was given that the guest may not use itself.
fn host_pointer(f: Fault) -> Stop {
    Stop::Fault(Fault {
        message: format!("{} ({})", f.message, f.kind.name()),
        kind: FaultKind::BadHostPointer,
        ..f
    })
}
