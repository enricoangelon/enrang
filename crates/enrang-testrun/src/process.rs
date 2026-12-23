//! A native program run as a process of its own: what it prints, how it ends, and what
//! it reports to whoever runs it.
//!
//! A program reports on its standard input, which here is one end of a socket: reading
//! from it finds the end at once, and what is written to it arrives here. Any other
//! stream would take a shell, or `unsafe`, to hand over.

use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Read, Write};
use std::net::Shutdown;
use std::os::fd::OwnedFd;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::os::unix::net::UnixStream;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use enrang_mono::frame;

/// The name of the signal `signal`, for those that a program's own mistakes cause.
pub fn signal_name(signal: i32) -> String {
    let name = match signal {
        4 => "SIGILL",
        5 => "SIGTRAP",
        6 => "SIGABRT",
        7 => "SIGBUS",
        8 => "SIGFPE",
        9 => "SIGKILL",
        11 => "SIGSEGV",
        _ => return format!("signal {signal}"),
    };
    format!("signal {signal}, {name}")
}

/// How a program ended, and all it wrote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ended {
    pub how: How,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub reports: Vec<u8>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum How {
    Exit(i32),
    Signal(i32),
    /// It ran for longer than it was given, and was stopped.
    OutOfTime,
}

/// An executable in a directory of its own, which goes away with it.
#[derive(Debug)]
pub struct Executable {
    dir: PathBuf,
    path: PathBuf,
}

impl Executable {
    /// Writes `bytes` to a new file that only its owner can reach.
    pub fn new(name: &str, bytes: &[u8]) -> io::Result<Executable> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let dir = loop {
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = format!("enrang-{}-{n}", std::process::id());
            let dir = std::env::temp_dir().join(dir);
            match fs::DirBuilder::new().mode(0o700).create(&dir) {
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                made => break made.map(|()| dir)?,
            }
        };
        let path = dir.join(name);
        let made = Executable { dir, path };
        fs::write(&made.path, bytes)?;
        fs::set_permissions(&made.path, fs::Permissions::from_mode(0o700))?;
        Ok(made)
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Runs it in `dir` for at most `limit`, with `stdin` to read. `env` is all it sees
    /// of the environment, unless it is given this process's own.
    pub fn run(
        &self,
        dir: &Path,
        args: &[String],
        env: Option<&[(&str, &str)]>,
        stdin: &[u8],
        limit: Duration,
    ) -> io::Result<Ended> {
        let (ours, theirs) = UnixStream::pair()?;
        let mut input = ours.try_clone()?;
        let mut command = Command::new(&self.path);
        command.args(args).current_dir(dir);
        if let Some(env) = env {
            command.env_clear().envs(env.iter().copied());
        }
        command.stdin(OwnedFd::from(theirs));
        command.stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = start(&mut command)?;
        // It holds the program's end of the socket.
        drop(command);
        let (stdout, stderr) = (child.stdout.take(), child.stderr.take());
        let (done, end) = mpsc::channel();
        let (out, err, reports) = thread::scope(|s| {
            let out = s.spawn(reader(stdout, done.clone()));
            let err = s.spawn(reader(stderr, done.clone()));
            let reports = s.spawn(reader(Some(ours), done));
            s.spawn(move || {
                // It need not read all of it.
                let _ = input.write_all(stdin);
                let _ = input.shutdown(Shutdown::Write);
            });
            // Its streams end when it does.
            let ended = (0..3).try_for_each(|_| end.recv_timeout(limit));
            let killed = ended.is_err() && child.kill().is_ok();
            let texts = [out, err, reports].map(|t| t.join().expect("a reader never panics"));
            let [out, err, reports] = texts;
            (out, err, (reports, killed))
        });
        let (reports, killed) = reports;
        let status = child.wait()?;
        let how = match (status.code(), status.signal()) {
            _ if killed => How::OutOfTime,
            (Some(code), _) => How::Exit(code),
            (None, signal) => How::Signal(signal.unwrap_or_default()),
        };
        Ok(Ended {
            how,
            stdout: out,
            stderr: err,
            reports,
        })
    }
}

impl Drop for Executable {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
        let _ = fs::remove_dir(&self.dir);
    }
}

/// Starts `command`. Another thread that starts a process at the moment the file is
/// written holds it open for a while, and the system runs no such file.
pub fn start(command: &mut Command) -> io::Result<Child> {
    let mut wait = Duration::from_millis(1);
    loop {
        match command.spawn() {
            Err(e)
                if e.kind() == io::ErrorKind::ExecutableFileBusy
                    && wait < Duration::from_secs(2) =>
            {
                thread::sleep(wait);
                wait *= 2;
            }
            made => return made,
        }
    }
}

fn reader(from: Option<impl Read + Send>, done: mpsc::Sender<()>) -> impl FnOnce() -> Vec<u8> {
    move || {
        let mut bytes = Vec::new();
        if let Some(mut from) = from {
            let _ = from.read_to_end(&mut bytes);
        }
        let _ = done.send(());
        bytes
    }
}

/// What a program told on its reporting stream (TESTING 5).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reports {
    /// A test's messages.
    pub frames: Vec<Vec<u8>>,
    /// A test's panic, as SPEC 9.1 writes one.
    pub panic: Option<String>,
    /// With `--alloc-stats`, unless something cut the program short.
    pub counts: Option<Counts>,
}

/// How many allocations a program made, then the blocks and the bytes it never gave
/// back.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Counts {
    pub made: u64,
    pub blocks: u64,
    pub bytes: u64,
}

impl Reports {
    pub fn read(mut bytes: &[u8]) -> Reports {
        let mut out = Reports::default();
        while let Some((frame, rest)) = first_frame(bytes) {
            match Counts::read(frame) {
                Some(counts) => out.counts = Some(counts),
                None => out.frames.push(frame.to_vec()),
            }
            bytes = rest;
        }
        if let Some((text, end)) = bytes.split_last_chunk::<{ Counts::FRAME }>()
            && let Some(counts) = Counts::read(end)
        {
            out.counts = Some(counts);
            bytes = text;
        }
        out.panic = (!bytes.is_empty()).then(|| String::from_utf8_lossy(bytes).into_owned());
        out
    }
}

/// The frame that `bytes` starts with, and what follows it.
fn first_frame(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let (head, _) = bytes.split_first_chunk::<8>()?;
    let [a, b, c, _, length @ ..] = *head;
    let whole = 8usize.checked_add(u32::from_le_bytes(length) as usize)?;
    ([a, b, c] == frame::MAGIC).then(|| bytes.split_at_checked(whole))?
}

/// The numbers of the blocks that ran in a program with probes: their frames come in
/// between whatever else it told.
pub fn hits(reports: &[u8]) -> BTreeSet<u32> {
    let [a, b, c] = frame::MAGIC;
    let head = [a, b, c, frame::HIT, 4, 0, 0, 0];
    let frames = reports.windows(12).filter(|w| w[..8] == head);
    frames
        .map(|w| u32::from_le_bytes(w[8..].try_into().expect("four bytes")))
        .collect()
}

impl Counts {
    const FRAME: usize = 37;

    fn read(frame: &[u8]) -> Option<Counts> {
        let frame: &[u8; Counts::FRAME] = frame.try_into().ok()?;
        let known = frame[..3] == frame::MAGIC && frame[3] == frame::COUNTS;
        let [made, blocks, bytes] = [13, 21, 29].map(|at| {
            let word = frame[at..at + 8].try_into().expect("eight bytes");
            u64::from_le_bytes(word)
        });
        known.then_some(Counts {
            made,
            blocks,
            bytes,
        })
    }
}
