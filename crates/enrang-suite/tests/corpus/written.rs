//! Programs of MIR written by hand, as machine code: those that the VM's suite has for
//! what no source program reaches while the compiler is right. A runtime of two
//! functions goes with each, which writes what `main` returned, or which panic it came
//! to with the words of it.
//!
//! Some more see what no output shows: that a failed check tells its panic the right
//! words from whatever registers it finds them in, and that a large frame touches its
//! pages from the top down.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use enrang_base::{FileOrigin, SourceMap, intern};
use enrang_diag::DiagCtx;
use enrang_driver::MonoProgram;
use enrang_driver::native::{AllocMode, CodegenOptions, NativeOptions, executable};
use enrang_hir::{CheckedProgram, Contract, DefId, LangItem, ResultPerm, RetSources, Tcx};
use enrang_mir::{Body, BodyOwner, parse_module};
use enrang_mono::{BodyProvider, MonoError, Root, monomorphise};
use enrang_testkit::decode::{Inst, Operand, decode_all};
use enrang_testkit::elf::{Elf, Symbol, check_executable};
use enrang_testkit::{Harness, golden};
use enrang_testrun::process::{Executable, How};

use crate::TIME;

/// Writes the eight bytes at `_2` to the first stream, and ends.
const START: &str = r#"
@unsafe fn start() -> never {
  let _1: int temp;
  let _2: *int temp;
  region r0: whole;
  region r1: asm in r0;
  bb0: {
    _1 = main() -> bb1;
  }
  bb1: {
    _2 = addr_of _1;
    asm("syscall", rax in const 1: u64, rdi in const 1: u64, rsi in copy _2, rdx in const 8: u64, rax out, rcx out, r11 out) @ r1;
    asm("syscall", rax in const 60: u64, rdi in const 0: u64, rax out, rcx out, r11 out) @ r1;
    unreachable;
  }
}
"#;

/// What the check `item` calls: it writes the four words it gets, and ends with a
/// status that says which it is.
fn fail(item: usize) -> String {
    let status = FAILED + item;
    let write = |i: usize| {
        format!(
            r#"
    _5 = addr_of _{i};
    asm("syscall", rax in const 1: u64, rdi in const 1: u64, rsi in copy _5, rdx in const 8: u64, rax out, rcx out, r11 out) @ r1;"#
        )
    };
    let writes: String = (1..=4).map(write).collect();
    format!(
        r#"
@unsafe fn fail{item}(_1: i64, _2: i64, _3: i64, _4: i64) -> never {{
  let _5: *i64 temp;
  region r0: whole;
  region r1: asm in r0;
  bb0: {{{writes}
    asm("syscall", rax in const 60: u64, rdi in const {status}: u64, rax out, rcx out, r11 out) @ r1;
    unreachable;
  }}
}}
"#
    )
}

const FAILED: usize = 100;

/// The bodies of a module as they are.
struct Written<'a> {
    tcx: &'a Tcx,
    bodies: BTreeMap<BodyOwner, Arc<Body>>,
}

impl BodyProvider for Written<'_> {
    fn body(&mut self, owner: BodyOwner) -> Result<Option<Arc<Body>>, String> {
        Ok(self.bodies.get(&owner).cloned())
    }

    fn contract(&self, def: DefId) -> Arc<Contract> {
        let stated = self.tcx.contract_memo(def);
        stated.unwrap_or_else(|| {
            Arc::new(Contract {
                perms: Vec::new(),
                sources: RetSources::NoLoans,
                result: ResultPerm::None,
                through_fields: Vec::new(),
                through_read: Vec::new(),
                stores: Vec::new(),
                moves_or_writes: Vec::new(),
            })
        })
    }
}

/// The program that the module `text` is with that runtime.
fn program(text: &str) -> Result<MonoProgram, String> {
    let fails: String = (0..LangItem::HELPERS.len()).map(fail).collect();
    with_runtime(&format!("{text}{START}{fails}"))
}

/// The program that the module `text` is, which has a runtime: `start`, and a function
/// `fail<i>` for each check.
pub fn with_runtime(text: &str) -> Result<MonoProgram, String> {
    let text = format!("target \"x86_64-linux\"; {text}");
    let (mut tcx, bodies) = parse_module(&text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let path = PathBuf::from("module.mir");
    map.add(path, Arc::from(text.as_str()), FileOrigin::User);
    let bodies: BTreeMap<_, _> = (bodies.into_iter())
        .map(|b| (b.owner, Arc::new(b)))
        .collect();
    let named: BTreeMap<_, _> = (bodies.keys())
        .filter_map(|&owner| match owner {
            BodyOwner::Fn(d) => Some((tcx.def(d).name()?, d)),
            _ => None,
        })
        .collect();
    for (i, &item) in LangItem::HELPERS.iter().enumerate() {
        tcx.set_lang(item, named[&intern(&format!("fail{i}"))]);
    }
    let start = named[&intern("start")];
    tcx.set_lang(LangItem::OsStart, start);
    let mut provider = Written { tcx: &tcx, bodies };
    let (checked, mut dcx) = (CheckedProgram::default(), DiagCtx::default());
    let (root, map) = (Root::Body(BodyOwner::Fn(start)), Arc::new(map));
    let made = monomorphise(&tcx, &checked, &mut provider, root, map, &mut dcx);
    made.map_err(|e| match e {
        MonoError::Internal(text) | MonoError::Later(_, text) => text,
        MonoError::Aborted => "mono reported an error".to_owned(),
    })
}

/// The executable that the program is, or why it is none.
pub fn made(program: &MonoProgram, options: &NativeOptions) -> Result<Vec<u8>, String> {
    let made = executable(program, options, &mut DiagCtx::default());
    made.map_err(|error| format!("{error:?}"))
}

/// What a run of an executable wrote, and the check that ended it.
type Words = (Option<LangItem>, Vec<i64>);

fn words(bytes: &[u8]) -> Result<Words, String> {
    let file = Executable::new("written", bytes).map_err(|e| e.to_string())?;
    let ran = file.run(Path::new("."), &[], Some(&[]), &[], TIME);
    let ran = ran.map_err(|e| e.to_string())?;
    let words: Result<Vec<i64>, _> = (ran.stdout.chunks(8))
        .map(|w| w.try_into().map(i64::from_le_bytes))
        .collect();
    let words = words.map_err(|_| format!("it wrote {:?}", ran.stdout))?;
    match ran.how {
        How::Exit(0) => Ok((None, words)),
        How::Exit(n) if n as usize >= FAILED => {
            Ok((Some(LangItem::HELPERS[n as usize - FAILED]), words))
        }
        how => Err(format!("it ended with {how:?}")),
    }
}

/// How the program ends: `exit` with what `main` returned, or the panic with what it
/// was told of an index.
fn ended(program: &MonoProgram, code: CodegenOptions) -> Result<String, String> {
    let options = NativeOptions {
        code,
        symbols: false,
    };
    let bytes = made(program, &options)?;
    check_executable(&bytes).map_err(|e| e.join("\n"))?;
    let (item, words) = words(&bytes)?;
    Ok(match (item, &words[..]) {
        (None, [value]) => format!("exit {value}"),
        // Whether the index is signed is one bit of its word.
        (Some(LangItem::PanicBounds), [i, _, n, _]) => {
            format!("panic index {i} is out of bounds for length {n}")
        }
        // The texts of a class panic are the corpus's to check.
        (Some(LangItem::PanicClass), _) => "panic assignment expected".to_owned(),
        (Some(LangItem::PanicNull), _) => "panic unexpected null".to_owned(),
        (item, words) => return Err(format!("it came to {item:?} with {words:?}")),
    })
}

fn case(path: &Path) -> Result<(), String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let stated = text.lines().next().and_then(|l| l.strip_prefix("//! vm: "));
    let stated = stated.ok_or("its first line is no `//! vm: ` header")?;
    let program = program(&text)?;
    let kinds = [AllocMode::None, AllocMode::Linear];
    let chaos = (0..CHAOS).map(AllocMode::Chaos);
    for regalloc in kinds.into_iter().chain(chaos) {
        for simplify in [false, true] {
            let code = CodegenOptions {
                simplify,
                regalloc,
                ..CodegenOptions::default()
            };
            let ended = ended(&program, code);
            let same = |e: &String| match e.starts_with("exit") {
                true => e == stated,
                false => stated.starts_with(e),
            };
            if !ended.as_ref().is_ok_and(same) {
                return Err(format!(
                    "with {code:?} it must end with `{stated}`, not {ended:?}"
                ));
            }
        }
    }
    Ok(())
}

/// How many ways of `chaos` each program is made in.
const CHAOS: u64 = 10;

/// What ends in the VM alone: only it has a host to call, and finds each fault.
fn natively(text: &str) -> bool {
    !text.starts_with("//! vm: fault") && !text.contains("host_call")
}

const INDEX: &str = r#"
fn main() -> int {
  bb0: {
    _0 = at(const 7: isize, const 3: isize) -> bb1;
  }
  bb1: {
    return;
  }
}
fn at(_1: isize, _2: isize) -> int {
  bb0: {
    check_bounds(copy _1, copy _2);
    _0 = const 0: int;
    return;
  }
}
"#;

const CLASS: &str = r#"
class Animal {
  legs: int;
}
class Dog extends Animal {
}
fn main() -> int {
  let _1: Dog temp;
  let _2: &Dog temp;
  let _3: &Animal temp;
  bb0: {
    set_table(_1, Dog);
    _1.legs = const 4: int;
    _2 = &_1 [explicit] excl;
    _3 = convert(upcast, copy _2);
    _0 = at(copy _3) -> bb1;
  }
  bb1: {
    return;
  }
}
fn at(_1: &Animal) -> int {
  bb0: {
    check_class(*_1, assign, ref);
    _0 = const 0: int;
    return;
  }
}
"#;

/// The instructions of the function `name`, of an executable with symbols.
fn code_of(bytes: &[u8], elf: &Elf, name: &str) -> Vec<Inst> {
    let own = |s: &&Symbol| s.name.split('.').next() == Some(name);
    let symbol = elf.symbols.iter().find(own).expect("its symbol");
    let text = elf.section(".text").expect("code");
    let from = (symbol.value - text.memory().start + text.file().start) as usize;
    let code = &bytes[from..from + symbol.size as usize];
    let (insts, bad) = decode_all(code, symbol.value, elf.mode());
    assert_eq!(bad, None);
    insts
}

/// The registers that the first comparison of `insts` reads.
fn compared(insts: &[Inst]) -> Vec<String> {
    let first = insts.iter().find(|i| i.mnemonic == "cmp");
    let operands = &first.expect("a comparison").operands;
    let regs = operands.iter().filter_map(|o| match o {
        Operand::Reg(r) => Some(r.to_string()),
        _ => None,
    });
    regs.collect()
}

/// Makes the program `text` with its registers given in many ways, and `check`s what
/// each run wrote. The registers that the first comparison of `at` read, in all ways.
fn placed(
    text: &str,
    ways: u64,
    check: impl Fn(&Elf, Words) -> Result<(), String>,
) -> Result<BTreeSet<Vec<String>>, String> {
    let program = program(text)?;
    let mut seen = BTreeSet::new();
    for seed in 0..ways {
        let code = CodegenOptions {
            regalloc: AllocMode::Chaos(seed),
            ..CodegenOptions::default()
        };
        let options = NativeOptions {
            code,
            symbols: true,
        };
        let bytes = made(&program, &options)?;
        let elf = check_executable(&bytes).map_err(|e| e.join("\n"))?;
        let found = compared(&code_of(&bytes, &elf, "at"));
        // One run for each placing says it all.
        if !seen.contains(&found) {
            let checked = words(&bytes).and_then(|words| check(&elf, words));
            checked.map_err(|e| format!("from {found:?}: {e}"))?;
            seen.insert(found);
        }
    }
    Ok(seen)
}

/// The two numbers of a bounds panic, also when each lies where the other must go
/// (TESTING 6).
fn index_from_any_registers() -> Result<(), String> {
    let seen = placed(INDEX, 400, |_, (item, words)| {
        let [7, signed, 3, _] = words[..] else {
            return Err(format!("{words:?}"));
        };
        assert_eq!((item, signed & 0xFF), (Some(LangItem::PanicBounds), 1));
        Ok(())
    })?;
    let crossed = ["rsi", "rdi"].map(str::to_owned).to_vec();
    match seen.contains(&crossed) {
        true => Ok(()),
        false => Err(format!("never from {crossed:?}, but from {seen:?}")),
    }
}

/// The table of the object that a class panic tells of, from every register.
fn table_from_any_register() -> Result<(), String> {
    let seen = placed(CLASS, 200, |elf, (item, words)| {
        let table = elf.symbols.iter().find(|s| s.name == "table of Dog");
        let table = table.expect("the table").value;
        assert_eq!(item, Some(LangItem::PanicClass));
        match words[0] as u64 == table {
            true => Ok(()),
            false => Err(format!("{words:x?} and not {table:#x}")),
        }
    })?;
    let from: BTreeSet<&str> = seen.iter().map(|r| r[0].as_str()).collect();
    let all = ["r12", "r13", "r14", "r15", "r8", "r9", "rbx", "rdi", "rsi"];
    match all.iter().all(|r| from.contains(r)) {
        true => Ok(()),
        false => Err(format!("only from {from:?}")),
    }
}

/// How functions with locals of so many bytes begin, up to where their frames are
/// made: each page is touched, from the top down, before the stack pointer moves over
/// it (ARCHITECTURE 8.1).
fn large_frames() -> Result<(), String> {
    let mut out = String::new();
    for size in [4080, 4096, 33_000, 1_000_000] {
        let text = format!(
            "
fn main() -> int {{
  let _1: u8[{size}] temp;
  let _2: *u8[{size}] temp;
  let _3: **u8[{size}] temp;
  bb0: {{
    _2 = addr_of _1;
    _3 = addr_of _2;
    _0 = const 4: int;
    return;
  }}
}}
"
        );
        let program = program(&text)?;
        let options = NativeOptions {
            code: CodegenOptions::default(),
            symbols: true,
        };
        let bytes = made(&program, &options)?;
        let elf = check_executable(&bytes).map_err(|e| e.join("\n"))?;
        if words(&bytes)? != (None, vec![4]) {
            return Err(format!("with {size} bytes it did not end well"));
        }
        let insts = code_of(&bytes, &elf, "main");
        let made = |i: &&Inst| i.mnemonic == "sub" && i.text().starts_with("sub rsp");
        let end = insts.iter().find(made).ok_or("no frame")?.end();
        out.push_str(&format!("{size} bytes of locals:\n"));
        for i in insts.iter().take_while(|i| i.address < end) {
            // A branch as a distance: where the code lies is no part of this.
            let text = match i.target() {
                Some(to) => format!("{} {:+}", i.mnemonic, to.wrapping_sub(i.address) as i64),
                None => i.text(),
            };
            out.push_str(&format!("  {text}\n"));
        }
    }
    golden("corpus", "large-frames.txt", &out).map_err(|e| e.to_string())
}

pub fn cases(h: &mut Harness, root: &Path) {
    h.case("placed/an index", index_from_any_registers);
    h.case("placed/a table", table_from_any_register);
    h.case("placed/large frames", large_frames);
    let dir = root.join("crates/enrang-vm/tests/vm/forms");
    let mut files: Vec<PathBuf> = (fs::read_dir(&dir).expect("the VM's programs"))
        .map(|f| f.expect("a file").path())
        .collect();
    files.sort();
    for path in files {
        let text = fs::read_to_string(&path).expect("a program");
        if natively(&text) {
            let name = path.file_stem().expect("a name").to_string_lossy();
            h.case(format!("written/{name}"), move || case(&path));
        }
    }
}
