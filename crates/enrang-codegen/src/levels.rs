//! What phase 4 asks of code that names the processor (ARCHITECTURE 7.13, 7.14, 6.8):
//! the instructions and registers of each `asm`, the atomic operations an old processor
//! lacks, and where a function with `@naked` or `@bits` may stand. It reads the MIR of
//! every module, reached or not, built from source or read from an interface file, at the
//! target's level.

use std::ops::Range;

use enrang_base::{BytePos, FileOrigin, Span};
use enrang_diag::{Code, DiagCtx, Diagnostic, Edit, Help, did_you_mean};
use enrang_hir::{AsmText, DefId, FloatTy, IntrinsicKind, Tcx, Ty, TyKind};
use enrang_mir::{
    AsmStmt, Bodies, Body, BodyOwner, Callee, Operand, StatementKind, TerminatorKind,
};
use enrang_target::{Arch, AsmAttrs, CpuLevel, Feature, FeatureSet, Phys, Reg, TargetSpec, Width};
use enrang_x86::{Inline, InlineError, InlineErrorKind as E, InlineOptions, Mode, parse_inline};

/// How the `asm`s of a function are read.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) struct AsmRules {
    pub mode: Mode,
    pub allowed: FeatureSet,
    pub naked: bool,
    nop_after_popa: bool,
}

impl AsmRules {
    pub fn new(spec: &TargetSpec, attrs: AsmAttrs) -> AsmRules {
        AsmRules {
            mode: match attrs.bits {
                Some(16) => Mode::M16,
                Some(32) => Mode::M32,
                Some(_) => Mode::M64,
                None => spec.code_mode.into(),
            },
            // A row of the VM has no level: there the text is read and never runs.
            allowed: match spec.arch {
                Arch::Mir => FeatureSet::of(Feature::ALL),
                _ => spec.allowed.union(attrs.requires),
            },
            naked: attrs.naked,
            nop_after_popa: spec.cpu == CpuLevel::I386,
        }
    }

    pub fn read(&self, text: &str) -> Result<Inline, Vec<InlineError>> {
        let options = InlineOptions {
            naked: self.naked,
            nop_after_popa: self.nop_after_popa,
            ..InlineOptions::new(self.mode, self.allowed)
        };
        parse_inline(text, &options)
    }
}

/// Phase 4 over `bodies`, reported to `dcx`, whose phase is not ended.
pub fn check_levels(tcx: &Tcx, bodies: &Bodies, dcx: &mut DiagCtx) {
    let spec = tcx.target();
    for b in bodies.values() {
        let attrs = b.owner.def(tcx).map(|d| tcx.def(d).attrs.asm());
        let mut check = Check {
            tcx,
            b,
            spec,
            rules: AsmRules::new(spec, attrs.unwrap_or_default()),
            dcx: &mut *dcx,
        };
        check.function();
        check.atomics();
        for block in b.blocks.iter() {
            for st in &block.stmts {
                if let StatementKind::Asm(asm) = &st.kind {
                    check.asm(asm);
                }
            }
            if let TerminatorKind::Call {
                callee: Callee::Fn(f),
                ..
            } = &block.term.kind
            {
                check.call(f.def, block.term.span);
            }
        }
    }
}

struct Check<'a> {
    tcx: &'a Tcx,
    b: &'a Body,
    spec: &'a TargetSpec,
    rules: AsmRules,
    dcx: &'a mut DiagCtx,
}

fn bits(mode: Mode) -> u32 {
    match mode {
        Mode::M16 => 16,
        Mode::M32 => 32,
        Mode::M64 => 64,
    }
}

/// A processor of the level that has no more than it.
fn an_example(level: CpuLevel) -> &'static str {
    match level {
        CpuLevel::I386 => "an 80386",
        CpuLevel::I486 => "an 80486",
        CpuLevel::I586 => "a Pentium",
        CpuLevel::I686 => "a Pentium Pro",
        CpuLevel::Sse2 => "a Pentium 4",
        CpuLevel::X86_64 => "an early Athlon 64",
    }
}

/// What `core` has instead of an instruction.
fn in_core(name: &str) -> Option<&'static str> {
    Some(match name {
        "bswap" => "`x.swapBytes()` in `core` does the same at every level, with no `asm`",
        "popcnt" => "`x.countOnes()` in `core` does the same at every level, with no `asm`",
        "cpuid" => "`cpu.has(\"...\")` in `core` tells what the processor has, at every level",
        _ => return None,
    })
}

impl Check<'_> {
    fn emit(&mut self, diag: Diagnostic) {
        self.dcx.emit(diag);
    }

    fn error(&mut self, code: Code, message: String, span: Span, label: impl Into<String>) {
        self.emit(Diagnostic::new(code, message, span, label.into()));
    }

    // -----------------------------------------------------------------------------
    // `@naked` and `@bits`.

    fn function(&mut self) {
        let BodyOwner::Fn(def) = self.b.owner else {
            return;
        };
        let data = self.tcx.def(def);
        let (attrs, span) = (data.attrs.asm(), data.name_span);
        let name = data.name().map_or("", |n| n.as_str());
        if !attrs.naked {
            if let Some(bits) = attrs.bits {
                let diag = Diagnostic::new(
                    Code::EN0913,
                    format!("`@bits({bits})` needs `@naked`"),
                    span,
                    format!("only the `asm` of a `@naked` function can be {bits}-bit code"),
                );
                self.emit(diag);
            }
            return;
        }
        let mut asm = None;
        let mut others = false;
        for st in self.b.blocks.iter().flat_map(|block| &block.stmts) {
            match &st.kind {
                StatementKind::Asm(a) if asm.is_none() => asm = Some(a),
                StatementKind::Nop
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_) => {}
                _ => others = true,
            }
        }
        let calls = self.b.blocks.iter().any(|block| {
            let end = &block.term.kind;
            !matches!(
                end,
                TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Unreachable
            )
        });
        let bound = asm.and_then(|a| {
            let ins = a.ins.first().map(|(name, _)| name);
            ins.or(a.outs.first().map(|(name, _)| name))
                .or(a.clobbers.first())
        });
        if let Some(bound) = bound {
            let diag = Diagnostic::new(
                Code::EN0913,
                "the `asm` of a `@naked` function has no operands".to_owned(),
                bound.span,
                "nothing puts a value here: such a function has only its own instructions",
            );
            self.emit(diag.with_help(Help::text(
                "read the arguments from the registers the caller puts them in",
            )));
        } else if asm.is_none() || others || calls {
            let diag = Diagnostic::new(
                Code::EN0913,
                format!("the body of the `@naked` function `{name}` must be one `asm`"),
                span,
                "it has no frame, so nothing else can run in it",
            );
            self.emit(diag);
        }
    }

    fn call(&mut self, callee: DefId, span: Span) {
        let data = self.tcx.def(callee);
        let own = bits(self.spec.code_mode.into());
        let Some(theirs) = data.attrs.bits.filter(|&b| u32::from(b) != own) else {
            return;
        };
        let name = data.name().map_or("", |n| n.as_str());
        let diag = Diagnostic::new(
            Code::EN0913,
            format!("`{name}` is {theirs}-bit code, which can't be called"),
            span,
            format!("the processor is in {own}-bit mode here"),
        );
        self.emit(diag.with_help(Help::text(
            "jump to it from an `asm` that has changed the mode",
        )));
    }

    // -----------------------------------------------------------------------------
    // Atomic operations.

    fn atomics(&mut self) {
        if self.spec.arch == Arch::Mir {
            return;
        }
        let allowed = self.rules.allowed;
        let lacks = |feature| !allowed.contains(feature);
        if lacks(Feature::Cmpxchg8b) {
            let wide = (self.b.locals.iter())
                .find(|l| self.tcx.any_ty(l.ty, &mut |tcx, t| is_atomic64(tcx, t)));
            if let Some(local) = wide {
                self.atomic("Atomic64", Feature::Cmpxchg8b, local.span);
            }
        }
        let blocks = self.b.blocks.iter();
        let ops = blocks.flat_map(|block| &block.stmts).filter_map(|st| {
            let StatementKind::Intrinsic { kind, .. } = &st.kind else {
                return None;
            };
            let (name, feature) = match kind {
                IntrinsicKind::AtomicCompareExchange => ("compareExchange", Feature::Cmpxchg),
                IntrinsicKind::AtomicFetchAdd => ("fetchAdd", Feature::Xadd),
                _ => return None,
            };
            lacks(feature).then_some((name, feature, st.span))
        });
        for (name, feature, span) in ops.collect::<Vec<_>>() {
            self.atomic(name, feature, span);
        }
    }

    fn atomic(&mut self, name: &str, feature: Feature, span: Span) {
        let level = self.spec.cpu.name();
        let mut diag = Diagnostic::new(
            Code::EN0910,
            format!(
                "`{name}` needs CPU feature `{}`, which target level `{level}` does not have",
                feature.name()
            ),
            span,
            self.lowest_label(name, feature),
        );
        if let Some(help) = self.higher_level(feature) {
            diag = diag.with_help(help);
        }
        self.emit(diag);
    }

    fn lowest_label(&self, what: &str, feature: Feature) -> String {
        match CpuLevel::lowest_with(feature, self.spec.arch) {
            Some(level) => format!("`{what}` needs level `{}` or higher", level.name()),
            None => format!("no level has `{what}`"),
        }
    }

    fn higher_level(&self, feature: Feature) -> Option<Help> {
        let level = CpuLevel::lowest_with(feature, self.spec.arch)?;
        let text = format!("build for a higher level: `--cpu={}`", level.name());
        Some(Help::text(text))
    }

    // -----------------------------------------------------------------------------
    // `asm`.

    fn asm(&mut self, asm: &AsmStmt) {
        let ins = asm.ins.iter().map(|(name, op)| {
            let ty = match op {
                Operand::Copy(p) | Operand::Move(p) => self.b.place_ty(self.tcx, *p).map(|t| t.ty),
                Operand::Const(c) => Some(c.ty),
            };
            (*name, ty)
        });
        let ins: Vec<_> = ins.collect();
        let outs = asm.outs.iter().map(|(name, place)| {
            let ty = place.and_then(|p| self.b.place_ty(self.tcx, p));
            (*name, ty.map(|t| t.ty))
        });
        let outs: Vec<_> = outs.collect();
        for list in [ins, outs] {
            let mut bound: Vec<(AsmText, Phys)> = Vec::new();
            for (name, ty) in list {
                let Some(phys) = self.register(name) else {
                    continue;
                };
                match bound.iter().find(|(_, other)| other.meets(phys)) {
                    Some((other, _)) => self.error(
                        Code::EN0903,
                        format!("`{}` is bound already", name.text),
                        name.span,
                        format!("it shares its bits with `{}`", other.text),
                    ),
                    None => {
                        bound.push((name, phys));
                        self.fits(name, phys, ty);
                    }
                }
            }
        }
        for &name in &asm.clobbers {
            self.register(name);
        }
        match self.rules.read(asm.template.text.as_str()) {
            Ok(code) => {
                if self.rules.nop_after_popa {
                    for at in code.popa {
                        self.popa(asm, at);
                    }
                }
            }
            Err(errors) => {
                for error in errors {
                    let diag = self.explain(asm.template, error);
                    self.emit(diag);
                }
            }
        }
    }

    /// The register `name` is, if an `asm` can bind it.
    fn register(&mut self, name: AsmText) -> Option<Phys> {
        let mode = self.spec.code_mode;
        let text = name.text.as_str();
        let Some(phys) = Phys::parse(text) else {
            let all: Vec<String> = Phys::all()
                .filter(|p| p.valid_in(mode))
                .map(Phys::name)
                .collect();
            let names: Vec<&str> = all.iter().map(String::as_str).collect();
            let mut diag = Diagnostic::new(
                Code::EN0904,
                format!("`{text}` is no register that an `asm` can bind"),
                name.span,
                "not a general register, and not an SSE one",
            );
            if matches!(text, "memory" | "flags" | "cc") {
                diag = diag.with_help(Help::text(
                    "leave it out: flags and memory always count as changed",
                ));
            } else if let Some(similar) = did_you_mean(text, &names) {
                diag = diag.with_help(Help::text(format!("did you mean `{similar}`?")));
            }
            self.emit(diag);
            return None;
        };
        if let Some(Reg::Sp | Reg::Bp) = phys.reg() {
            let what = match phys.reg() {
                Some(Reg::Sp) => "the stack",
                _ => "the function's frame",
            };
            let mut diag = Diagnostic::new(
                Code::EN0905,
                format!("`{text}` can't be bound"),
                name.span,
                format!("the compiler finds {what} with it"),
            );
            if let Some(w) = phys.width() {
                let other = Phys::G(Reg::Ax, w).name();
                diag = diag.with_help(Help::text(format!(
                    "to read it, copy it inside the `asm`: `mov {other}, {text}`"
                )));
            }
            self.emit(diag);
            return None;
        }
        if !phys.valid_in(mode) {
            self.only_in_64(text, name.span);
            return None;
        }
        Some(phys)
    }

    fn only_in_64(&mut self, name: &str, span: Span) {
        let diag = only_in_64(name, span, bits(self.rules.mode));
        self.emit(diag);
    }

    /// Whether a value of type `ty` is as wide as `phys`.
    fn fits(&mut self, name: AsmText, phys: Phys, ty: Option<Ty>) {
        let Some(ty) = ty else { return };
        let word = bits(self.spec.code_mode.into());
        let float = |f| match f {
            FloatTy::F32 => 32,
            FloatTy::F64 => 64,
        };
        // How wide it is, and whether an SSE register holds it.
        let kind = match self.tcx.kind(ty) {
            TyKind::Bool => Some((8, false)),
            TyKind::Raw(_) => Some((word, false)),
            TyKind::Int(int) => Some((int.bits(word), false)),
            TyKind::Float(f) => Some((float(f), true)),
            TyKind::Error => return,
            _ => None,
        };
        let shown = self.tcx.ty_string(ty);
        let text = name.text;
        let holds = match phys.width() {
            Some(w) => format!("`{text}` holds {} bits", w.bits()),
            None => format!("`{text}` holds an `f32` or an `f64`"),
        };
        let Some((wide, sse)) = kind else {
            let diag = Diagnostic::new(
                Code::EN0903,
                format!("a register can't hold a `{shown}`"),
                name.span,
                holds,
            );
            self.emit(diag.with_help(Help::text("bind a number, a `bool` or a raw pointer")));
            return;
        };
        if phys.width().map_or(sse, |w| !sse && w.bits() == wide) {
            return;
        }
        let mut diag = Diagnostic::new(
            Code::EN0903,
            format!("`{text}` can't hold a `{shown}`"),
            name.span,
            format!(
                "{holds}, and `{shown}` is {}",
                match sse {
                    true => "a float".to_owned(),
                    false => format!("{wide} bits wide"),
                }
            ),
        );
        let fitting = phys.reg().filter(|_| !sse).and_then(|r| {
            let other = Phys::G(r, Width::of(wide / 8)?);
            other.valid_in(self.spec.code_mode).then(|| other.name())
        });
        if let Some(other) = fitting {
            diag = diag.with_help(Help::suggest(
                "name the register of that width",
                vec![Edit::replace(name.span, other)],
            ));
        }
        self.emit(diag);
    }

    /// Where `range` of a template is, or all of the literal when its text was escaped or
    /// its source is not here.
    fn within(&self, template: AsmText, range: Range<usize>) -> Span {
        let literal = self.tcx.map().text(template.span);
        let text = template.text.as_str();
        let exact = literal.len() == text.len() + 2 && &literal[1..=text.len()] == text;
        if !exact {
            return template.span;
        }
        let start = template.span.lo.0 + 1;
        // An empty range is where something is missing: the instruction it ends.
        let range = match range.is_empty() && range.start > 0 {
            true => range.start - 1..range.end,
            false => range,
        };
        Span {
            lo: BytePos(start + range.start as u32),
            hi: BytePos(start + range.end as u32),
        }
    }

    fn popa(&mut self, asm: &AsmStmt, at: Range<usize>) {
        let name = asm.template.text.as_str()[at.clone()].to_owned();
        let diag = Diagnostic::new(
            Code::EN0914,
            format!("`{name}` can corrupt `eax` on an 80386"),
            self.within(asm.template, at),
            "a `nop` goes after it, which avoids the worst of it",
        );
        self.emit(diag.with_help(Help::text("pop the registers one at a time, as `pop edi`")));
    }

    /// What is wrong with a template, as its reader found it.
    fn explain(&self, template: AsmText, error: InlineError) -> Diagnostic {
        let span = self.within(template, error.range);
        let mode = bits(self.rules.mode);
        let diag =
            |code, message: String, label: String| Diagnostic::new(code, message, span, label);
        let operands = |message: String, label: &str| diag(Code::EN0903, message, label.to_owned());
        let similar = |d: Diagnostic, name: &str, candidates: &[&str]| match did_you_mean(
            &name.to_ascii_lowercase(),
            candidates,
        ) {
            Some(other) => d.with_help(Help::text(format!("did you mean `{other}`?"))),
            None => d,
        };
        match error.kind {
            E::Level {
                name,
                form,
                missing,
            } => self.above(&name, &form, missing, span),
            E::UnknownMnemonic { name, candidates } => {
                let d = diag(
                    Code::EN0902,
                    format!("unknown instruction `{name}`"),
                    "not one that an `asm` can have".to_owned(),
                );
                similar(d, &name, &candidates)
            }
            E::UnknownRegister { name, candidates } => {
                let d = diag(
                    Code::EN0904,
                    format!("unknown register `{name}`"),
                    format!("no such register in {mode}-bit code"),
                );
                similar(d, &name, &candidates)
            }
            E::RegisterMode { name } => only_in_64(&name, span, mode),
            E::Vector { name } => diag(
                Code::EN0916,
                format!("`{name}` is an MMX, 3DNow! or packed SSE instruction"),
                "an `asm` can have the scalar SSE ones alone".to_owned(),
            )
            .note("no compiled code changes a vector register, so nothing would save one"),
            E::Syntax(why) => operands("this instruction can't be read".to_owned(), why),
            E::InstructionMode { name } => operands(
                format!("`{name}` does not exist in {mode}-bit code"),
                "not an instruction of this mode",
            ),
            E::Operands { name } => operands(
                format!("`{name}` does not take these operands"),
                "no form of the instruction has them",
            ),
            E::MemorySize { name } => operands(
                format!("`{name}` needs the size of what it changes in memory"),
                "the address alone does not say it",
            )
            .with_help(Help::text(
                "write the size before the address: `dword ptr [eax]`",
            )),
            E::Prefix { name } => operands(
                format!("`{name}` can't have this prefix"),
                "`lock` is for a change of memory, `rep` for a string instruction",
            ),
            E::X87 { name } => operands(
                format!("`{name}` is for the compiler's own code"),
                "an `asm` can only ask whether there is an x87",
            ),
            E::Cmpxchg8bRegister => operands(
                "`cmpxchg8b` takes memory, never a register".to_owned(),
                "with `lock` before it, this stops a Pentium",
            ),
            E::Data { name } => operands(
                format!("`{name}` needs a `@naked` function"),
                "only a body that is all `asm` may hold data",
            ),
            E::Symbol { name } => operands(
                format!("`{name}` is no register, and no label of this `asm`"),
                "an `asm` can't name anything outside it",
            )
            .with_help(Help::text(format!(
                "give it the address in a register: `{{ in: {{ {}: p }} }}`",
                Reg::Ax
                    .name(self.spec.code_mode)
                    .expect("a register of every mode"),
            ))),
            E::LabelAddress { name } => operands(
                format!("the address of the label `{name}` can't be taken"),
                "a label is for a jump or a `call`",
            ),
            E::DuplicateLabel { name } => operands(
                format!("the label `{name}` is there twice"),
                "an `asm` has one label of a name",
            ),
            E::TooFar => operands(
                "the label is too far for this jump".to_owned(),
                "it goes 128 bytes back and 127 on",
            ),
            E::Times(count) => operands(
                format!("`times` can't repeat {count} times"),
                "this is what its count comes to",
            ),
        }
    }

    /// EN0901 (G15).
    fn above(&self, name: &str, form: &str, missing: FeatureSet, span: Span) -> Diagnostic {
        let feature = missing.iter().next().expect("a feature the level lacks");
        let (wanted, level) = (feature.name(), self.spec.cpu);
        let mut diag = Diagnostic::new(
            Code::EN0901,
            format!(
                "`{name}` needs CPU feature `{wanted}`, which target level `{}` does not have",
                level.name()
            ),
            span,
            self.lowest_label(form, feature),
        )
        .note(format!(
            "`{}` output must run on every listed CPU, and {} does not decode this instruction.",
            level.name(),
            an_example(level),
        ));
        // Nobody can edit a module that has no source here.
        let map = self.tcx.map();
        let editable = map.file_of(span.lo).origin != FileOrigin::Stored;
        let mut helps = Vec::new();
        if let Some(own) = in_core(name).filter(|_| editable) {
            helps.push(own.to_owned());
        }
        if let Some(lowest) = CpuLevel::lowest_with(feature, self.spec.arch) {
            let text = format!("build for a higher level: `--cpu={}`", lowest.name());
            helps.push(text);
        }
        if feature.queryable() && editable {
            helps.push(format!(
                "mark a separate function `@requires(\"{wanted}\")` and guard the call with \
                 `cpu.has(\"{wanted}\")`"
            ));
        }
        for (n, help) in helps.into_iter().enumerate() {
            let or = if n == 0 { "" } else { "or " };
            diag = diag.with_help(Help::text(format!("{or}{help}")));
        }
        diag
    }
}

fn only_in_64(name: &str, span: Span, mode: u32) -> Diagnostic {
    let mut diag = Diagnostic::new(
        Code::EN0917,
        format!("`{name}` is a register of 64-bit code"),
        span,
        format!("this is {mode}-bit code"),
    );
    if let Some(Phys::G(r, _)) = Phys::parse(&name.to_ascii_lowercase())
        && r.number() < 8
        && let half = Phys::G(r, Width::D)
    {
        diag = diag.with_help(Help::text(format!("its low half is `{}`", half.name())));
    }
    diag
}

fn is_atomic64(tcx: &Tcx, t: Ty) -> bool {
    let TyKind::Adt(adt, _) = tcx.kind(t) else {
        return false;
    };
    let adt = tcx.adt(adt);
    adt.name.as_str() == "Atomic64"
        && tcx.module(tcx.def(adt.def).module).path.as_str() == "core/atomic"
}
