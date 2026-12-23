//! The compiler's forms ([D30]; A:976-979; M4 plan b.6): `console.log`, `panic`,
//! templates, `+` and the ways into a `Failure`, each written out as calls of the
//! library where it stands. A printing form streams through a `Formatter` over a
//! buffer that stays in this frame.

use enrang_base::Idx;
use enrang_hir::{ConstValue, FnRef, LangItem, ParamEnv, Ty, TyKind, VariantIdx, VariantValue};
use enrang_mir::{
    AggregateKind, BlockId, ConstKind, FormCall, Local, Operand, Place, Rvalue, TerminatorKind,
};

use crate::emit::Emit;
use crate::worklist::{Mono, Res, internal};

impl Mono<'_> {
    /// Expands `form` at the end of the block, which goes on to `next`.
    pub fn form(
        &mut self,
        e: &mut Emit,
        form: FormCall,
        parts: Option<Vec<u32>>,
        args: Vec<Operand>,
        dest: Place,
        next: Option<BlockId>,
    ) -> Res<()> {
        let parts = parts.unwrap_or_else(|| vec![1; args.len()]);
        match form {
            FormCall::Log | FormCall::Error => {
                let fd = if form == FormCall::Log { 1 } else { 2 };
                self.log(e, fd, &parts, args)?;
            }
            FormCall::WriteTo => {
                let (f, rest) = args.split_first().expect("a formatter");
                self.print_all(e, rest, f)?;
            }
            FormCall::Template | FormCall::ToString => {
                let text = self.build(e, &args)?;
                e.put(dest, Operand::Move(text.into()));
            }
            FormCall::Concat => {
                let made = self.call_lang(e, LangItem::StrConcat, None, &[], args)?;
                e.put(dest, Operand::Move(made.into()));
            }
            FormCall::Append => {
                self.call_lang(e, LangItem::StrAppend, None, &[], args)?;
            }
            FormCall::Panic => return self.panic(e, "", &args),
            FormCall::Unreachable => return self.panic(e, "unreachable code reached", &[]),
            FormCall::Assert => {
                let (cond, message) = args.split_first().expect("a condition");
                let cond = self.pointee(e, cond)?;
                let held = e.hold(self.tcx.common().bool, Rvalue::Use(Operand::Copy(cond)));
                let failed = e.when(held);
                self.to(e, next)?;
                e.go(failed);
                let before = match message.is_empty() {
                    true => "assertion failed",
                    false => "assertion failed: ",
                };
                return self.panic(e, before, message);
            }
            FormCall::FailureText => {
                let text = match &args[0] {
                    Operand::Const(c) => match c.kind {
                        ConstKind::Value(ConstValue::Str(id)) => {
                            Operand::constant(ConstValue::Str(id), self.tcx.common().str)
                        }
                        _ => return internal("a failure's text that is no text"),
                    },
                    _ => return internal("a failure's text that is no text"),
                };
                self.failure(e, text, dest)?;
            }
            FormCall::FailureMove => {
                self.failure(e, args.into_iter().next().expect("a text"), dest)?;
            }
            FormCall::FailureCopy => {
                let clone = self.any_method(self.tcx.common().str, "clone");
                let Some(clone) = clone else {
                    return internal("the library has no `string.clone`");
                };
                let text = self.call(e, clone, args)?;
                self.failure(e, Operand::Move(text.into()), dest)?;
            }
            FormCall::IntoFailure => {
                self.into_failure(e, args.into_iter().next().expect("an error"), dest)?;
            }
            FormCall::Expect { matcher, negated } => {
                return self.expect(e, (matcher, negated), &args, next);
            }
        }
        self.to(e, next)
    }

    /// Ends the block going to `next`.
    pub fn to(&mut self, e: &mut Emit, next: Option<BlockId>) -> Res<()> {
        match next {
            Some(b) => e.end(TerminatorKind::Goto(b)),
            None => return internal("a call that returns has nowhere to go"),
        }
        Ok(())
    }

    /// Prints what each operand, a reference, points at; a fixed text is written as
    /// it is.
    fn print_all(&mut self, e: &mut Emit, args: &[Operand], f: &Operand) -> Res<()> {
        for op in args {
            if let Operand::Const(c) = op
                && let ConstKind::Value(ConstValue::Str(id)) = c.kind
            {
                let text = self.tcx.str(id);
                self.write(e, f, &text)?;
                continue;
            }
            let ty = e.operand_ty(op);
            let TyKind::Ref(of) = self.tcx.kind(ty) else {
                // A plain value, as a constant argument is.
                let held = e.hold(ty, Rvalue::Use(op.clone()));
                self.print(e, ty, held.into(), f, false)?;
                continue;
            };
            let place = self.pointee(e, op)?;
            self.print(e, of, place, f, false)?;
        }
        Ok(())
    }

    /// One line to `fd`: the written arguments, `parts` operands each, with a space
    /// between.
    pub fn log(&mut self, e: &mut Emit, fd: i128, parts: &[u32], args: Vec<Operand>) -> Res<()> {
        let fd = e.int(fd, self.tcx.common().i32);
        let (console, f) = self.stream(e, LangItem::Console, vec![fd])?;
        let mut rest = &args[..];
        for (i, &n) in parts.iter().enumerate() {
            if i > 0 {
                self.write(e, &f, " ")?;
            }
            let (now, after) = rest.split_at(n as usize);
            self.print_all(e, now, &f)?;
            rest = after;
        }
        self.write(e, &f, "\n")?;
        let this = e.exclusive(console);
        self.call_lang(e, LangItem::Console, Some("end"), &[], vec![this])?;
        Ok(())
    }

    /// `begin(args)` of the buffer class `item`, and a formatter that writes to it.
    fn stream(
        &mut self,
        e: &mut Emit,
        item: LangItem,
        args: Vec<Operand>,
    ) -> Res<(Local, Operand)> {
        let buffer = self.call_lang(e, item, Some("begin"), &[], args)?;
        let this = e.exclusive(buffer);
        let f = self.call_lang(e, item, Some("formatter"), &[], vec![this])?;
        // One borrow, that each write reborrows.
        Ok((buffer, e.exclusive(f)))
    }

    /// A new `string` of what the operands print.
    fn build(&mut self, e: &mut Emit, args: &[Operand]) -> Res<Local> {
        let (buffer, f) = self.stream(e, LangItem::StringBuilder, vec![])?;
        self.print_all(e, args, &f)?;
        let made = Operand::Move(buffer.into());
        self.call_lang(e, LangItem::StringBuilder, Some("finish"), &[], vec![made])
    }

    /// Panics with `before` and what the operands print.
    fn panic(&mut self, e: &mut Emit, before: &str, args: &[Operand]) -> Res<()> {
        let (buffer, f) = self.stream(e, LangItem::PanicBuf, vec![])?;
        self.write(e, &f, before)?;
        self.print_all(e, args, &f)?;
        let this = e.exclusive(buffer);
        self.call_lang(e, LangItem::PanicBuf, Some("end"), &[], vec![this])?;
        // `end` never returns, so nothing follows.
        Ok(())
    }

    fn failure(&mut self, e: &mut Emit, text: Operand, dest: Place) -> Res<()> {
        let Some(adt) = self.tcx.lang_adt(LangItem::Failure) else {
            return internal("the library has no `Failure`");
        };
        let kind = AggregateKind::Adt {
            adt,
            variant: None,
            args: self.tcx.empty_list(),
        };
        e.set(dest, Rvalue::Aggregate(kind, vec![text]));
        Ok(())
    }

    /// An error made a `Failure` (A:944, S:1441): a case with no field to print
    /// takes its text as it is, with no allocation; any other what it prints.
    fn into_failure(&mut self, e: &mut Emit, error: Operand, dest: Place) -> Res<()> {
        let tcx = self.tcx;
        let ty = e.operand_ty(&error);
        let TyKind::Adt(adt, _) = tcx.kind(ty) else {
            return internal(format!("`{}` is no error", tcx.ty_string(ty)));
        };
        if tcx.is_lang_adt(adt, LangItem::Failure) {
            e.put(dest, error);
            return Ok(());
        }
        let held = e.hold(ty, Rvalue::Use(error));
        let def = tcx.adt(adt).as_enum();
        let Some(def) = def.filter(|_| self.any_method(ty, "fmt").is_none()) else {
            return self.printed_failure(e, ty, held, dest);
        };
        let mut done = Ok(());
        e.cases(held.into(), def.variants.len(), |e, v| {
            let case = &def.variants[v];
            let variant = VariantIdx::new(v);
            let bare = (0..case.fields.len()).all(|f| {
                let p = e.payload(held, variant, f);
                tcx.kind(e.ty(p)) == TyKind::Void
            });
            let text = match case.value {
                Some(VariantValue::Text(id)) => Some(id),
                _ if bare => Some(tcx.intern_str(&format!("{}.{}", tcx.adt(adt).name, case.name))),
                _ => None,
            };
            let one = match text {
                Some(id) => {
                    let text = Operand::constant(ConstValue::Str(id), tcx.common().str);
                    self.failure(e, text, dest)
                }
                None => self.printed_failure(e, ty, held, dest),
            };
            done = std::mem::replace(&mut done, Ok(())).and(one);
            true
        });
        done
    }

    fn printed_failure(&mut self, e: &mut Emit, ty: Ty, held: Local, dest: Place) -> Res<()> {
        let def = self.lang(LangItem::FailureFromDisplay)?;
        let args = self.tcx.intern_list(&[ty]);
        let this = e.shared(held);
        let made = self.call(e, FnRef { def, args }, vec![this])?;
        e.put(dest, Operand::Move(made.into()));
        if !self.tcx.is_copy(ty, &ParamEnv::empty()) {
            e.drop(held.into());
        }
        Ok(())
    }
}
