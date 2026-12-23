//! What each intrinsic does on the VM's one thread (D:104; M4 plan c.4).

use enrang_hir::AluOp;

use crate::arith;
use crate::code::{Intr, Num, Tag, Ty};
use crate::faults::{Fault, FaultKind};
use crate::interp::{Machine, Stop, Value};
use crate::memory::{Access, Prov, Ptr, Val};
use crate::oracle::Extent;

type Run<T> = Result<T, Stop>;

fn invalid(what: &str) -> Stop {
    Stop::Fault(Fault::new(FaultKind::InvalidValue, what.to_owned()))
}

/// The arguments left to read.
struct Args(std::vec::IntoIter<Value>);

impl Args {
    fn next(&mut self) -> Run<Value> {
        let arg = self.0.next();
        arg.ok_or_else(|| Stop::Fault(Fault::internal("an intrinsic with too few arguments")))
    }

    fn val(&mut self) -> Run<Val> {
        match self.next()? {
            Value::Scalar(v) => Ok(v),
            _ => Err(Stop::Fault(Fault::internal(
                "an intrinsic given an aggregate",
            ))),
        }
    }

    fn ptr(&mut self) -> Run<Ptr> {
        Ok(self.val()?.ptr())
    }
}

impl Machine {
    fn load_value(&mut self, p: Ptr, ty: Ty, align: u64) -> Run<Value> {
        Ok(match ty {
            Ty::Scalar(num) => Value::Scalar(self.mem.load(p, num.size(), align)?),
            Ty::Bytes { size, .. } => Value::Blob(self.mem.read_blob(p, size, align)?),
        })
    }

    fn store_value(&mut self, p: Ptr, ty: Ty, align: u64, v: Value) -> Run<()> {
        match v {
            Value::Scalar(v) => self.mem.store(p, ty.size(), align, v)?,
            Value::Blob(b) => {
                self.mem.write_blob(p, &b, align)?;
                self.mem.recycle(b);
            }
            Value::Unit => {}
        }
        Ok(())
    }

    /// Replaces the scalar at `p` by `f` of it, and gives the old and new bits.
    fn update(&mut self, p: Ptr, num: Num, f: impl FnOnce(Val) -> Val) -> Run<(Val, Val)> {
        let size = num.size();
        let old = self.mem.load(p, size, size)?;
        let new = f(old);
        self.mem.store(p, size, size, new)?;
        Ok((old, new))
    }

    pub(crate) fn run_intrinsic(&mut self, op: &Intr, args: Vec<Value>) -> Run<Value> {
        let mut a = Args(args.into_iter());
        let flag = |b: bool| Value::Scalar(Val::int(u64::from(b)));
        Ok(match op {
            Intr::Load { ty, align } => {
                let p = a.ptr()?;
                self.load_value(p, *ty, *align)?
            }
            Intr::Store { ty, align, atomic } => {
                let p = a.ptr()?;
                let p = if *atomic { p.atomic() } else { p };
                let v = a.next()?;
                self.store_value(p, *ty, *align, v)?;
                Value::Unit
            }
            Intr::Exchange { ty } => {
                let p = a.ptr()?.atomic();
                let align = ty.size();
                let old = self.load_value(p, *ty, align)?;
                let v = a.next()?;
                self.store_value(p, *ty, align, v)?;
                old
            }
            Intr::Alu { op, num } => {
                let (p, by) = (a.ptr()?.atomic(), a.val()?.bits);
                self.update(p, *num, |v| {
                    let (x, y) = (i128::from(v.bits), i128::from(by));
                    let new = match op {
                        AluOp::Add => x + y,
                        AluOp::Sub => x - y,
                        AluOp::And => x & y,
                        AluOp::Or => x | y,
                        AluOp::Xor => x ^ y,
                    };
                    Val::int(arith::low(new, *num))
                })?;
                Value::Unit
            }
            Intr::IncDecTest { inc, num } => {
                let p = a.ptr()?.atomic();
                let by = if *inc { 1 } else { -1 };
                let new = self.update(p, *num, |v| {
                    Val::int(arith::low(i128::from(v.bits) + by, *num))
                })?;
                flag(new.1.bits == 0)
            }
            Intr::BitTest { set, num } => {
                let (p, bit) = (a.ptr()?.atomic(), a.val()?.bits);
                // The machine's own instruction takes the count modulo the width.
                let bit = 1u64 << (bit % (num.size() * 8));
                let (old, _) = self.update(p, *num, |v| {
                    Val::int(if *set { v.bits | bit } else { v.bits & !bit })
                })?;
                flag(old.bits & bit != 0)
            }
            Intr::CompareExchange { num } => {
                let (p, want, new) = (a.ptr()?.atomic(), a.val()?, a.val()?);
                let swap = |v: Val| if v.bits == want.bits { new } else { v };
                let (old, _) = self.update(p, *num, swap)?;
                Value::Scalar(old)
            }
            Intr::FetchAdd { num } => {
                let (p, by) = (a.ptr()?.atomic(), a.val()?.bits);
                let (old, _) = self.update(p, *num, |v| {
                    Val::int(arith::low(i128::from(v.bits) + i128::from(by), *num))
                })?;
                Value::Scalar(old)
            }
            Intr::Fence => Value::Unit,
            Intr::MulWide => {
                let v = a.val()?.bits * a.val()?.bits;
                self.pair(v & 0xFFFF_FFFF, v >> 32)
            }
            Intr::DivWide => {
                let (hi, lo, d) = (a.val()?.bits, a.val()?.bits, a.val()?.bits);
                if hi >= d {
                    return Err(invalid("a wide division whose quotient does not fit"));
                }
                let n = hi << 32 | lo;
                self.pair(n / d, n % d)
            }
            Intr::Copy {
                size,
                align,
                overlap,
            } => {
                let (d, s, n) = (a.ptr()?, a.ptr()?, a.val()?.bits);
                let bytes = n.checked_mul(*size);
                let bytes = bytes.ok_or_else(|| invalid("a copy of more bytes than exist"))?;
                self.check_range(d, bytes, *align, Access::Write)?;
                let apart = d.addr.abs_diff(s.addr) >= bytes;
                if !overlap && !apart && d.prov.alloc == s.prov.alloc {
                    return Err(invalid("overlapping ranges given to `mem.copy`"));
                }
                let blob = self.mem.read_blob(s, bytes, *align)?;
                self.mem.write_blob(d, &blob, *align)?;
                self.mem.recycle(blob);
                Value::Unit
            }
            Intr::Step { size } => {
                let (p, n) = (a.ptr()?, a.val()?.bits);
                // A negative count is sign-extended by the multiplication's wrap.
                let addr = p.addr.wrapping_add(n.wrapping_mul(*size));
                let mask = u64::MAX >> (64 - 8 * self.prog.ptr);
                Value::Scalar(Val::from(Ptr {
                    addr: addr & mask,
                    ..p
                }))
            }
            Intr::Set => {
                let (d, v, n) = (a.ptr()?, a.val()?.bits, a.val()?.bits);
                self.mem.fill(d, v as u8, n)?;
                Value::Unit
            }
            Intr::ToBits { num } => {
                let v = a.val()?.bits;
                let (nan, canon) = match num {
                    Num::F32 => (f32::from_bits(v as u32).is_nan(), 0x7FC0_0000),
                    _ => (f64::from_bits(v).is_nan(), 0x7FF8_0000_0000_0000),
                };
                Value::Scalar(Val::int(if nan { canon } else { v }))
            }
            Intr::FromBits => Value::Scalar(a.val()?),
            Intr::SliceFromRaw { size, align } => {
                let (p, n) = (a.ptr()?, a.val()?.bits);
                let num = Num::Int {
                    bits: self.prog.ptr as u8 * 8,
                    signed: true,
                };
                let count = arith::wide(n, num);
                if count < 0 {
                    return Err(invalid("a view of a negative length"));
                }
                if count > 0 && p.addr == 0 {
                    return Err(invalid("a view through a null pointer"));
                }
                if !p.addr.is_multiple_of(*align) {
                    let text = format!("a view at {:#x}, which needs {align}", p.addr);
                    return Err(Stop::Fault(Fault::new(FaultKind::Misaligned, text)));
                }
                let bytes = (count as u64).checked_mul(*size);
                let bytes = bytes.ok_or_else(|| invalid("a view of more bytes than exist"))?;
                self.check_range(p, bytes, *align, Access::Read)?;
                // Nothing here says whether the view is written through, so its first
                // write does.
                let p = match self.mem.borrows.on {
                    true => (self.mem).borrow(p, Extent::Bytes(bytes), 1, Tag::Reserved)?,
                    false => p,
                };
                let w = self.prog.ptr;
                let mut out = self.mem.blob(2 * w);
                self.mem.put(&mut out, 0, w, p.into());
                self.mem.put(&mut out, w, w, Val::int(n));
                Value::Blob(out)
            }
        })
    }

    /// `{ a, b }` of two `u32`s, in declaration order.
    fn pair(&mut self, a: u64, b: u64) -> Value {
        let mut out = self.mem.blob(8);
        for (i, bits) in [a, b].into_iter().enumerate() {
            let v = Val {
                bits,
                prov: Prov::NONE,
            };
            self.mem.put(&mut out, i as u64 * 4, 4, v);
        }
        Value::Blob(out)
    }
}
