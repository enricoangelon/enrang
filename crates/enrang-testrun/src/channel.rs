//! What a test told its runner (TESTING 5; the frames are `enrang_mono::frame`'s):
//! that it ended, a failure, or a value a matcher showed.

use enrang_mono::{Shown, frame};
use enrang_vm::arith::float_text;
use enrang_vm::code::Num;

use crate::value::Value;

/// A frame's length when the message may go on in the next one.
const FULL: usize = 256;
/// The bytes before a payload's own: the magic, the kind, the length, the byte the
/// kind gives a meaning, and the site.
const HEAD: usize = 13;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    Done,
    /// There is no such case in a `test.each`: it has so many.
    NoCase(usize),
    Fail {
        code: u8,
        site: usize,
        text: String,
    },
    Value {
        role: u8,
        site: usize,
        value: Value,
    },
}

/// The messages of a run. A frame out of step is a bug of the compiler's.
pub fn messages(frames: &[Vec<u8>], shown: &[Shown]) -> Result<Vec<Message>, String> {
    let mut reader = Reader {
        frames,
        shown,
        frame: 0,
        at: HEAD,
    };
    let mut out = Vec::new();
    while let Some(f) = frames.get(reader.frame) {
        let whole = f.len() >= HEAD && f[..3] == frame::MAGIC;
        if !whole || number(&f[4..8]) as usize != f.len() - 8 {
            return Err("a test's frame is out of step".to_owned());
        }
        reader.at = HEAD;
        let (what, site) = (f[8], number(&f[9..13]) as usize);
        out.push(match f[3] {
            frame::ENDED if what == frame::NO_CASE => Message::NoCase(site),
            frame::ENDED => Message::Done,
            frame::FAIL => Message::Fail {
                code: what,
                site,
                text: reader.rest(),
            },
            frame::VALUE => Message::Value {
                role: what,
                site,
                value: reader.value()?.ok_or("a test's value ends early")?,
            },
            kind => return Err(format!("a test's frame of kind {kind}")),
        });
        reader.frame += 1;
    }
    Ok(out)
}

fn number(bytes: &[u8]) -> u64 {
    (bytes.iter().rev()).fold(0, |n, &b| n << 8 | u64::from(b))
}

struct Reader<'a> {
    frames: &'a [Vec<u8>],
    shown: &'a [Shown],
    frame: usize,
    at: usize,
}

impl Reader<'_> {
    /// Goes on in the next frame when this one is full and that one starts alike.
    fn goes_on(&mut self) -> bool {
        let this = &self.frames[self.frame];
        let next = self.frames.get(self.frame + 1);
        let same =
            |n: &Vec<u8>| n.len() >= HEAD && n[..4] == this[..4] && n[8..HEAD] == this[8..HEAD];
        let on = this.len() == FULL && next.is_some_and(same);
        if on {
            self.frame += 1;
            self.at = HEAD;
        }
        on
    }

    fn take(&mut self, mut n: usize) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        while n > 0 {
            let left = &self.frames[self.frame][self.at..];
            let part = n.min(left.len());
            out.extend_from_slice(&left[..part]);
            self.at += part;
            n -= part;
            if n > 0 && !self.goes_on() {
                return Err("a test's message ends early".to_owned());
            }
        }
        Ok(out)
    }

    /// The text that fills the rest of the message.
    fn rest(&mut self) -> String {
        let mut out = Vec::new();
        loop {
            out.extend_from_slice(&self.frames[self.frame][self.at..]);
            if !self.goes_on() {
                return String::from_utf8_lossy(&out).into_owned();
            }
        }
    }

    fn word(&mut self) -> Result<usize, String> {
        Ok(number(&self.take(4)?) as usize)
    }

    fn text(&mut self, n: usize) -> Result<String, String> {
        Ok(String::from_utf8_lossy(&self.take(n)?).into_owned())
    }

    /// The next record, or `None` where the one around it ends.
    fn value(&mut self) -> Result<Option<Value>, String> {
        let tag = self.take(1)?[0];
        Ok(Some(match tag {
            frame::BOOL | frame::INT | frame::FLOAT | frame::ADDRESS => {
                let info = self.take(1)?[0];
                let size = usize::from(info >> 1);
                scalar(tag, info & 1 == 1, number(&self.take(size)?), size)
            }
            frame::TEXT => {
                let n = self.word()?;
                Value::Text(self.text(n)?)
            }
            frame::PRINTED => {
                let mut out = Vec::new();
                loop {
                    match self.word()? {
                        0 => break,
                        n => out.extend(self.take(n)?),
                    }
                }
                Value::Printed(String::from_utf8_lossy(&out).into_owned())
            }
            frame::OBJECT | frame::CASE | frame::LIST => {
                let (id, n) = (self.word()?, self.word()?);
                let mut parts = Vec::new();
                while let Some(part) = self.value()? {
                    parts.push(part);
                }
                self.named(tag, id, n, parts)?
            }
            frame::NULL => Value::Null,
            frame::NOTHING => Value::Nothing,
            frame::END => return Ok(None),
            _ => return Err(format!("a test's record of tag {tag}")),
        }))
    }

    /// The parts of an object, a case or a list, with the names its row gives them.
    fn named(&self, tag: u8, id: usize, n: usize, parts: Vec<Value>) -> Result<Value, String> {
        if tag == frame::LIST {
            return Ok(Value::List(parts));
        }
        let row = self.shown.get(id).ok_or("a test's value of no type")?;
        let (name, names) = match tag {
            frame::CASE => {
                let (case, names) = row.cases.get(n).ok_or("a test's value of no case")?;
                let name = match row.name.as_str() {
                    "" => case.clone(),
                    name => format!("{name}.{case}"),
                };
                (name, names)
            }
            _ => (row.name.clone(), &row.fields),
        };
        let fields = names.iter().cloned().zip(parts);
        // A field of type `void` is never printed (SPEC 4.4).
        let fields = fields.filter(|f| f.1 != Value::Nothing).collect();
        Ok(Value::Object { name, fields })
    }
}

fn scalar(tag: u8, signed: bool, bits: u64, size: usize) -> Value {
    match tag {
        frame::BOOL => Value::Plain((bits != 0).to_string()),
        frame::INT if signed => {
            let unused = 64 - 8 * size as u32;
            Value::Plain((((bits << unused) as i64) >> unused).to_string())
        }
        frame::INT => Value::Plain(bits.to_string()),
        frame::FLOAT => {
            let num = if size == 4 { Num::F32 } else { Num::F64 };
            Value::Float {
                text: float_text(bits, num),
                bits,
                size,
            }
        }
        _ => Value::Plain(format!("{bits:#x}")),
    }
}
