//! A message, and its packed form.

use alloc::vec::Vec;

use crate::attributes::{Attributes, check};
use crate::{ERR_LONG, ERR_MORE, ERR_NEWLINE, ERR_NUMBER, ERR_UNFINISHED, ERR_ZERO, add, copy};

/// The most bytes of a packed message.
pub const MESSAGE_MAX: usize = 64 << 10;

/// The most bytes of the six lines.  A program of Plan 9 reads no more at once, and wants all six
/// in its first read.
const HEADER_MAX: usize = 8 << 10;

/// The lines before the data.
const LINES: usize = 6;

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Message {
    /// Who sends it.
    pub src: Vec<u8>,
    /// The port that it goes to, or nothing if that is left to the rules.
    pub dst: Vec<u8>,
    /// The directory that names in it are from.
    pub wdir: Vec<u8>,
    /// What the data is, which is `text` for all that there is today.
    pub kind: Vec<u8>,
    pub attributes: Attributes,
    pub data: Vec<u8>,
}

impl Message {
    /// The message in its packed form.
    pub fn pack(&self) -> Result<Vec<u8>, &'static str> {
        let mut packed = Vec::new();
        for field in [&self.src, &self.dst, &self.wdir, &self.kind] {
            check(field)?;
            add(&mut packed, field)?;
            add(&mut packed, b"\n")?;
        }
        self.attributes.write(&mut packed)?;
        add(&mut packed, b"\n")?;
        let mut digits = [0; 20];
        add(&mut packed, decimal(self.data.len(), &mut digits))?;
        add(&mut packed, b"\n")?;
        if packed.len() > HEADER_MAX || packed.len() + self.data.len() > MESSAGE_MAX {
            return Err(ERR_LONG);
        }
        if self.data.contains(&0) {
            return Err(ERR_ZERO);
        }
        add(&mut packed, &self.data)?;
        Ok(packed)
    }

    /// Fail if the six lines are too long, whatever they gain by quotes.
    pub(crate) fn check_header(&self) -> Result<(), &'static str> {
        let fields = [&self.src, &self.dst, &self.wdir, &self.kind].map(|field| field.len());
        let pair = |(name, value): (&[u8], &[u8])| name.len() + value.len() + 2;
        let len = fields.iter().sum::<usize>() + self.attributes.iter().map(pair).sum::<usize>();
        if len > HEADER_MAX { Err(ERR_LONG) } else { Ok(()) }
    }

    pub(crate) fn try_clone(&self) -> Result<Message, &'static str> {
        Ok(Message {
            src: copy(&self.src)?,
            dst: copy(&self.dst)?,
            wdir: copy(&self.wdir)?,
            kind: copy(&self.kind)?,
            attributes: self.attributes.try_clone()?,
            data: copy(&self.data)?,
        })
    }

    /// The message whose packed form is `packed`.
    pub fn unpack(packed: &[u8]) -> Result<Message, &'static str> {
        Reader::default().read(packed)?.ok_or(ERR_UNFINISHED)
    }
}

/// `number` in digits, at the end of `to`.
fn decimal(mut number: usize, to: &mut [u8; 20]) -> &[u8] {
    let mut at = to.len();
    loop {
        at -= 1;
        to[at] = b'0' + (number % 10) as u8;
        number /= 10;
        if number == 0 {
            return &to[at..];
        }
    }
}

/// Puts a message together that comes in pieces.
#[derive(Default)]
pub struct Reader {
    packed: Vec<u8>,
    /// How many of the lines have come, and where the next begins.
    lines: usize,
    start: usize,
    /// The bytes of the whole message, once that is known.
    len: Option<usize>,
}

impl Reader {
    /// Whether nothing of a message has come yet.
    pub fn is_empty(&self) -> bool {
        self.packed.is_empty()
    }

    /// Take the next `bytes` of a message, and return it if it is whole.  They must not go on into
    /// the next one, as the files of the plumber keep messages apart.  After a message and after an
    /// error another can begin.
    pub fn read(&mut self, bytes: &[u8]) -> Result<Option<Message>, &'static str> {
        let result = self.take(bytes);
        if !matches!(result, Ok(None)) {
            *self = Reader::default();
        }
        result
    }

    fn take(&mut self, bytes: &[u8]) -> Result<Option<Message>, &'static str> {
        if bytes.contains(&0) {
            return Err(ERR_ZERO);
        }
        let most = self.len.unwrap_or(MESSAGE_MAX);
        if self.packed.len() + bytes.len() > most {
            return Err(if self.len.is_some() { ERR_MORE } else { ERR_LONG });
        }
        let mut at = self.packed.len();
        add(&mut self.packed, bytes)?;
        while self.lines < LINES {
            let Some(end) = self.packed[at..].iter().position(|&byte| byte == b'\n') else {
                let is_long = self.packed.len() > HEADER_MAX;
                return if is_long { Err(ERR_LONG) } else { Ok(None) };
            };
            let end = at + end;
            self.lines += 1;
            if self.lines == LINES {
                let len = number(&self.packed[self.start..end])?;
                let len = (end + 1).checked_add(len).ok_or(ERR_LONG)?;
                if end >= HEADER_MAX || len > MESSAGE_MAX {
                    return Err(ERR_LONG);
                }
                self.len = Some(len);
            }
            self.start = end + 1;
            at = end + 1;
        }
        let len = self.len.ok_or(ERR_NUMBER)?;
        if self.packed.len() > len {
            return Err(ERR_MORE);
        }
        if self.packed.len() < len { Ok(None) } else { self.whole().map(Some) }
    }

    /// The message, all of which is there.
    fn whole(&self) -> Result<Message, &'static str> {
        let mut lines = self.packed[..self.start].split(|&byte| byte == b'\n');
        let mut line = || lines.next().ok_or(ERR_NEWLINE);
        Ok(Message {
            src: copy(line()?)?,
            dst: copy(line()?)?,
            wdir: copy(line()?)?,
            kind: copy(line()?)?,
            attributes: Attributes::parse(line()?)?,
            data: copy(&self.packed[self.start..])?,
        })
    }
}

/// The number that `digits` say.
fn number(digits: &[u8]) -> Result<usize, &'static str> {
    let is_plain = digits.iter().all(u8::is_ascii_digit);
    if !is_plain || digits.is_empty() || digits.len() > 1 && digits[0] == b'0' {
        return Err(ERR_NUMBER);
    }
    let text = core::str::from_utf8(digits).map_err(|_| ERR_NUMBER)?;
    text.parse().map_err(|_| ERR_LONG)
}
