//! Values: lists of byte strings.

use alloc::vec::Vec;

use crate::{Error, rune};

/// What separates the elements of a list in the environment.
const SEPARATOR: u8 = 1;

/// A string on the way to being an argument: bytes, and for each whether it stands for
/// itself.  One that doesn't came from an unquoted word, and is a pattern character if
/// it is one of `*?[`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Text {
    bytes: Vec<u8>,
    is_quoted: Vec<bool>,
}

impl Text {
    pub fn new(bytes: &[u8], is_quoted: bool) -> Result<Text, Error> {
        let mut text = Text::default();
        text.reserve(bytes.len())?;
        text.bytes.extend_from_slice(bytes);
        text.is_quoted.resize(bytes.len(), is_quoted);
        Ok(text)
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// For each byte, whether it stands for itself.
    pub fn marks(&self) -> &[bool] {
        &self.is_quoted
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Whether there is a pattern character.
    pub fn is_pattern(&self) -> bool {
        self.bytes
            .iter()
            .zip(&self.is_quoted)
            .any(|(byte, is_quoted)| !is_quoted && b"*?[".contains(byte))
    }

    fn joined(&self, other: &Text) -> Result<Text, Error> {
        let mut text = Text::default();
        text.reserve(self.bytes.len() + other.bytes.len())?;
        for part in [self, other] {
            text.bytes.extend_from_slice(&part.bytes);
            text.is_quoted.extend_from_slice(&part.is_quoted);
        }
        Ok(text)
    }

    fn reserve(&mut self, len: usize) -> Result<(), Error> {
        self.bytes.try_reserve_exact(len)?;
        Ok(self.is_quoted.try_reserve_exact(len)?)
    }
}

/// `left^right`: join the elements in pairs, or the only one of a side to each of the
/// other.
pub fn concatenate(left: &[Text], right: &[Text]) -> Result<Vec<Text>, Error> {
    match (left, right) {
        _ if left.len() == right.len() => {
            left.iter().zip(right).map(|(left, right)| left.joined(right)).collect()
        }
        ([left], [_, ..]) => right.iter().map(|right| left.joined(right)).collect(),
        ([_, ..], [right]) => left.iter().map(|left| left.joined(right)).collect(),
        _ => Err(Error::new("mismatched list lengths in concatenation")),
    }
}

/// The elements of `values` that `subscripts` ask for: `n`, `m-n` or `m-`, counted from
/// 1.  What isn't there, or isn't a subscript, gives none.
pub fn select<'a>(
    values: &'a [Vec<u8>],
    subscripts: impl IntoIterator<Item = &'a [u8]>,
) -> impl Iterator<Item = &'a Vec<u8>> {
    subscripts.into_iter().flat_map(|subscript| {
        let (first, last) = range(subscript).unwrap_or((1, 0));
        let start = first.max(1) - 1;
        values.iter().take(last).skip(start)
    })
}

/// The first and the last index that a subscript asks for.
fn range(subscript: &[u8]) -> Option<(usize, usize)> {
    match subscript.iter().position(|&byte| byte == b'-') {
        None => number(subscript).map(|number| (number, number)),
        Some(at) => {
            let last = &subscript[at + 1..];
            let last = if last.is_empty() { usize::MAX } else { number(last)? };
            Some((number(&subscript[..at])?, last))
        }
    }
}

/// The number that `digits` say, if they are nothing else.  One too large to say is
/// larger than any index.
pub fn number(digits: &[u8]) -> Option<usize> {
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    Some(digits.iter().fold(0usize, |number, digit| {
        number.saturating_mul(10).saturating_add(usize::from(digit - b'0'))
    }))
}

/// `values` as one string with blanks between them.
pub fn join(values: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
    separated(values, b' ')
}

fn separated(values: &[Vec<u8>], separator: u8) -> Result<Vec<u8>, Error> {
    let mut joined = Vec::new();
    joined.try_reserve_exact(values.iter().map(|value| value.len() + 1).sum())?;
    for (index, value) in values.iter().enumerate() {
        if index > 0 {
            joined.push(separator);
        }
        joined.extend_from_slice(value);
    }
    Ok(joined)
}

/// The runs of characters of `output` that aren't in `separators`.  With no separators
/// that is all of it, even when it is empty.
pub fn split<'a>(output: &'a [u8], separators: &[u8]) -> Vec<&'a [u8]> {
    if separators.is_empty() {
        return Vec::from([output]);
    }
    let mut fields = Vec::new();
    let mut start = None;
    for (at, character) in rune::characters(output) {
        if rune::characters(separators).any(|(_, separator)| separator == character) {
            fields.extend(start.take().map(|start| &output[start..at]));
        } else {
            start.get_or_insert(at);
        }
    }
    fields.extend(start.map(|start| &output[start..]));
    fields
}

/// The value of a variable in the environment, or `None` for the empty list, which has
/// no entry there.  An entry with nothing in it is a list of one empty string.
pub fn encode(values: &[Vec<u8>]) -> Result<Option<Vec<u8>>, Error> {
    if values.is_empty() { Ok(None) } else { separated(values, SEPARATOR).map(Some) }
}

/// The list that an entry of the environment holds.  An element that had a ctrl-a in it
/// comes back as several.
pub fn decode(entry: &[u8]) -> Vec<Vec<u8>> {
    entry.split(|&byte| byte == SEPARATOR).map(<[u8]>::to_vec).collect()
}
