//! What is said of the data of a message, by names.

use alloc::vec::Vec;

use crate::{ERR_ATTRIBUTE, ERR_NEWLINE, ERR_TWICE, ERR_ZERO, add, copy, push};

/// The attributes of a message in their order, no two of one name.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Attributes(Vec<(Vec<u8>, Vec<u8>)>);

impl Attributes {
    /// Read `name=value` as often as it is there, with blanks between.  A value may be in quotes,
    /// all of it or in part, and a quote there is written twice.
    pub fn parse(text: &[u8]) -> Result<Attributes, &'static str> {
        let mut attributes = Attributes::default();
        let mut left = skip_blanks(text);
        while !left.is_empty() {
            let at = left.iter().position(|&byte| byte == b'=').ok_or(ERR_ATTRIBUTE)?;
            let (name, value) = (&left[..at], &left[at + 1..]);
            let (value, rest) = unquote(value)?;
            if attributes.get(name).is_some() {
                return Err(ERR_TWICE);
            }
            attributes.push(name, value)?;
            left = skip_blanks(rest);
        }
        Ok(attributes)
    }

    pub(crate) fn try_clone(&self) -> Result<Attributes, &'static str> {
        let mut attributes = Attributes::default();
        for (name, value) in &self.0 {
            let pair = (copy(name)?, copy(value)?);
            push(&mut attributes.0, pair)?;
        }
        Ok(attributes)
    }

    pub fn get(&self, name: &[u8]) -> Option<&[u8]> {
        let mut pairs = self.iter();
        pairs.find(|(known, _)| *known == name).map(|(_, value)| value)
    }

    /// Have `name` be `value`, in the place where it was or at the end.
    pub fn set(&mut self, name: &[u8], value: &[u8]) -> Result<(), &'static str> {
        let value = copy(value)?;
        match self.0.iter_mut().find(|(known, _)| known == name) {
            Some((_, old)) => {
                check(&value)?;
                *old = value;
                Ok(())
            }
            None => self.push(name, value),
        }
    }

    /// Take `name` away, and return whether it was there.
    pub fn remove(&mut self, name: &[u8]) -> bool {
        let len = self.0.len();
        self.0.retain(|(known, _)| known != name);
        self.0.len() < len
    }

    pub fn iter(&self) -> impl Iterator<Item = (&[u8], &[u8])> {
        self.0.iter().map(|(name, value)| (&name[..], &value[..]))
    }

    /// Add what [`parse`](Attributes::parse) reads as the same to `to`.
    pub fn write(&self, to: &mut Vec<u8>) -> Result<(), &'static str> {
        for (i, (name, value)) in self.iter().enumerate() {
            if i > 0 {
                add(to, b" ")?;
            }
            add(to, name)?;
            add(to, b"=")?;
            if !value.iter().any(|byte| b" \t'=".contains(byte)) {
                add(to, value)?;
                continue;
            }
            add(to, b"'")?;
            for part in value.split_inclusive(|&byte| byte == b'\'') {
                add(to, part)?;
                if part.ends_with(b"'") {
                    add(to, b"'")?;
                }
            }
            add(to, b"'")?;
        }
        Ok(())
    }

    fn push(&mut self, name: &[u8], value: Vec<u8>) -> Result<(), &'static str> {
        if name.is_empty() || name.iter().any(|byte| b" \t'=".contains(byte)) {
            return Err(ERR_ATTRIBUTE);
        }
        check(name)?;
        check(&value)?;
        let name = copy(name)?;
        push(&mut self.0, (name, value))
    }
}

/// Whether `bytes` can be in one line of a message.
pub(crate) fn check(bytes: &[u8]) -> Result<(), &'static str> {
    if bytes.contains(&0) {
        return Err(ERR_ZERO);
    }
    if bytes.contains(&b'\n') { Err(ERR_NEWLINE) } else { Ok(()) }
}

pub(crate) fn skip_blanks(text: &[u8]) -> &[u8] {
    &text[text.iter().take_while(|byte| b" \t".contains(byte)).count()..]
}

/// The value at the front of `text` without its quotes, and what is after it.
fn unquote(text: &[u8]) -> Result<(Vec<u8>, &[u8]), &'static str> {
    let mut value = Vec::new();
    let mut is_quoted = false;
    let mut at = 0;
    while let Some(&byte) = text.get(at) {
        match byte {
            b'\'' if is_quoted && text.get(at + 1) == Some(&b'\'') => {
                add(&mut value, b"'")?;
                at += 1;
            }
            b'\'' => is_quoted = !is_quoted,
            b' ' | b'\t' if !is_quoted => break,
            _ => add(&mut value, &[byte])?,
        }
        at += 1;
    }
    if is_quoted { Err(ERR_ATTRIBUTE) } else { Ok((value, &text[at..])) }
}
