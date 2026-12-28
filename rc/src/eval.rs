//! What words come to.

use alloc::vec::Vec;

use crate::{
    Directories, End, Error, HereDocument, List, Text, Word, pattern, scan,
    value::{concatenate, join, number, select, split},
};

/// What words need of the shell that runs them.
pub trait World: Directories {
    /// The value of a variable, which is empty if it was never assigned.  The name is
    /// never a number: `$1` is asked for as an element of `*`.  The world has to set `ifs`
    /// before it runs anything, as backquotes don't split while it is empty.
    fn variable(&self, name: &[u8]) -> &[Vec<u8>];

    /// Run `commands` and return all of their standard output.
    fn output(&mut self, commands: &List) -> Result<Vec<u8>, Error>;

    /// Start `commands` with a pipe at their `end`, and return the name of a file that
    /// is the other.
    fn pipe_name(&mut self, end: End, commands: &List) -> Result<Vec<u8>, Error>;
}

/// The arguments that `words` come to, with patterns replaced by the names they match.
pub fn arguments(words: &[Word], world: &mut dyn World) -> Result<Vec<Vec<u8>>, Error> {
    let mut arguments = Vec::new();
    for word in words {
        for text in evaluate(word, world)? {
            arguments.append(&mut pattern::expand(text, world)?);
        }
    }
    Ok(arguments)
}

/// The patterns that the words after `case`, or after the subject of `~`, come to.  They
/// are for [`Pattern::new`](crate::Pattern::new).
pub fn patterns(words: &[Word], world: &mut dyn World) -> Result<Vec<Text>, Error> {
    let mut patterns = Vec::new();
    for word in words {
        patterns.append(&mut evaluate(word, world)?);
    }
    Ok(patterns)
}

/// The input that a here document gives.  Unless its marker was quoted, `$name` is
/// replaced by the variable's elements with blanks between them, and a `^` after it is
/// dropped.  A `$` with no name after it is itself.
pub fn here_document(document: &HereDocument, world: &dyn World) -> Result<Vec<u8>, Error> {
    let mut rest = &document.body[..];
    let mut input = Vec::new();
    input.try_reserve(rest.len())?;
    while !document.is_quoted
        && let Some(at) = rest.iter().position(|&byte| byte == b'$')
    {
        let after = &rest[at + 1..];
        let len = after.iter().take_while(|&&byte| scan::is_name_byte(byte)).count();
        let (name, after) = after.split_at(len);
        if name.is_empty() {
            append(&mut input, &rest[..=at])?;
        } else {
            append(&mut input, &rest[..at])?;
            append(&mut input, &join(variable(name, world))?)?;
        }
        let is_caret = !name.is_empty() && after.starts_with(b"^");
        rest = &after[usize::from(is_caret)..];
    }
    append(&mut input, rest)?;
    Ok(input)
}

fn append(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    out.try_reserve(bytes.len())?;
    out.extend_from_slice(bytes);
    Ok(())
}

/// The value of a variable, or an element of `$*` if the name is a number.
fn variable<'a>(name: &[u8], world: &'a dyn World) -> &'a [Vec<u8>] {
    let Some(number) = number(name) else { return world.variable(name) };
    let index = number.wrapping_sub(1);
    world.variable(b"*").get(index).map_or(&[], core::slice::from_ref)
}

/// The name that the word after a `$` comes to.
fn name(word: &Word, world: &mut dyn World) -> Result<Vec<u8>, Error> {
    let mut names = evaluate(word, world)?;
    match (names.pop(), names.is_empty()) {
        (Some(name), true) => Ok(name.into_bytes()),
        _ => Err(Error::new("variable name not singleton")),
    }
}

/// The list that a word comes to, before patterns are looked at.
fn evaluate(word: &Word, world: &mut dyn World) -> Result<Vec<Text>, Error> {
    let quoted = |bytes: &[u8]| Text::new(bytes, true);
    match word {
        Word::Literal(literal) => Ok(Vec::from([Text::new(literal.bytes(), literal.is_quoted())?])),
        Word::Variable { name: word, subscripts } => {
            let name = name(word, world)?;
            let Some(subscripts) = subscripts else {
                return variable(&name, world).iter().map(|value| quoted(value)).collect();
            };
            let subscripts = patterns(subscripts, world)?;
            select(variable(&name, world), subscripts.iter().map(Text::bytes))
                .map(|value| quoted(value))
                .collect()
        }
        Word::Count(word) => {
            let name = name(word, world)?;
            let count = variable(&name, world).len();
            Ok(Vec::from([quoted(alloc::format!("{count}").as_bytes())?]))
        }
        Word::Joined(word) => {
            let name = name(word, world)?;
            Ok(Vec::from([quoted(&join(variable(&name, world))?)?]))
        }
        Word::Backquote(commands) => {
            let output = world.output(commands)?;
            let separators = world.variable(b"ifs").concat();
            split(&output, &separators).into_iter().map(quoted).collect()
        }
        Word::PipeName(end, commands) => {
            Ok(Vec::from([quoted(&world.pipe_name(*end, commands)?)?]))
        }
        Word::Concatenation(parts) => {
            let Some((first, rest)) = parts.split_first() else { return Ok(Vec::new()) };
            let mut joined = evaluate(first, world)?;
            for part in rest {
                joined = concatenate(&joined, &evaluate(part, world)?)?;
            }
            Ok(joined)
        }
        Word::List(words) => patterns(words, world),
    }
}
