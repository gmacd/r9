//! A crash as it is printed, with the names of its functions and the lines of its calls.

use core::fmt::{self, Write};

use crate::elf::CALL_LEN;
use crate::{Chain, Crash, Function, Line, Names};

/// The most bytes that are printed of a name.
const NAME_MAX: usize = 256;

/// Write `crash` to `out`: a line with the pid, the program and the reason, and one for each
/// function, the newest first, with how far into it the address is, and for a call its file and
/// line.
///
/// A return address is looked up as that of the call before it, since a call that never returns
/// can be the last instruction of its function.  The link register is shown as `perhaps`, unless
/// it is the first return address or 0, or leads into the function that crashed, as it does once
/// that has called something.  What a note interrupted comes after its handler.
///
/// `names` are those of the file that ran, or why there are none, and `follows_call` says
/// whether an address in that file comes after a call.  A return address that doesn't is none: it
/// is written as a number, as one without a name is, and a line says that the stack is damaged.
pub fn write_stack(
    out: &mut impl Write,
    crash: &Crash,
    names: Result<&Names, &str>,
    mut follows_call: impl FnMut(u64) -> bool,
) -> fmt::Result {
    writeln!(out, "{} {}: {}", crash.pid, Clean(crash.name), Clean(crash.why))?;
    let names = match names {
        Ok(names) => {
            let interrupted = crash.interrupted.iter().flat_map(Chain::returns);
            if !crash.own.returns().chain(interrupted).all(&mut follows_call) {
                writeln!(out, "    the stack is damaged: a return address follows no call")?;
            }
            Some(names)
        }
        Err(why) => {
            let path = Clean(crash.text.unwrap_or("its file"));
            writeln!(out, "    no names: {path}: {}", Clean(why))?;
            None
        }
    };
    let mut lines = Lines { out, names, follows_call };
    lines.chain(crash.own.pc, crash.own.lr, crash.own.returns())?;
    if let Some(chain) = &crash.interrupted {
        writeln!(lines.out, "  in a note handler, which interrupted")?;
        lines.chain(chain.pc, chain.lr, chain.returns())?;
    }
    Ok(())
}

/// Writes a line for each function of a stack, as [`write_stack`] says.
pub struct Lines<'a, W: ?Sized, F> {
    out: &'a mut W,
    names: Option<&'a Names<'a>>,
    follows_call: F,
}

impl<'a, W: Write + ?Sized, F: FnMut(u64) -> bool> Lines<'a, W, F> {
    /// Write to `out`, by `names` if there are any.  `follows_call` is as [`write_stack`] has it.
    pub fn new(out: &'a mut W, names: Option<&'a Names<'a>>, follows_call: F) -> Self {
        Lines { out, names, follows_call }
    }

    /// Where the lines go.
    pub fn out(&mut self) -> &mut W {
        self.out
    }

    /// Write the stack that leads to `pc`, where the link register was `lr`, by its return
    /// addresses, the newest first.
    pub fn chain(&mut self, pc: u64, lr: u64, returns: impl Iterator<Item = u64>) -> fmt::Result {
        self.line(pc, Some(pc), "", None)?;
        let mut returns = returns.peekable();
        let is_told = returns.peek() == Some(&lr) || self.is_in_one(pc, lr);
        if lr != 0 && !is_told {
            self.returned_to(lr, " perhaps")?;
        }
        self.returns(returns)
    }

    /// Write the lines of return addresses alone.
    pub fn returns(&mut self, mut returns: impl Iterator<Item = u64>) -> fmt::Result {
        returns.try_for_each(|address| self.returned_to(address, ""))
    }

    /// Whether the link register leads into the function that the pc is in.
    fn is_in_one(&self, pc: u64, lr: u64) -> bool {
        let find = |address| self.names?.find(address);
        let caller = lr.checked_sub(CALL_LEN).and_then(find);
        caller.is_some() && caller == find(pc)
    }

    /// Write the line of a return address.
    fn returned_to(&mut self, address: u64, note: &str) -> fmt::Result {
        let call = address.checked_sub(CALL_LEN).filter(|_| (self.follows_call)(address));
        let place = call.and_then(|call| self.names?.line(call));
        self.line(address, call, note, place)
    }

    /// Write the line of `address`, by the name of the function that has `known`, with `place`.
    fn line(
        &mut self,
        address: u64,
        known: Option<u64>,
        note: &str,
        place: Option<Line>,
    ) -> fmt::Result {
        let function = known.and_then(|known| self.names?.find(known));
        write!(self.out, "    {}{note}", Place { address, function })?;
        if let Some(Line { file, line }) = place {
            write!(self.out, " {}:{line}", Cut(file))?;
        }
        writeln!(self.out)
    }
}

/// An address, written as the name of its function and how far into that it is, if that is known.
pub(crate) struct Place<'a> {
    address: u64,
    function: Option<Function<'a>>,
}

impl<'a> Place<'a> {
    pub(crate) fn new(names: Option<&Names<'a>>, address: u64) -> Self {
        Place { address, function: names.and_then(|names| names.find(address)) }
    }
}

impl fmt::Display for Place<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(function) = self.function else { return write!(f, "{:#x}", self.address) };
        write!(f, "{}+{:#x}", Cut(function.name), self.address - function.start)
    }
}

/// A name or a path from a table, of which at most [`NAME_MAX`] bytes are written.
struct Cut<'a>(&'a str);

impl fmt::Display for Cut<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = &self.0[..self.0.floor_char_boundary(NAME_MAX)];
        let cut = if text.len() < self.0.len() { "..." } else { "" };
        write!(f, "{}{cut}", Clean(text))
    }
}

/// A text without its control characters, each of which is written as `?`.
pub(crate) struct Clean<'a>(pub(crate) &'a str);

impl fmt::Display for Clean<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.chars().try_for_each(|c| f.write_char(if c.is_control() { '?' } else { c }))
    }
}

#[cfg(test)]
pub(crate) mod tests;
