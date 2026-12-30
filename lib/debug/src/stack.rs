//! A crash as it is printed, with the names of its functions.

use core::fmt::{self, Write};

use crate::elf::CALL_LEN;
use crate::{Chain, Crash, Names};

/// The most bytes that are printed of a name.
const NAME_MAX: usize = 256;

/// Write `crash` to `out`: a line with the pid, the program and the reason, and one for each
/// function, the newest first, with how far into it the address is.
///
/// A return address is looked up as that of the call before it, since a call that never returns
/// can be the last instruction of its function.  The link register is shown as `perhaps`, unless
/// it is the first return address or 0.  What a note interrupted comes after its handler.
///
/// `names` are those of the program's file, or why there are none, and `follows_call` says
/// whether an address in that file comes after a call.  A return address that doesn't is no such
/// address there: it is written as a number, as one without a name is, and a line says that the
/// file is another one than ran, or the stack is damaged.
pub fn write_stack(
    out: &mut impl Write,
    crash: &Crash,
    names: Result<&Names, &str>,
    mut follows_call: impl FnMut(u64) -> bool,
) -> fmt::Result {
    writeln!(out, "{} {}: {}", crash.pid, Clean(crash.name), Clean(crash.why))?;
    let path = Clean(crash.text.unwrap_or("its file"));
    let names = match names {
        Ok(names) => {
            let interrupted = crash.interrupted.iter().flat_map(Chain::returns);
            if !crash.own.returns().chain(interrupted).all(&mut follows_call) {
                writeln!(
                    out,
                    "    names may be wrong: {path} has changed, or the stack is damaged"
                )?;
            }
            Some(names)
        }
        Err(why) => {
            writeln!(out, "    no names: {path}: {}", Clean(why))?;
            None
        }
    };
    let mut lines = Lines { out, names, follows_call };
    lines.chain(&crash.own)?;
    if let Some(chain) = &crash.interrupted {
        writeln!(lines.out, "  in a note handler, which interrupted")?;
        lines.chain(chain)?;
    }
    Ok(())
}

/// What the lines of the functions are made with.
struct Lines<'a, W, F> {
    out: &'a mut W,
    names: Option<&'a Names<'a>>,
    follows_call: F,
}

impl<W: Write, F: FnMut(u64) -> bool> Lines<'_, W, F> {
    fn chain(&mut self, chain: &Chain) -> fmt::Result {
        self.line(chain.pc, Some(chain.pc), "")?;
        if chain.lr != 0 && chain.returns().next() != Some(chain.lr) {
            self.returned_to(chain.lr, " perhaps")?;
        }
        chain.returns().try_for_each(|address| self.returned_to(address, ""))
    }

    /// Write the line of a return address.
    fn returned_to(&mut self, address: u64, note: &str) -> fmt::Result {
        let call = address.checked_sub(CALL_LEN).filter(|_| (self.follows_call)(address));
        self.line(address, call, note)
    }

    /// Write the line of `address`, by the name of the function that has `known`.
    fn line(&mut self, address: u64, known: Option<u64>, note: &str) -> fmt::Result {
        match known.and_then(|known| self.names?.find(known)) {
            Some(function) => {
                let name = &function.name[..function.name.floor_char_boundary(NAME_MAX)];
                let cut = if name.len() < function.name.len() { "..." } else { "" };
                let offset = address - function.start;
                writeln!(self.out, "    {}{cut}+{offset:#x}{note}", Clean(name))
            }
            None => writeln!(self.out, "    {address:#x}{note}"),
        }
    }
}

/// A text without its control characters, each of which is written as `?`.
struct Clean<'a>(&'a str);

impl fmt::Display for Clean<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.chars().try_for_each(|c| f.write_char(if c.is_control() { '?' } else { c }))
    }
}

#[cfg(test)]
mod tests;
