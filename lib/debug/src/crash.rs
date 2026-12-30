//! The kernel's records of crashes, as `/proc/crash` shows them.

/// A program that a fault ended.  Its texts are the record's, and are cleaned only when they are
/// printed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Crash<'a> {
    pub pid: u64,
    pub name: &'a str,
    /// The status it ended with.
    pub why: &'a str,
    /// The path of its file, if an exec started it.
    pub text: Option<&'a str>,
    /// Where it was.
    pub own: Chain<'a>,
    /// If that was in a note handler, where the note interrupted it.
    pub interrupted: Option<Chain<'a>>,
}

/// A stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chain<'a> {
    pub pc: u64,
    /// The link register, which may have the caller's address, or an old one.
    pub lr: u64,
    /// The lines of the return addresses, which were all read once.
    returns: &'a str,
}

/// The records that `text` is made of, in its order.  One that is cut short or otherwise not as
/// the kernel writes it is `None`.
pub fn records(text: &str) -> impl Iterator<Item = Option<Crash<'_>>> {
    text.split_inclusive("\n\n").map(|record| Crash::parse(record.strip_suffix("\n\n")?))
}

impl<'a> Crash<'a> {
    /// The record that is all of `text`, without the empty line that ends it.
    fn parse(text: &'a str) -> Option<Self> {
        let (rest, interrupted) = match text.split_once("\nin note\n") {
            Some((rest, chain)) => (rest, Some(Chain::parse(chain)?)),
            None => (text, None),
        };
        let (first, rest) = rest.strip_prefix("crash ")?.split_once('\n')?;
        let (pid, name) = first.split_once(' ')?;
        let (why, rest) = rest.strip_prefix("why ")?.split_once('\n')?;
        let (text, rest) = match rest.strip_prefix("text ") {
            Some(rest) => rest.split_once('\n').map(|(text, rest)| (Some(text), rest))?,
            None => (None, rest),
        };
        Some(Crash {
            pid: pid.parse().ok()?,
            name,
            why,
            text,
            own: Chain::parse(rest)?,
            interrupted,
        })
    }
}

impl<'a> Chain<'a> {
    fn parse(text: &'a str) -> Option<Self> {
        let (pc, rest) = text.split_once('\n')?;
        let (lr, returns) = rest.split_once('\n').unwrap_or((rest, ""));
        let chain = Chain { pc: address("pc ", pc)?, lr: address("lr ", lr)?, returns };
        returns.lines().all(|line| address("at ", line).is_some()).then_some(chain)
    }

    /// The return addresses, the newest first.
    pub fn returns(&self) -> impl Iterator<Item = u64> + use<'a> {
        self.returns.lines().filter_map(|line| address("at ", line))
    }
}

/// The address in a `line` that starts with `word`.
fn address(word: &str, line: &str) -> Option<u64> {
    u64::from_str_radix(line.strip_prefix(word)?.strip_prefix("0x")?, 16).ok()
}

#[cfg(test)]
mod tests;
