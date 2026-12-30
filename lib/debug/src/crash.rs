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
    /// Which file it ran, if the file's device can tell that.
    pub file: Option<Identity>,
    /// Where it was.
    pub own: Chain<'a>,
    /// If that was in a note handler, where the note interrupted it.
    pub interrupted: Option<Chain<'a>>,
}

/// Which file something is, and which of the contents that it had: each as in the file's stat.
/// Two that are equal stand for the same bytes, as far as the device or the server of the file
/// gives no number twice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    /// The letter of the kind of device, and the number of the device or of the mount.
    pub kind: u16,
    pub device: u32,
    /// The path and the version of the file's qid.
    pub path: u64,
    pub version: u32,
}

impl Identity {
    /// The four, as the kernel writes them.
    fn parse(text: &str) -> Option<Self> {
        let mut words = text.split(' ');
        let mut word = || words.next();
        let kind = u16::from(one_byte(word()?)?);
        let (device, path, version) = (word()?, address("", word()?)?, word()?);
        let identity =
            Identity { kind, device: device.parse().ok()?, path, version: version.parse().ok()? };
        words.next().is_none().then_some(identity)
    }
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
        let (text, rest) = optional("text ", rest)?;
        let (file, rest) = optional("file ", rest)?;
        let file = match file {
            Some(file) => Some(Identity::parse(file)?),
            None => None,
        };
        Some(Crash {
            pid: pid.parse().ok()?,
            name,
            why,
            text,
            file,
            own: Chain::parse(rest)?,
            interrupted,
        })
    }

    /// Whether the names of the file that is `there` now, where the crashed program's was, are
    /// those of that program, or why not.
    pub fn check_file(&self, there: Identity) -> Result<(), &'static str> {
        match self.file {
            Some(file) if file == there => Ok(()),
            Some(_) => Err("not the file that ran, or changed since"),
            None => Err("no telling whether it is the file that ran"),
        }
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

/// The byte that is all of `text`.
fn one_byte(text: &str) -> Option<u8> {
    match text.as_bytes() {
        [byte] => Some(*byte),
        _ => None,
    }
}

/// What follows `word` in the first line of `text`, if that starts with it, and the other lines.
fn optional<'a>(word: &str, text: &'a str) -> Option<(Option<&'a str>, &'a str)> {
    match text.strip_prefix(word) {
        Some(rest) => rest.split_once('\n').map(|(line, rest)| (Some(line), rest)),
        None => Some((None, text)),
    }
}

/// The address in a `line` that starts with `word`.
fn address(word: &str, line: &str) -> Option<u64> {
    u64::from_str_radix(line.strip_prefix(word)?.strip_prefix("0x")?, 16).ok()
}

#[cfg(test)]
mod tests;
