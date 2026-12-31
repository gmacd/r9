//! A system call of a traced process as text.

use core::fmt::{self, Display, Formatter, Write as _};

use super::ERR;
use crate::proc::{Pid, Traced, read_memory, space_of};

/// The most bytes that are shown of a path, and of what is read or written.
const PATH_MAX: usize = 96;
const DATA_MAX: usize = 32;

/// What an argument is, or two of them.
#[derive(Clone, Copy)]
enum Arg {
    /// A number with a sign, such as a descriptor or an offset.
    Number,
    /// An address, or flags.
    Hex,
    /// The address of a path, and its length.
    Path,
    /// The address of what the call takes, and its length.
    Taken,
    /// The address of what the call gives, and the most that it may be.  Its result is the length.
    Given,
}

use Arg::*;

/// The names of the calls, by their numbers, and what their arguments are.
const CALLS: [(&str, &[Arg]); 34] = [
    ("exits", &[Path]),
    ("rfork", &[Hex]),
    ("await", &[Given]),
    ("brk", &[Hex]),
    ("sleep", &[Number]),
    ("nsec", &[]),
    ("open", &[Path, Hex]),
    ("close", &[Number]),
    ("pread", &[Number, Given, Number]),
    ("pwrite", &[Number, Taken, Number]),
    ("seek", &[Number, Number, Number]),
    ("errstr", &[Given]),
    ("stath", &[Path, Hex, Number]),
    ("fstat", &[Number, Hex, Number]),
    ("chdir", &[Path]),
    ("fd2path", &[Number, Given]),
    ("dup", &[Number, Number]),
    ("exec", &[Path, Hex, Number]),
    ("pipe", &[Hex]),
    ("bind", &[Path, Path, Hex]),
    ("unmount", &[Path, Path]),
    ("create", &[Path, Hex, Hex]),
    ("remove", &[Path]),
    ("mount", &[Number, Number, Path, Hex, Hex]),
    ("wstat", &[Path, Hex, Number]),
    ("fwstat", &[Number, Hex, Number]),
    ("notify", &[Hex]),
    ("noted", &[Number]),
    ("alarm", &[Number]),
    ("segattach", &[Number]),
    ("segdetach", &[Hex]),
    ("exitsall", &[Path]),
    ("waitword", &[Hex, Number, Number]),
    ("wakeword", &[Hex, Number]),
];

/// Shows a call in one line: the pid, the name of the process, with a dot for a blank, that of the
/// call, the address where the program goes on in hex, and the arguments.  Once the call has
/// returned `=` follows with the result, the error in quotes, which is empty when there is none,
/// and when it began and ended, in nanoseconds.  A path is in quotes, and so is what is read or
/// written, with its address before it and its length after it.  What the text leaves out is
/// `...`, and memory that can't be read is shown by its address alone.  The memory is that of the
/// process now.
pub(crate) struct CallText<'a>(pub(crate) &'a Traced);

impl Display for CallText<'_> {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let Traced { call, error, info } = self.0;
        let pid = info.pid;
        write!(f, "{pid} ")?;
        for char in info.name(usize::MAX).chars() {
            f.write_char(if char.is_whitespace() || char.is_control() { '.' } else { char })?;
        }
        f.write_str(" ")?;
        let known = usize::try_from(call.number).ok().and_then(|number| CALLS.get(number));
        let kinds = match known {
            Some((name, kinds)) => {
                write!(f, "{name} {:#x}", call.pc)?;
                *kinds
            }
            None => {
                write!(f, "{} {:#x}", call.number, call.pc)?;
                &[]
            }
        };
        let result = call.ended.map(|(result, _)| result).filter(|&result| result != ERR);
        let is_replaced = known.is_some_and(|(name, _)| *name == "exec") && result.is_some();
        let mut args = call.args.iter().copied();
        for kind in kinds {
            let at = args.next().unwrap_or(0);
            match kind {
                Number => write!(f, " {}", at as i64)?,
                Hex => write!(f, " {at:#x}")?,
                Path => {
                    let len = args.next().unwrap_or(0);
                    let is_shown = !is_replaced && show::<PATH_MAX>(f, pid, at, len)?;
                    if !is_shown {
                        write!(f, " {at:#x} {len}")?;
                    }
                }
                Taken | Given => {
                    let len = args.next().unwrap_or(0);
                    let there = if matches!(kind, Taken) { Some(len) } else { result };
                    write!(f, " {at:#x}")?;
                    if let Some(there) = there {
                        show::<DATA_MAX>(f, pid, at, there.min(len))?;
                    }
                    write!(f, " {len}")?;
                }
            }
        }
        if let Some((result, at)) = call.ended {
            write!(f, " = {} \"", result as i64)?;
            if result == ERR {
                quote(f, error.as_bytes())?;
            }
            write!(f, "\" {} {at}", call.started)?;
        }
        Ok(())
    }
}

/// Show the `len` bytes at `at` in the memory of the process `pid`, `MAX` at most, in quotes after
/// a blank, or return that they can't be read.
fn show<const MAX: usize>(
    f: &mut Formatter,
    pid: Pid,
    at: u64,
    len: u64,
) -> Result<bool, fmt::Error> {
    let mut bytes = [0; MAX];
    let most = usize::try_from(len).unwrap_or(MAX).min(MAX);
    let mut read = || read_memory(pid, space_of(pid)?, at as usize, &mut bytes[..most]);
    let read = match most {
        0 => 0,
        _ => match read() {
            Ok(read) => read,
            Err(_) => return Ok(false),
        },
    };
    f.write_str(" \"")?;
    quote(f, &bytes[..read])?;
    f.write_str(if (read as u64) < len { "\"..." } else { "\"" })?;
    Ok(true)
}

/// Show `bytes`, with a dot for each that is not a printable character of ASCII.
fn quote(f: &mut Formatter, bytes: &[u8]) -> fmt::Result {
    for &byte in bytes {
        match byte {
            b'\n' => f.write_str("\\n")?,
            b'\t' => f.write_str("\\t")?,
            b'"' | b'\\' => write!(f, "\\{}", byte as char)?,
            b' '..=b'~' => write!(f, "{}", byte as char)?,
            _ => f.write_str(".")?,
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dev::Text;
    use crate::proc::{Call, info, lock_for_test, reset_for_test, run_for_test, up};
    use std::string::ToString;

    /// The most bytes that a call takes as text, with a newline after it, as `ratrace` has it.
    const CALL_MAX: usize = 1024;

    /// The text of `call` of a process without memory.
    fn text(call: Call, error: &str) -> Text<CALL_MAX> {
        let info = info(up().expect("a process")).expect("it lives");
        let mut traced = Traced { call, error: Default::default(), info };
        traced.error.set(error);
        let text = CallText(&traced);
        assert!(text.to_string().len() < CALL_MAX);
        Text::format(format_args!("{text}"))
    }

    /// A call is its name with its arguments, and, when it is done, the result, the error and the
    /// times.  One that has no name is its number.
    #[test]
    fn a_call_is_one_line() {
        let _guard = lock_for_test();
        reset_for_test();
        run_for_test("cat");
        let pid = up().expect("a process");
        let mut call = Call::new(8, [3, 0x4000, 512, u64::MAX, 0, 0], 0x1234);
        assert_eq!(text(call, "").as_ref(), std::format!("{pid} cat pread 0x1234 3 0x4000 512 -1"));
        (call.started, call.ended) = (10, Some((ERR, 20)));
        let failed =
            std::format!("{pid} cat pread 0x1234 3 0x4000 512 -1 = -1 \"no \\\"file\\\"\" 10 20");
        assert_eq!(text(call, "no \"file\"").as_ref(), failed);
        call.ended = Some((0, 20));
        let none = std::format!("{pid} cat pread 0x1234 3 0x4000 \"\"  512 -1 = 0 \"\" 10 20");
        assert_eq!(text(call, "old").as_ref(), none.replace("  ", " "));

        let call = Call::new(6, [0x4000, 5, 0x10, 0, 0, 0], 0);
        assert_eq!(text(call, "").as_ref(), std::format!("{pid} cat open 0x0 0x4000 5 0x10"));
        for (number, shown) in [
            (17, "exec 0x0 0x10 2 0x30 4"),
            (23, "mount 0x0 16 2 0x30 4 0x5 0x6"),
            (24, "wstat 0x0 0x10 2 0x30 4"),
            (25, "fwstat 0x0 16 0x2 48"),
            (19, "bind 0x0 0x10 2 0x30 4 0x5"),
            (20, "unmount 0x0 0x10 2 0x30 4"),
            (15, "fd2path 0x0 16 0x2 48"),
            (16, "dup 0x0 16 2"),
        ] {
            let call = Call::new(number, [16, 2, 48, 4, 5, 6], 0);
            assert_eq!(text(call, "").as_ref(), std::format!("{pid} cat {shown}"));
        }
        let call = Call::new(77, [0; 6], 0);
        assert_eq!(text(call, "").as_ref(), std::format!("{pid} cat 77 0x0"));
    }

    /// The longest text there can be has room.
    #[test]
    fn the_longest_call_has_room() {
        let two_paths = 2 * (" \"\"...".len() + 2 * PATH_MAX);
        let numbers = 20 * 3 + 7 * 21 + 4 * 21;
        let error = 2 * crate::proc::ERRSTR_LEN;
        assert!(two_paths + numbers + error + 28 + 32 < CALL_MAX);
        assert!(CALLS.iter().all(|(name, _)| name.len() < 32));
    }

    /// Each number has its name.
    #[test]
    fn the_names_are_those_of_the_numbers() {
        use crate::syscall::*;
        let known = [
            (EXITS, "exits"),
            (RFORK, "rfork"),
            (AWAIT, "await"),
            (BRK, "brk"),
            (SLEEP, "sleep"),
            (NSEC, "nsec"),
            (OPEN, "open"),
            (CLOSE, "close"),
            (PREAD, "pread"),
            (PWRITE, "pwrite"),
            (SEEK, "seek"),
            (ERRSTR, "errstr"),
            (STATH, "stath"),
            (FSTAT, "fstat"),
            (CHDIR, "chdir"),
            (FD2PATH, "fd2path"),
            (DUP, "dup"),
            (EXEC, "exec"),
            (PIPE, "pipe"),
            (BIND, "bind"),
            (UNMOUNT, "unmount"),
            (CREATE, "create"),
            (REMOVE, "remove"),
            (MOUNT, "mount"),
            (WSTAT, "wstat"),
            (FWSTAT, "fwstat"),
            (NOTIFY, "notify"),
            (NOTED, "noted"),
            (ALARM, "alarm"),
            (SEGATTACH, "segattach"),
            (SEGDETACH, "segdetach"),
            (EXITSALL, "exitsall"),
            (WAITWORD, "waitword"),
            (WAKEWORD, "wakeword"),
        ];
        assert_eq!(known.len(), CALLS.len());
        for (number, name) in known {
            assert_eq!(CALLS[number as usize].0, name);
        }
    }
}
