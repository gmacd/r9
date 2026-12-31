//! Why something failed.

use core::fmt;

/// The error for memory that could not be had.
pub const ERR_NOMEM: &str = "out of memory";

/// The error for a file that is not there: the text the kernel and `ramfs` have for
/// it.  `init` checks on the machine that both still do.
const ERR_NOTFOUND: &str = "file does not exist";

/// The error for a file that is used as a directory: the text the kernel has for it,
/// which `init` checks too.
pub const ERR_NOTDIR: &str = "not a directory";

/// The error for a file whose place another can't take, since its path has something bound to it
/// that has its own place.
pub const ERR_BOUND: &str = "another file is bound there";

/// The error for a new file that isn't in the directory of the old one, as where several are
/// bound to one place.
pub const ERR_ELSEWHERE: &str = "new files go to another directory";

/// The error for a call that a note ended: the text the kernel has for it.
const ERR_INTERRUPTED: &str = "interrupted";

/// The error of something that failed without saying why.
const UNKNOWN: &str = "unknown error";

/// The most bytes of an error.  The kernel keeps up to 128, but an error goes by value through most
/// calls, alone and in larger ones, so this has less.
const ERROR_LEN: usize = 64;

/// The reason something failed, as text of 1 to 64 bytes.  It is never empty,
/// which as an exit status would be success.  It is a copy, so a later system
/// call does not change it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Error {
    bytes: [u8; ERROR_LEN],
    len: usize,
}

impl Error {
    /// The text of the error.
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len]).unwrap_or(UNKNOWN)
    }

    /// Whether the file was not there.
    pub fn is_not_found(&self) -> bool {
        *self == ERR_NOTFOUND
    }

    /// Whether something that is no directory was used as one.
    pub fn is_not_directory(&self) -> bool {
        *self == ERR_NOTDIR
    }

    /// Whether a note that the program handled ended the call.
    pub fn is_interrupted(&self) -> bool {
        *self == ERR_INTERRUPTED
    }
}

impl From<&str> for Error {
    /// The error `text` says, cut to whole characters that fit, or `unknown error`
    /// when it is empty.
    fn from(text: &str) -> Error {
        let text = if text.is_empty() { UNKNOWN } else { text };
        let len = text.floor_char_boundary(ERROR_LEN);
        let mut bytes = [0; ERROR_LEN];
        bytes[..len].copy_from_slice(&text.as_bytes()[..len]);
        Error { bytes, len }
    }
}

impl AsRef<str> for Error {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq<str> for Error {
    fn eq(&self, text: &str) -> bool {
        self.as_str() == text
    }
}

impl PartialEq<&str> for Error {
    fn eq(&self, text: &&str) -> bool {
        self.as_str() == *text
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl fmt::Debug for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;

    #[test]
    fn an_error_is_its_text() {
        let err = Error::from("file does not exist");
        assert_eq!(err.as_str(), "file does not exist");
        assert_eq!(format!("{err} {err:?}"), "file does not exist \"file does not exist\"");
        assert!(err == "file does not exist" && err == *"file does not exist" && err != "");
    }

    #[test]
    fn the_errors_commands_decide_by_are_told_apart() {
        let kinds = |text| {
            let err = Error::from(text);
            (err.is_not_found(), err.is_not_directory(), err.is_interrupted())
        };
        assert_eq!(kinds("file does not exist"), (true, false, false));
        assert_eq!(kinds("not a directory"), (false, true, false));
        assert_eq!(kinds("interrupted"), (false, false, true));
        assert_eq!(kinds("permission denied"), (false, false, false));
    }

    #[test]
    fn an_error_is_never_empty() {
        assert_eq!(Error::from("").as_str(), "unknown error");
    }

    #[test]
    fn a_long_text_is_cut_between_characters() {
        let long = format!("{}é", "x".repeat(ERROR_LEN - 1));
        assert_eq!(Error::from(&*long).as_str(), "x".repeat(ERROR_LEN - 1));
        let fits = format!("{}é", "x".repeat(ERROR_LEN - 2));
        assert_eq!(Error::from(&*fits).as_str(), fits);
    }
}
