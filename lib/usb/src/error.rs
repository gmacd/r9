//! Why bytes from a device can't be used.

use core::fmt;

/// Why bytes from a device can't be used.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// They end before what they announce.
    Truncated,
    /// A descriptor is shorter than its kind has to be, or of a length that it can't have.
    BadLength,
    /// They are a descriptor of another kind.
    WrongKind,
    /// A field has a value that is not allowed.
    BadValue,
    /// Collections, or Push and Pop, don't pair up.
    Unbalanced,
    /// A limit of this crate is passed.
    TooLarge,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Error::Truncated => "descriptor or report cut short",
            Error::BadLength => "bad descriptor length",
            Error::WrongKind => "unexpected descriptor type",
            Error::BadValue => "bad value in descriptor",
            Error::Unbalanced => "unbalanced report descriptor",
            Error::TooLarge => "descriptor or report too large",
        })
    }
}

impl core::error::Error for Error {}
