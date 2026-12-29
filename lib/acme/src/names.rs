//! The names of files and windows.
//!
//! A window that has a file has its whole path as its name, and that of a directory ends in
//! `/`.  All before the last `/` in a window's name is the directory of the window, whether it
//! is there or not, and names in the window's texts are relative to it.  A window without one
//! has the directory that the program was started in.

use alloc::string::String;

use command::{Error, path};

/// The last part of the name of a window for messages.
pub const ERRORS: &str = "+Errors";

/// The path of what is called `name` in the directory `dir`, from the root or a device such as
/// `#c`.  A name with a blank in it could not be a window's.
pub fn resolve(dir: &str, name: &[u8]) -> Result<String, Error> {
    let name = core::str::from_utf8(name).map_err(|_| "bad file name")?;
    if name.is_empty() {
        return Err("no file name".into());
    }
    if name.contains(|c: char| c.is_whitespace() || c.is_control()) {
        return Err("a file name with a blank in it can't be used".into());
    }
    let mut whole = [0; 2 * path::PATH_MAX];
    let is_whole = name.starts_with(['/', '#']);
    let whole = if is_whole { name } else { path::join(dir, name, &mut whole)? };
    Ok(path::clean(whole, &mut [0; path::PATH_MAX])?.into())
}

/// The directory of the window called `name`, if the name has one.
pub fn directory(name: &[u8]) -> Option<&[u8]> {
    let slash = name.iter().rposition(|&b| b == b'/')?;
    Some(&name[..=slash])
}

/// The name of a window for the directory `path`.
pub fn of_directory(path: &str) -> String {
    let mut name = String::from(path);
    if !name.ends_with('/') {
        name.push('/');
    }
    name
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::string::ToString;

    #[test]
    fn a_name_is_relative_to_its_directory() {
        for (dir, name, want) in [
            ("/a/b", "c", "/a/b/c"),
            ("/a/b/", "c/d/", "/a/b/c/d"),
            ("/a/b", "../c.rs", "/a/c.rs"),
            ("/a", "../../..", "/"),
            ("/a", "/x//y/.", "/x/y"),
            ("/a", "#c/pid", "#c/pid"),
            ("#p/1", "status", "#p/1/status"),
            ("/", ".", "/"),
        ] {
            assert_eq!(resolve(dir, name.as_bytes()).unwrap(), want);
        }
    }

    #[test]
    fn what_can_be_no_name_is_an_error() {
        let long = "x".repeat(path::PATH_MAX);
        for name in [&b""[..], b"a b", b"a\tb", b"a\nb", b"a\0b", b"\xff", long.as_bytes()] {
            assert!(resolve("/a", name).is_err(), "{name:?}");
        }
    }

    #[test]
    fn a_window_is_in_the_directory_that_its_name_has() {
        for (name, want) in [
            ("/a/b.rs", Some("/a/")),
            ("/a/", Some("/a/")),
            ("/a/+Errors", Some("/a/")),
            ("/b", Some("/")),
            ("b", None),
            ("", None),
        ] {
            assert_eq!(directory(name.as_bytes()), want.map(str::as_bytes), "{name}");
        }
        assert_eq!(of_directory("/a").to_string() + &of_directory("/"), "/a//");
    }
}
