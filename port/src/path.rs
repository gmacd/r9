//! Lexical path names: [`clean`] is Plan 9's `cleanname` over a fixed
//! buffer.  It joins a relative path to the current directory's name,
//! removes empty and `.` elements, resolves `..` lexically by removing
//! the element before it, and never rises above the root, so the result is
//! always an absolute path with one `/` between elements, no `.` and no
//! `..`.  The root is `/`, or, for a name that starts with `#`, the device
//! the name attaches to: everything up to the first `/`, as `#c` in
//! `#c/cons`.  A result too long for the buffer is refused, and so is a path
//! with a control character, which would garble a line that holds the name;
//! nothing is written then.

use crate::dev::{ERR_BADCHAR, ERR_BADPATH};

/// The most elements the count pass tracks: the path holds at most
/// [`PATH_MAX`](crate::dev::PATH_MAX) bytes and the current directory at
/// most [`NAME_LEN`](crate::chan::NAME_LEN), and a slice of that many
/// bytes holds at most one element for every two of its bytes, so the
/// two inputs hold this many elements between them.  An input with more
/// elements than this is longer than any path the kernel accepts, and
/// [`clean`] refuses it rather than track it.
const MAX_ELEMS: usize = crate::dev::PATH_MAX.div_ceil(2) + crate::chan::NAME_LEN.div_ceil(2);

/// Clean `path` against the current directory's name `cwd`, writing the
/// result into `out` and returning it, or an error when the result is
/// too long for `out` or `path` has a byte below 0x20 or 0x7f anywhere, even
/// in an element a `..` removes: nothing is written then.  `cwd` is a name
/// that was cleaned before.  A path that starts with
/// `/` or `#` is cleaned on its own; any other is joined to `cwd`, whose
/// name starts with one of them.  Empty elements and `.` are removed, `..`
/// removes the element before it, and a `..` with no element before it is
/// removed too, so the result never rises above its root.  An element longer
/// than 65535 bytes is refused as too long, whatever the length of `out`.
pub fn clean<'a>(path: &[u8], cwd: &[u8], out: &'a mut [u8]) -> crate::Result<&'a [u8]> {
    if out.is_empty() {
        return Err(ERR_BADPATH);
    }
    check_chars(path)?;
    let rooted = matches!(path.first(), Some(b'/' | b'#'));
    let (from, rest): (&[u8], &[u8]) = if rooted { (path, b"") } else { (cwd, path) };
    let device = match from.first() {
        Some(b'#') => from.iter().position(|&b| b == b'/').unwrap_or(from.len()),
        _ => 0,
    };
    let (root, from) = from.split_at(device);
    let sources = [from, rest];
    if root.len() > out.len() {
        return Err(ERR_BADPATH);
    }
    let mut lens = [0u16; MAX_ELEMS];
    let mut depth = 0;
    let mut len = root.len();
    for source in sources {
        for elem in source.split(|&b| b == b'/') {
            if elem.is_empty() || elem == b"." {
                continue;
            }
            if elem == b".." {
                if depth > 0 {
                    depth -= 1;
                    len -= 1 + usize::from(lens[depth]);
                }
            } else {
                if depth == MAX_ELEMS {
                    return Err(ERR_BADPATH);
                }
                if len + 1 + elem.len() > out.len() {
                    return Err(ERR_BADPATH);
                }
                lens[depth] = u16::try_from(elem.len()).map_err(|_| ERR_BADPATH)?;
                depth += 1;
                len += 1 + elem.len();
            }
        }
    }
    out[..root.len()].copy_from_slice(root);
    let mut len = root.len();
    for source in sources {
        for elem in source.split(|&b| b == b'/') {
            if elem.is_empty() || elem == b"." {
                continue;
            }
            if elem == b".." {
                len = pop(out, root.len(), len);
            } else {
                out[len] = b'/';
                out[len + 1..len + 1 + elem.len()].copy_from_slice(elem);
                len += 1 + elem.len();
            }
        }
    }
    if len == 0 {
        out[0] = b'/';
        len = 1;
    }
    Ok(&out[..len])
}

/// Check that `name` can be one element of a path, as the name of a file a server
/// gives or is given must be: not empty, `.` or `..`, and with no `/` and no
/// control character in it.
pub fn check_elem(name: &[u8]) -> crate::Result<()> {
    check_chars(name)?;
    if matches!(name, b"" | b"." | b"..") || name.contains(&b'/') {
        return Err(ERR_BADPATH);
    }
    Ok(())
}

/// Check that `text` has no control character in it.
pub(crate) fn check_chars(text: &[u8]) -> crate::Result<()> {
    if text.iter().any(u8::is_ascii_control) { Err(ERR_BADCHAR) } else { Ok(()) }
}

/// Remove the last element of the cleaned path in `out`, returning the
/// new length: the element's `/` goes with it, and a path with no
/// element — the root, the first `root` bytes — stays as it is, so a `..`
/// never rises above it.
fn pop(out: &[u8], root: usize, len: usize) -> usize {
    if len == root {
        return root;
    }
    let mut i = len - 1;
    while i > 0 && out[i] != b'/' {
        i -= 1;
    }
    i
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Clean `path` against `cwd` into a buffer of `cap` bytes, failing
    /// the test when the clean refuses.
    fn cleans(path: &[u8], cwd: &[u8], cap: usize) -> alloc::vec::Vec<u8> {
        let mut buf = alloc::vec![0u8; cap];
        let clean = clean(path, cwd, &mut buf).expect("the clean takes it");
        clean.to_vec()
    }

    /// A relative path joins to the current directory: `null` in `/dev`
    /// is `/dev/null`, and `../dev/zero` in `/dev` is `/dev/zero`.
    #[test]
    fn a_relative_path_joins_to_the_current_directory() {
        assert_eq!(cleans(b"null", b"/dev", 32), b"/dev/null");
        assert_eq!(cleans(b"../dev/zero", b"/dev", 32), b"/dev/zero");
        assert_eq!(cleans(b"bin", b"/", 32), b"/bin");
    }

    /// `a/b/../c` cleans to `a/c`: the `..` takes the `b` with it.
    #[test]
    fn a_dotdot_takes_the_element_before_it() {
        assert_eq!(cleans(b"a/b/../c", b"/", 32), b"/a/c");
        assert_eq!(cleans(b"/a/b/../c", b"/", 32), b"/a/c");
        assert_eq!(cleans(b"/dev/../bin", b"/", 32), b"/bin");
    }

    /// A `..` above the root is removed: `/..` is `/`, and `../..` from
    /// `/a` is `/`, never rising above the root.
    #[test]
    fn a_dotdot_never_rises_above_the_root() {
        assert_eq!(cleans(b"/..", b"/", 32), b"/");
        assert_eq!(cleans(b"../..", b"/a", 32), b"/");
        assert_eq!(cleans(b"/../../..", b"/", 32), b"/");
        assert_eq!(cleans(b"..", b"/dev", 32), b"/");
    }

    /// A `#` name is cleaned below its device, in the path and in the
    /// current directory's name alike, and a `..` stops at the device.
    #[test]
    fn a_device_name_is_a_root() {
        assert_eq!(cleans(b"#c", b"/dev", 32), b"#c");
        assert_eq!(cleans(b"#c/", b"/dev", 32), b"#c");
        assert_eq!(cleans(b"#c//./cons", b"/dev", 32), b"#c/cons");
        assert_eq!(cleans(b"#c/../../x", b"/dev", 32), b"#c/x");
        assert_eq!(cleans(b"#c/..", b"/dev", 32), b"#c");
        assert_eq!(cleans(b"#cspec/a/../b", b"/dev", 32), b"#cspec/b");
        assert_eq!(cleans(b"cons", b"#c", 32), b"#c/cons");
        assert_eq!(cleans(b"../../cons", b"#cspec/a", 32), b"#cspec/cons");
        assert_eq!(cleans(b"", b"#c", 32), b"#c");
        assert_eq!(cleans(b"/dev", b"#c", 32), b"/dev");
        assert!(clean(b"#cspec", b"/", &mut [0u8; 5]).is_err());
        assert!(clean(b"cons", b"#c", &mut [0u8; 6]).is_err());
    }

    /// Empty elements and `.` are removed, and a trailing slash walks
    /// the same path: `//`, `/./` and `/x/` clean as one would expect.
    #[test]
    fn empty_elements_and_dots_say_nothing() {
        assert_eq!(cleans(b"/dev//cons", b"/", 32), b"/dev/cons");
        assert_eq!(cleans(b"/./dev/./cons", b"/", 32), b"/dev/cons");
        assert_eq!(cleans(b"/dev/cons/", b"/", 32), b"/dev/cons");
        assert_eq!(cleans(b"/", b"/", 32), b"/");
        assert_eq!(cleans(b"", b"/dev", 32), b"/dev");
    }

    /// A control character anywhere in the path is refused, and every other
    /// byte is taken.
    #[test]
    fn a_control_character_is_refused() {
        for byte in 0..=u8::MAX {
            let refused = byte < 0x20 || byte == 0x7f;
            for path in [&[b'/', b'a', byte, b'b'][..], &[b'a', byte], &[b'#', b'c', byte]] {
                let mut out = [0u8; 32];
                let cleaned = clean(path, b"/dev", &mut out).map(|_| ());
                assert_eq!(cleaned, if refused { Err(ERR_BADCHAR) } else { Ok(()) }, "{byte}");
            }
        }
        let mut out = [b'-'; 32];
        assert_eq!(clean(b"/dev/x\n/../cons", b"/", &mut out), Err(ERR_BADCHAR));
        assert_eq!(out, [b'-'; 32]);
    }

    /// A result too long for the buffer is refused, and one byte more
    /// holds it.
    #[test]
    fn a_result_too_long_for_the_buffer_is_refused() {
        assert!(clean(b"/dev/cons", b"/", &mut [0u8; 8]).is_err());
        assert_eq!(clean(b"/dev/cons", b"/", &mut [0u8; 9]).expect("it fits"), b"/dev/cons");
        assert!(clean(b"/nope", b"/", &mut []).is_err());
    }
}
