//! Lexical path names: [`clean`] is Plan 9's `cleanname` over a fixed
//! buffer.  It joins a relative path to the current directory's name,
//! removes empty and `.` elements, resolves `..` lexically by removing
//! the element before it, and never rises above `/`, so the result is
//! always an absolute path with one `/` between elements, no `.` and no
//! `..` but the last.  A result too long for the buffer is refused, and
//! nothing is written then.

use crate::dev::ERR_BADPATH;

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
/// too long for `out`: nothing is written then.  `path` is absolute it
/// is cleaned on its own; a relative one is joined to `cwd`, whose name
/// is an absolute path.  Empty elements and `.` are removed, `..`
/// removes the element before it, and a `..` with no element before it
/// at the root is removed too, so the result never rises above `/`.
pub fn clean<'a>(path: &[u8], cwd: &[u8], out: &'a mut [u8]) -> crate::Result<&'a [u8]> {
    if out.is_empty() {
        return Err(ERR_BADPATH);
    }
    let rooted = path.first() == Some(&b'/');
    let sources: [&[u8]; 2] = if rooted { [path, b""] } else { [cwd, path] };
    let mut lens = [0usize; MAX_ELEMS];
    let mut depth = 0;
    let mut len = 0;
    for source in sources {
        for elem in source.split(|&b| b == b'/') {
            if elem.is_empty() || elem == b"." {
                continue;
            }
            if elem == b".." {
                if depth > 0 {
                    depth -= 1;
                    len -= 1 + lens[depth];
                }
            } else {
                if depth == MAX_ELEMS {
                    return Err(ERR_BADPATH);
                }
                if len + 1 + elem.len() > out.len() {
                    return Err(ERR_BADPATH);
                }
                lens[depth] = elem.len();
                depth += 1;
                len += 1 + elem.len();
            }
        }
    }
    let mut len = 0;
    for source in sources {
        for elem in source.split(|&b| b == b'/') {
            if elem.is_empty() || elem == b"." {
                continue;
            }
            if elem == b".." {
                len = pop(out, len);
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

/// Remove the last element of the cleaned path in `out`, returning the
/// new length: the element's `/` goes with it, and a path with no
/// element — the root — stays as it is, so a `..` never rises above
/// `/`.
fn pop(out: &[u8], len: usize) -> usize {
    if len == 0 {
        return 0;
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

    /// A result too long for the buffer is refused, and one byte more
    /// holds it.
    #[test]
    fn a_result_too_long_for_the_buffer_is_refused() {
        assert!(clean(b"/dev/cons", b"/", &mut [0u8; 8]).is_err());
        assert_eq!(clean(b"/dev/cons", b"/", &mut [0u8; 9]).expect("it fits"), b"/dev/cons");
        assert!(clean(b"/nope", b"/", &mut []).is_err());
    }
}
