//! Paths, handled as text.  Each result is a part of the path it came from or is
//! written into the caller's buffer, for which [`PATH_MAX`] bytes are enough.

use crate::Error;

/// The most bytes of a path the kernel takes.
pub const PATH_MAX: usize = 256;

/// The error for a path that does not fit in the buffer.
const ERR_LONGNAME: &str = "name too long";

/// The path of `name` in the directory `dir`, with one `/` between them, also when
/// `name` starts with one.  When either is empty it is the other.
pub fn join<'a>(dir: &str, name: &str, buf: &'a mut [u8]) -> Result<&'a str, Error> {
    let name = if dir.is_empty() { name } else { name.trim_start_matches('/') };
    let between = if dir.is_empty() || name.is_empty() || dir.ends_with('/') { "" } else { "/" };
    let mut path = Text { buf, len: 0 };
    for part in [dir, between, name] {
        path.push(part)?;
    }
    Ok(path.finish())
}

/// The last element of `path`, whatever slashes follow it, or `/` for the root.
pub fn base_name(path: &str) -> &str {
    let trimmed = path.trim_end_matches('/');
    match trimmed.rfind('/') {
        Some(slash) => &trimmed[slash + 1..],
        None if trimmed.is_empty() && !path.is_empty() => "/",
        None => trimmed,
    }
}

/// What `basename` prints for `path`: what follows its last slash, which is nothing when it
/// ends with one, without `suffix` when it ends with that.
pub fn tail<'a>(path: &'a str, suffix: &str) -> &'a str {
    let tail = path.rsplit_once('/').map_or(path, |(_, tail)| tail);
    tail.strip_suffix(suffix).unwrap_or(tail)
}

/// What `basename -d` prints for `path`: what is before its last slash, or `.` when it has
/// none.
pub fn head(path: &str) -> &str {
    path.rsplit_once('/').map_or(".", |(head, _)| head)
}

/// The directory of the disk of which the file `path` is a partition, in which `ctl` controls
/// it: for `/dev/sd0/data` that is `/dev/sd0`.  Whether the file is on such a device its stat
/// says.  `None` when `path` is `ctl` or is not in a
/// directory called `sd` and a number.
pub fn disk_dir(path: &str) -> Option<&str> {
    let (dir, name) = path.rsplit_once('/')?;
    if ["", "ctl"].contains(&name) {
        return None;
    }
    let number = base_name(dir).strip_prefix("sd")?;
    let is_number = !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit());
    (is_number && !dir.ends_with('/')).then_some(dir)
}

/// The last two elements of `path`, the first of them empty when there is one: `sd0` and
/// `data` for `/dev/sd0/data`.
pub fn last_two(path: &str) -> (&str, &str) {
    let last = base_name(path);
    let above = path.trim_end_matches('/').strip_suffix(last).unwrap_or("");
    (base_name(above).trim_start_matches('/'), last)
}

/// The shortest path that means the same as `path` when no element is a bind or
/// a mount: without empty elements or `.`, and with each `..` taking the element
/// before it.  A `..` at the root or at a device such as `#p` goes, one at the
/// start of a relative path stays, and a path with nothing left is `.`.  A
/// relative path that would start with `#`, and so name a device, gets `./` before
/// it.
///
/// The kernel cleans a path in the same way, but joins a relative one to the
/// current directory first, so its result is never relative.  It also refuses
/// control characters, which are left alone here.
pub fn clean<'a>(path: &str, buf: &'a mut [u8]) -> Result<&'a str, Error> {
    let root = match path.as_bytes().first() {
        Some(b'/') => "/",
        Some(b'#') => path.split('/').next().unwrap_or(path),
        _ => "",
    };
    let mut clean = Text { buf, len: 0 };
    clean.push(root)?;
    let mut depth = 0;
    for elem in path[root.len()..].split('/') {
        match elem {
            "" | "." => {}
            ".." if depth > 0 => {
                clean.pop(root.len());
                depth -= 1;
            }
            ".." if !root.is_empty() => {}
            _ => {
                if !matches!(clean.buf[..clean.len].last(), None | Some(b'/')) {
                    clean.push("/")?;
                }
                clean.push(elem)?;
                depth += usize::from(elem != "..");
            }
        }
    }
    if clean.len == 0 {
        clean.push(".")?;
    } else if root.is_empty() && clean.buf[0] == b'#' {
        clean.push("./")?;
        clean.buf[..clean.len].rotate_right(2);
    }
    Ok(clean.finish())
}

/// Text put together in a buffer.
struct Text<'a> {
    buf: &'a mut [u8],
    len: usize,
}

impl<'a> Text<'a> {
    fn push(&mut self, part: &str) -> Result<(), Error> {
        let end = self.len + part.len();
        self.buf.get_mut(self.len..end).ok_or(ERR_LONGNAME)?.copy_from_slice(part.as_bytes());
        self.len = end;
        Ok(())
    }

    /// Take off the last element and the slash before it, but nothing of the
    /// first `root` bytes.
    fn pop(&mut self, root: usize) {
        let slash = self.buf[root..self.len].iter().rposition(|&byte| byte == b'/');
        self.len = root + slash.unwrap_or(0);
    }

    fn finish(self) -> &'a str {
        core::str::from_utf8(&self.buf[..self.len]).unwrap_or("")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::String;

    fn joined(dir: &str, name: &str) -> String {
        join(dir, name, &mut [0; PATH_MAX]).expect("it fits").into()
    }

    fn cleaned(path: &str) -> String {
        clean(path, &mut [0; PATH_MAX]).expect("it fits").into()
    }

    #[test]
    fn a_join_puts_one_slash_between() {
        assert_eq!(joined("/tmp", "x"), "/tmp/x");
        assert_eq!(joined("/", "x"), "/x");
        assert_eq!(joined("a/", "x"), "a/x");
        assert_eq!(joined("#p", "1/ctl"), "#p/1/ctl");
        assert_eq!(joined("a", "/b"), "a/b");
        assert_eq!(joined("/", "//b"), "/b");
        assert_eq!(joined("a", "/"), "a");
        assert_eq!(joined("", "/b"), "/b");
        assert_eq!(joined("", "x"), "x");
        assert_eq!(joined("a", ""), "a");
    }

    #[test]
    fn a_base_name_is_the_last_element() {
        for (path, name) in [
            ("/boot/bin/cat", "cat"),
            ("cat", "cat"),
            ("a/b//", "b"),
            ("/a", "a"),
            ("/", "/"),
            ("//", "/"),
            ("", ""),
            ("..", ".."),
        ] {
            assert_eq!(base_name(path), name, "{path:?}");
        }
    }

    #[test]
    fn a_path_is_split_at_its_last_slash() {
        for (path, suffix, before, after) in [
            ("/usr/rob/file.c", "", "/usr/rob", "file.c"),
            ("/usr/rob/file.c", ".c", "/usr/rob", "file"),
            ("/usr/rob/file.c", ".h", "/usr/rob", "file.c"),
            ("file.c", ".c", ".", "file"),
            ("file.c.c", ".c", ".", "file.c"),
            ("a.c/b", ".c", "a.c", "b"),
            (".c", ".c", ".", ""),
            ("c", ".c", ".", "c"),
            ("a/b/", "", "a/b", ""),
            ("a//b", "", "a/", "b"),
            ("/a", "", "", "a"),
            ("/", "", "", ""),
            ("", "x", ".", ""),
            ("é/ü", "ü", "é", ""),
        ] {
            assert_eq!((head(path), tail(path, suffix)), (before, after), "{path:?} {suffix:?}");
        }
    }

    #[test]
    fn a_clean_path_is_the_shortest() {
        for (path, clean) in [
            ("", "."),
            (".", "."),
            ("./", "."),
            ("a", "a"),
            ("a/", "a"),
            ("a//b/./c", "a/b/c"),
            ("a/..", "."),
            ("a/../b", "b"),
            ("a/b/../../..", ".."),
            ("a/../../b", "../b"),
            ("../..", "../.."),
            ("../../a/..", "../.."),
            ("/", "/"),
            ("//", "/"),
            ("/..", "/"),
            ("/../a", "/a"),
            ("/a/..", "/"),
            ("/a/../b/", "/b"),
            ("/a/b/..", "/a"),
            ("/a/b/../../c", "/c"),
            ("#p", "#p"),
            ("#p/", "#p"),
            ("#p/..", "#p"),
            ("#p/1/..", "#p"),
            ("#p/1/../2", "#p/2"),
            ("a/#p/..", "a"),
            ("./#p", "./#p"),
            ("a/../#p", "./#p"),
            ("a/../#p/1/", "./#p/1"),
            ("./#p/..", "."),
            ("../#p", "../#p"),
            ("/#p", "/#p"),
            ("é/ü/..", "é"),
        ] {
            assert_eq!(cleaned(path), clean, "{path:?}");
            assert_eq!(cleaned(clean), clean, "{path:?} twice");
        }
    }

    #[test]
    fn a_path_that_does_not_fit_is_refused() {
        assert_eq!(join("ab", "cd", &mut [0; 5]), Ok("ab/cd"));
        assert_eq!(join("ab", "cd", &mut [0; 4]), Err(ERR_LONGNAME.into()));
        assert_eq!(clean("/ab/", &mut [0; 3]), Ok("/ab"));
        assert_eq!(clean("/ab", &mut [0; 2]), Err(ERR_LONGNAME.into()));
        assert_eq!(clean("./#p", &mut [0; 3]), Err(ERR_LONGNAME.into()));
        assert_eq!(clean("", &mut []), Err(ERR_LONGNAME.into()));
    }

    #[test]
    fn only_the_data_of_a_disk_is_in_the_directory_of_one() {
        for (path, dir) in [
            ("/dev/sd0/data", Some("/dev/sd0")),
            ("#S/sd12/data", Some("#S/sd12")),
            ("sd3/data", Some("sd3")),
            ("/tmp/image", None),
            ("/tmp/data", None),
            ("/dev/sd/data", None),
            ("/dev/sdx/data", None),
            ("/dev/sd0/ctl", None),
            ("/dev/sd0/fs", Some("/dev/sd0")),
            ("/dev/sd0/", None),
            ("/dev/sd0//data", None),
            ("/dev/sd0", None),
            ("data", None),
            ("", None),
        ] {
            assert_eq!(disk_dir(path), dir, "{path}");
        }
    }

    #[test]
    fn a_path_has_two_last_elements() {
        for (path, two) in [
            ("/dev/sd0/data", ("sd0", "data")),
            ("/tmp/image", ("tmp", "image")),
            ("/tmp//image/", ("tmp", "image")),
            ("/image", ("", "image")),
            ("image", ("", "image")),
            ("/", ("", "/")),
            ("", ("", "")),
        ] {
            assert_eq!(last_two(path), two, "{path}");
        }
    }
}
