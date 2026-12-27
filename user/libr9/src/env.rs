//! The environment variables, which are the files of `/env`.

use crate::{ENV_VALUE_MAX, OREAD, OWRITE, close, create, open, read, write_all};

/// The directory of the variables, with the `/` before a name.
const ENV_DIR: &str = "/env/";

/// The most bytes the path of a variable takes: the kernel's limit.
const PATH_LEN: usize = 256;

/// The value of the variable `name`, read into `buf`, or `None` when there is
/// no such variable or its value does not fit in `buf`.
pub fn getenv<'a>(name: &str, buf: &'a mut [u8]) -> Option<&'a [u8]> {
    let mut path = [0u8; PATH_LEN];
    let fd = open(env_path(name, &mut path)?, OREAD)?;
    let len = read_whole(fd, buf);
    close(fd);
    Some(&buf[..len?])
}

/// Set the variable `name` to `value`, making it when there is none, and
/// return whether the kernel took it all.  A value longer than
/// [`ENV_VALUE_MAX`] is refused before the old one is lost.
pub fn putenv(name: &str, value: &[u8]) -> bool {
    if value.len() > ENV_VALUE_MAX {
        return false;
    }
    let mut path = [0u8; PATH_LEN];
    let Some(fd) = env_path(name, &mut path).and_then(|path| create(path, OWRITE, 0o666)) else {
        return false;
    };
    let written = write_all(fd, value);
    close(fd) && written
}

/// Read the file `fd` names to its end into `buf` and return its length, or
/// `None` when a read fails or there is more than fits.
fn read_whole(fd: u64, buf: &mut [u8]) -> Option<usize> {
    let mut len = 0;
    loop {
        let mut more = [0u8; 1];
        let full = len == buf.len();
        match read(fd, if full { &mut more } else { &mut buf[len..] })? {
            0 => return Some(len),
            _ if full => return None,
            n => len += n,
        }
    }
}

/// The path of the variable `name`, written into `buf`, or `None` when it does
/// not fit or the name is not one element of a path.
fn env_path<'a>(name: &str, buf: &'a mut [u8]) -> Option<&'a str> {
    if name.contains('/') || matches!(name, "" | "." | "..") {
        return None;
    }
    let (dir, rest) = buf.split_at_mut(ENV_DIR.len());
    dir.copy_from_slice(ENV_DIR.as_bytes());
    rest.get_mut(..name.len())?.copy_from_slice(name.as_bytes());
    core::str::from_utf8(&buf[..ENV_DIR.len() + name.len()]).ok()
}
