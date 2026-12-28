//! The environment variables, which are the files of `/env`.

use crate::{ENV_VALUE_MAX, Error, File, OREAD, OWRITE, path};

/// The directory of the variables.
const ENV_DIR: &str = "/env";

/// The value of the variable `name`, read into `buf`.  It is an error when there
/// is no such variable or its value does not fit.
pub fn getenv<'a>(name: &str, buf: &'a mut [u8]) -> Result<&'a [u8], Error> {
    let file = File::open(env_path(name, &mut [0; path::PATH_MAX])?, OREAD)?;
    let len = read_whole(&file, buf)?;
    Ok(&buf[..len])
}

/// Set the variable `name` to `value`, making it when there is none.  A value
/// longer than [`ENV_VALUE_MAX`] is refused before the old one is lost.
pub fn putenv(name: &str, value: &[u8]) -> Result<(), Error> {
    if value.len() > ENV_VALUE_MAX {
        return Err("value too long".into());
    }
    let file = File::create(env_path(name, &mut [0; path::PATH_MAX])?, OWRITE, 0o666)?;
    file.write(value)?;
    file.close()
}

/// Read `file` to its end into `buf` and return its length.  More than fits is an
/// error.
fn read_whole(file: &File, buf: &mut [u8]) -> Result<usize, Error> {
    let mut len = 0;
    loop {
        let mut more = [0u8; 1];
        let full = len == buf.len();
        match file.read(if full { &mut more } else { &mut buf[len..] })? {
            0 => return Ok(len),
            _ if full => return Err("value too long".into()),
            n => len += n,
        }
    }
}

/// The path of the variable `name`, written into `buf`.  The name must be one
/// element of a path.
fn env_path<'a>(name: &str, buf: &'a mut [u8]) -> Result<&'a str, Error> {
    if name.contains('/') || matches!(name, "" | "." | "..") {
        return Err("bad variable name".into());
    }
    path::join(ENV_DIR, name, buf)
}
