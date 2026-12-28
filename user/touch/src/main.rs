//! Plan 9's `touch`: `touch [-c] [-t time] file ...` sets when each file was last written
//! to now, or to `time`, in seconds since the start of 1970.  A file that is not there is
//! made, and with `-c` it is passed over.  A directory is an error.  A file that fails is
//! reported and the next gets its turn.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, File, Stat, TIME, path_stat, path_wstat, time};

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut makes = true;
    let mut time = None;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'c' => makes = false,
            't' => match flags.value().and_then(time::file_time) {
                Some(value) => time = Some(value),
                None => usage(),
            },
            _ => usage(),
        }
    }
    let mut files = flags.operands().peekable();
    if files.peek().is_none() {
        usage()
    }
    let mtime = time.unwrap_or_else(|| now().unwrap_or_else(|err| libr9::fail(TIME, err)));
    for file in files {
        touch(file, mtime, makes).unwrap_or_else(|err| libr9::report(file, err));
    }
}

fn usage() -> ! {
    libr9::usage("touch [-c] [-t time] file ...")
}

fn now() -> Result<u32, Error> {
    let seconds = u32::try_from(libr9::file_number(TIME)?).ok();
    seconds.filter(|&time| time != u32::MAX).ok_or_else(|| "too late for a file".into())
}

/// Set the time of `file` to `mtime`, and make it first when it is not there and `makes`.
/// It is looked for because a create empties a file that is there.
fn touch(file: &str, mtime: u32, makes: bool) -> Result<(), Error> {
    let change = Stat { mtime, ..Stat::unchanged() };
    match path_stat(file) {
        Ok(stat) if stat.is_dir() => Err("is a directory".into()),
        Ok(_) => path_wstat(file, &change),
        Err(err) if !err.is_not_found() => Err(err),
        Err(_) if !makes => Ok(()),
        Err(_) => File::create(file, libr9::OWRITE, 0o666)?.wstat(&change),
    }
}
