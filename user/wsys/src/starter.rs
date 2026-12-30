//! The process that runs the program of `wsys -i` at the start, and then a script when a button
//! goes down where no program reads the mouse: `/bin/textmenu` for the middle one in a window, or
//! for the right one there with the Shift key, and `/bin/winmenu` for the right one, with the number
//! of the window as the argument, or none beside all windows.
//!
//! Each gets a copy of the name space, the environment and the working directory that `wsys` was
//! started with.  A script for a press has its number in the variable `wsyspress`, by which the
//! server knows that a window for a menu is for it.  Each has a note group of its own, so it
//! outlives `wsys`, writes to the console, and reads nothing.  Nobody waits for it: it may go on
//! for as long as a window that it made.

use alloc::format;

use libr9::screen::PRESS;
use libr9::{Error, File, Forked};

/// How a script is forked.
const SCRIPT: u64 = libr9::RFPROC
    | libr9::RFFDG
    | libr9::RFNAMEG
    | libr9::RFENVG
    | libr9::RFNOTEG
    | libr9::RFNOWAIT;

/// Run `/bin/first`, if there is one, and then the script for each press that `start` tells of,
/// until the server ends.
pub fn run_scripts(start: &File, first: Option<&str>) -> Result<(), Error> {
    if let Some(first) = first {
        let _ = run(&format!("/bin/{first}"), &[], None, start);
    }
    let mut message = [0; 32];
    loop {
        let len = start.read(&mut message)?;
        let mut words = message[..len].split(u8::is_ascii_whitespace);
        let script = match words.next() {
            Some(b"2") => "/bin/textmenu",
            Some(b"3") => "/bin/winmenu",
            _ => return Err("bad message from the server".into()),
        };
        let press = words.next().unwrap_or(b"");
        let window = words.next().and_then(|word| core::str::from_utf8(word).ok()).unwrap_or("");
        let args = [window];
        let args = if window.is_empty() { &[][..] } else { &args[..] };
        let ran = libr9::path_stat(script).and_then(|_| run(script, args, Some(press), start));
        if ran.is_err() {
            start.write(b"none")?;
        }
    }
}

/// Start `script`, for the press with the number `press` if there is one.  An error is that there
/// is no process for it.
fn run(script: &str, args: &[&str], press: Option<&[u8]>, start: &File) -> Result<(), Error> {
    if let Forked::Child = libr9::fork(SCRIPT)? {
        let _ = File::from_fd(start.fd()).close();
        if let Ok(console) = File::open("/dev/cons", libr9::OWRITE) {
            let _ = console.dup_to(1).and_then(|()| console.dup_to(2));
        }
        if let Some(Err(err)) = press.map(|press| libr9::putenv(PRESS, press)) {
            libr9::fail(PRESS, err)
        }
        libr9::exec(script, args);
        libr9::fail(script, libr9::last_error())
    }
    Ok(())
}
