//! The process that runs a script when a button goes down where no program reads the mouse:
//! `/bin/textmenu` for the middle one and `/bin/winmenu` for the right one, with the number of
//! the window as the argument, or none beside all windows.
//!
//! Each script gets a copy of the name space, the environment and the working directory that
//! `wsys` was started with, and the number of the press in the variable `wsyspress`, by which the
//! server knows that a window for a menu is for it.  It has a note group of its own, so it
//! outlives `wsys`, writes to the console, and reads nothing.  Nobody waits for it: it may go
//! on for as long as a window that it made.

use libr9::screen::PRESS;
use libr9::{Error, File, Forked};

/// How a script is forked.
const SCRIPT: u64 = libr9::RFPROC
    | libr9::RFFDG
    | libr9::RFNAMEG
    | libr9::RFENVG
    | libr9::RFNOTEG
    | libr9::RFNOWAIT;

/// Run the script for each press that `start` tells of, until the server ends.
pub fn run_scripts(start: &File) -> Result<(), Error> {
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
        if run(script, args, press, start).is_err() {
            start.write(b"none")?;
        }
    }
}

/// Start `script`.  An error is that it is not there or that there is no process for it.
fn run(script: &str, args: &[&str], press: &[u8], start: &File) -> Result<(), Error> {
    libr9::path_stat(script)?;
    if let Forked::Child = libr9::fork(SCRIPT)? {
        let _ = File::from_fd(start.fd()).close();
        if let Ok(console) = File::open("/dev/cons", libr9::OWRITE) {
            let _ = console.dup_to(1).and_then(|()| console.dup_to(2));
        }
        if let Err(err) = libr9::putenv(PRESS, press) {
            libr9::fail(PRESS, err)
        }
        libr9::exec(script, args);
        libr9::fail(script, libr9::last_error())
    }
    Ok(())
}
