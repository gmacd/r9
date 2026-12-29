//! Run a command in a window: `window [-r x y width height] [-l label] [command [arg ...]]`.
//! `wsys` must be running.  The window is the command's screen and console, in place of the
//! machine's, and has a mouse and a keyboard of its own.  It closes when the command and all
//! that it started have ended.  A command without a `/` in its name is one of `/bin`.  Without
//! a command it is an interactive `rc`, which starts in `$home`.
//!
//! The command reads and writes the window's console where this program has a console or
//! `/dev/null`, so `window rc -i &` reads the window, though `rc` has a command with `&` read
//! `/dev/null`.  Other files stay: `window cat /dev/kbd >keys` writes to `keys`.
//!
//! The command has a note group, an environment and a name space of its own.  The keys ^C and
//! Delete in the window send their notes to that group.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{Error, File};

const SERVER: &str = "/srv/wsys";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut place, mut label) = (String::new(), None);
    while let Some(flag) = flags.next_flag() {
        match flag {
            'r' => {
                let numbers = [(); 4].map(|()| flags.value().unwrap_or_else(|| usage()));
                place = format!("-r {}", numbers.join(" "));
            }
            'l' => label = Some(flags.value().unwrap_or_else(|| usage())),
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    let (command, args) = match operands.next() {
        Some(command) => (command, operands.collect()),
        None => {
            go_home();
            ("rc", Vec::from(["-i"]))
        }
    };
    let label = label.unwrap_or(command);
    if let Err(err) = open_window(&format!("{place} -l {label}")) {
        libr9::fail(SERVER, err)
    }
    if let Err(err) = take_console() {
        libr9::fail("/dev/cons", err)
    }
    if command.contains('/') {
        libr9::exec(command, &args);
    } else {
        libr9::exec(&format!("/bin/{command}"), &args);
    }
    libr9::fail(command, libr9::last_error())
}

/// Go to `$home`, if there is one.
fn go_home() {
    let mut home = [0; libr9::path::PATH_MAX];
    if let Ok(home) = libr9::getenv("home", &mut home)
        && let Ok(home) = core::str::from_utf8(home)
    {
        let _ = libr9::path_chdir(home);
    }
}

/// Have the new window that `spec` describes be the screen and the console, in groups of this
/// process's own.
fn open_window(spec: &str) -> Result<(), Error> {
    libr9::change_groups(libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG | libr9::RFNOTEG)?;
    let server = File::open(SERVER, libr9::ORDWR)?;
    libr9::screen::open_window(&server, spec)
}

/// Have the descriptors 0 to 2 that are a console or `/dev/null` be the window's console, and
/// this process's note group the one that its keys send notes to.
fn take_console() -> Result<(), Error> {
    let console = File::open("/dev/cons", libr9::ORDWR)?;
    for fd in 0..=2 {
        let file = File::from_fd(fd);
        if file.is_console() || file.is_null() {
            console.dup_to(fd)?;
        }
    }
    let message = format!("notegroup {}", libr9::own_pid()?);
    File::open("/dev/consctl", libr9::OWRITE)?.write(message.as_bytes())
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("window [-r x y width height] [-l label] [command [arg ...]]")
}
