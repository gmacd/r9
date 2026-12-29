//! Run a command in a window:
//! `window [-mw] [-r x y width height] [-l label] [command [arg ...]]`.
//! `wsys` must be running.  This ends once the window is there and the command runs in it, or with
//! the error that kept it from that.  With `-w` it becomes the command, and so ends with it and
//! has its status.
//!
//! The window is the command's screen and console, in place of the machine's, and has a mouse and
//! a keyboard of its own.  It closes when the command and all that it started have ended.  A
//! command without a `/` in its name is one of `/bin`.  Without a command it is an interactive
//! `rc`, which starts in `$home`.
//!
//! The command reads and writes the window's console where this program has a console.  It
//! also reads it in place of `/dev/null`, which `rc` has a command with `&` read, so
//! `window -w rc -i &` works.  Other files stay: `window cat /dev/kbd >keys` writes to `keys`.
//!
//! The command has a note group, an environment and a name space of its own.  The keys ^C and
//! Delete in the window send their notes to that group.
//!
//! With `-m` it is a window for a menu.  That has no border, is above all others, is around the
//! mouse and not at `x y`, and has the mouse for as long as it is there, but never the
//! keyboard.  Its text is not shown.  A click beside it closes it and sends `hangup` to the
//! command.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{Error, File, Forked};

const SERVER: &str = "/srv/wsys";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut kind, mut place, mut label, mut waits) = ("", String::new(), None, false);
    while let Some(flag) = flags.next_flag() {
        match flag {
            'm' => kind = "-m ",
            'w' => waits = true,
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
    if let Err(err) = open_window(&format!("{kind}{place} -l {label}")) {
        libr9::fail(SERVER, err)
    }
    if waits {
        if let Err(err) = libr9::new_note_group() {
            libr9::fail(command, err)
        }
        become_command(command, &args, None)
    }
    if let Err(err) = start_command(command, &args) {
        libr9::fail(command, err)
    }
}

/// Run `command` in a child, which nobody waits for, and return once it runs.  The child has a
/// pipe that its `exec` closes, or that gets the error with which it ends without one, and this
/// process then too.
fn start_command(command: &str, args: &[&str]) -> Result<(), Error> {
    let (ours, theirs) = File::pipe()?;
    let status = File::open(&format!("#d/{}", theirs.fd()), libr9::OWRITE | libr9::OCEXEC)?;
    drop(theirs);
    let flags = libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG | libr9::RFNOWAIT;
    if let Forked::Child = libr9::fork(flags)? {
        drop(ours);
        become_command(command, args, Some(status))
    }
    drop(status);
    let mut error = [0; libr9::NOTE_LEN];
    match ours.read(&mut error)? {
        0 => Ok(()),
        len => libr9::exits(core::str::from_utf8(&error[..len]).unwrap_or("not run")),
    }
}

/// Have this process be `command`, with the window's console.  If that fails the window closes, so
/// the error is said on the descriptor 2 of before, and also written to `status`.
fn become_command(command: &str, args: &[&str], status: Option<File>) -> ! {
    let last = File::open("#d/2", libr9::OWRITE | libr9::OCEXEC);
    let (what, err) = match take_console() {
        Err(err) => ("/dev/cons", err),
        Ok(()) => {
            if command.contains('/') {
                libr9::exec(command, args);
            } else {
                libr9::exec(&format!("/bin/{command}"), args);
            }
            (command, libr9::last_error())
        }
    };
    let _ = last.and_then(|last| last.dup_to(2));
    libr9::report(what, err);
    if let Some(status) = status {
        let _ = status.write(err.as_str().as_bytes());
    }
    libr9::exits(err.as_str())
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

/// Have the new window that `spec` describes be the screen and the console, in a name space, an
/// environment and descriptors of this process's own.
fn open_window(spec: &str) -> Result<(), Error> {
    libr9::change_groups(libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG)?;
    let server = File::open(SERVER, libr9::ORDWR)?;
    libr9::screen::open_window(&server, spec)
}

/// Have the descriptors 0 to 2 that are a console, and 0 if it is `/dev/null`, be the window's
/// console, and this process's note group the one that its keys send notes to.
fn take_console() -> Result<(), Error> {
    let console = File::open("/dev/cons", libr9::ORDWR)?;
    for fd in 0..=2 {
        let file = File::from_fd(fd);
        if file.is_console() || (fd == 0 && file.is_null()) {
            console.dup_to(fd)?;
        }
    }
    let message = format!("notegroup {}", libr9::own_pid()?);
    File::open("/dev/consctl", libr9::OWRITE)?.write(message.as_bytes())
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("window [-mw] [-r x y width height] [-l label] [command [arg ...]]")
}
