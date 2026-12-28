//! Run a command in a window: `window [-r x y width height] [-l label] command [arg ...]`.
//! `wsys` must be running.  The window is the command's screen, in place of the machine's,
//! and closes when the command and all that it started have ended.  A command without a
//! `/` in its name is one of `/bin`.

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
                place = format!(" -r {}", numbers.join(" "));
            }
            'l' => label = Some(flags.value().unwrap_or_else(|| usage())),
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    let Some(command) = operands.next() else { usage() };
    let args: Vec<_> = operands.collect();
    let label = label.unwrap_or(command);
    if let Err(err) = open_window(&format!("new{place} -l {label}")) {
        libr9::fail(SERVER, err)
    }
    if command.contains('/') {
        libr9::exec(command, &args);
    } else {
        libr9::exec(&format!("/bin/{command}"), &args);
    }
    libr9::fail(command, libr9::last_error())
}

/// Put the files of the new window that `spec` describes in front of those in `/dev`, in
/// a name space of this process's own.
fn open_window(spec: &str) -> Result<(), Error> {
    libr9::change_groups(libr9::RFNAMEG | libr9::RFFDG)?;
    let server = File::open(SERVER, libr9::ORDWR)?;
    libr9::path_mount(&server, "/dev", libr9::MBEFORE, Some(spec))
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("window [-r x y width height] [-l label] command [arg ...]")
}
