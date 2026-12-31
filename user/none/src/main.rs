//! Plan 9's `none`: `none [-d] [-n file] [command [arg ...]]` runs a command that isn't trusted as the
//! user `none`, or `rc -i` if there is no command.  It has an environment and a name space of its own,
//! by the lines of `file` or `/boot/lib/namespace`, a `/tmp` in memory, and of the files that were open
//! only descriptors 0 to 2.  `-d` says which of the lines failed.
//!
//! The command is in a note group of its own.  `none` waits for it in that of its caller, passes on the
//! interrupts and hangups that come, and ends with its status, with `none: ` before one that isn't empty:
//! some mean something to who started this, such as `halt` to `init`.  A command whose name has no `/` is
//! in `/bin`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, vec::Vec};

use libr9::Forked;

const USER: &str = "none";

/// Nobody has a home that `none` could write in.
const HOME: &str = "/tmp";

/// What serves the files of `/tmp`.
const MEMORY: &str = "/boot/bin/ramfs";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut file, mut is_told) = (libr9::NAMESPACE, false);
    while let Some(flag) = flags.next_flag() {
        match flag {
            'd' => is_told = true,
            'n' => file = flags.value().unwrap_or_else(|| usage()),
            _ => usage(),
        }
    }
    let mut args: Vec<&str> = flags.operands().collect();
    if args.is_empty() {
        args = Vec::from(["rc", "-i"]);
    }
    let ended = libr9::run_apart(|| become_command(args[0], &args[1..], file, is_told));
    match &*ended.unwrap_or_else(|err| libr9::fail("wait", err)).status {
        "" => libr9::exits(""),
        status => libr9::exits(&format!("{USER}: {status}")),
    }
}

/// Have this process be [`USER`] and then `command`.
fn become_command(command: &str, args: &[&str], file: &str, is_told: bool) -> ! {
    if let Err((what, err)) = libr9::become_user(USER, HOME, file, is_told) {
        libr9::fail(what, err)
    }
    if let Err(err) = have_memory() {
        libr9::fail(HOME, err)
    }
    if command.contains('/') {
        libr9::exec(command, args);
    } else {
        libr9::exec(&format!("/bin/{command}"), args);
    }
    libr9::fail(command, libr9::last_error())
}

/// Have files that are kept in memory on `/tmp`, and wait until they are there.
fn have_memory() -> Result<(), libr9::Error> {
    let Forked::Parent(pid) = libr9::fork(libr9::RFPROC | libr9::RFFDG)? else {
        libr9::exec(MEMORY, &[HOME]);
        libr9::fail(MEMORY, libr9::last_error())
    };
    let ended = libr9::wait_for(pid)?;
    if ended.status.is_empty() { Ok(()) } else { Err(ended.status.as_str().into()) }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("none [-d] [-n file] [command [arg ...]]")
}
