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
use core::fmt::Write;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use libr9::{Ended, Forked};

const USER: &str = "none";

/// Nobody has a home that `none` could write in.
const HOME: &str = "/tmp";

/// What serves the files of `/tmp`.
const MEMORY: &str = "/boot/bin/ramfs";

/// The process that is or becomes the command, or 0 before there is one.
static COMMAND: AtomicU64 = AtomicU64::new(0);

/// Whether an interrupt or a hangup came before that.
static IS_EARLY: AtomicBool = AtomicBool::new(false);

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
    let _ = libr9::on_note(pass_on);
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG) {
        Ok(Forked::Child) => {
            libr9::notify(None);
            if IS_EARLY.load(Ordering::Relaxed) {
                libr9::exits("interrupt")
            }
            become_command(args[0], &args[1..], file, is_told)
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => libr9::fail("fork", err),
    };
    COMMAND.store(pid, Ordering::Relaxed);
    if IS_EARLY.load(Ordering::Relaxed) {
        pass_on("interrupt");
    }
    match &*wait(pid).status {
        "" => libr9::exits(""),
        status => libr9::exits(&format!("{USER}: {status}")),
    }
}

/// Send `note` to the command's note group, if it is one that ends programs.  This runs in the handler of
/// notes, so it takes no memory.
fn pass_on(note: &str) -> bool {
    if !["interrupt", "hangup"].contains(&note) {
        return false;
    }
    let pid = COMMAND.load(Ordering::Relaxed);
    if pid == 0 {
        IS_EARLY.store(true, Ordering::Relaxed);
        return true;
    }
    let mut path = Path { bytes: [0; 40], len: 0 };
    let _ = write!(path, "/proc/{pid}/notepg");
    let path = core::str::from_utf8(&path.bytes[..path.len]).unwrap_or("");
    if let Some(group) = libr9::open(path, libr9::OWRITE) {
        let _ = libr9::write(group, note.as_bytes());
        let _ = libr9::close(group);
    }
    true
}

struct Path {
    bytes: [u8; 40],
    len: usize,
}

impl Write for Path {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len + text.len();
        let place = self.bytes.get_mut(self.len..end).ok_or(core::fmt::Error)?;
        place.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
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
    let ended = wait(pid);
    if ended.status.is_empty() { Ok(()) } else { Err(ended.status.as_str().into()) }
}

/// Wait for the process `pid`, also when a note comes or when a child ends that this process had before
/// it became `none`.
fn wait(pid: u64) -> Ended {
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return ended,
            Ok(_) => {}
            Err(err) if err.is_interrupted() => {}
            Err(err) => libr9::fail("wait", err),
        }
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("none [-d] [-n file] [command [arg ...]]")
}
