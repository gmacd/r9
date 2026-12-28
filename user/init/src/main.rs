//! The first user program: it readies the machine for a user, and keeps a shell running
//! on the console.
//!
//! The kernel starts it with the console as its descriptors 0, 1 and 2, and with the
//! devices already in their places in the name space.  To that it adds the programs of
//! the boot archive on `/bin`, a `ramfs` on `/tmp`, and the variables of a user.
//!
//! Each shell has a note group of its own, for which it takes the console's interrupt key,
//! and copies of the name space, the environment and the descriptors.  So what one does to
//! them, the next doesn't see.  What a shell that ended left running goes on, and is
//! nobody's child: the kernel frees such a process when it ends.
//!
//! A shell that ends with `halt` ends the machine's work: `init` ends every other
//! process, and then itself, with nothing left behind.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String};

use libr9::{Dir, Error, File, Forked};

const SHELL: &str = "/bin/rc";

/// The status of a shell that couldn't be started.
const NO_SHELL: &str = "init: no shell";

/// The status that a shell ends with to stop the machine.
const HALT: &str = "halt";

/// The variables of a shell, whose elements a `\x01` separates.
const VARIABLES: [(&str, &str); 5] = [
    ("path", ".\x01/bin"),
    ("home", "/tmp"),
    ("user", "none"),
    ("service", "terminal"),
    ("prompt", "% \x01 "),
];

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let _ = libr9::on_note(|_| true);
    set_up();
    libr9::println!("init: starting rc");
    loop {
        let status = run(SHELL, &["-i"], libr9::RFNOTEG | libr9::RFENVG | libr9::RFNAMEG)
            .unwrap_or_else(|err| libr9::fail(SHELL, err));
        match &*status {
            HALT => break,
            NO_SHELL => libr9::exits(NO_SHELL),
            "" => libr9::println!("init: rc ended"),
            _ => libr9::println!("init: rc ended: {status}"),
        }
    }
    if let Err(err) = end_all() {
        libr9::fail(HALT, err)
    }
    libr9::exits("init: halt")
}

/// Make the name space and the environment.  What fails is reported, and a shell without
/// it is better than none.
fn set_up() {
    if let Err(err) = libr9::path_bind("/boot/bin", "/bin", libr9::MREPL) {
        libr9::report("/bin", err);
    }
    match run("/bin/ramfs", &["/tmp"], 0) {
        Ok(status) if status.is_empty() => {}
        Ok(status) => libr9::eprintln!("init: /tmp: {status}"),
        Err(err) => libr9::report("/tmp", err),
    }
    for (name, value) in VARIABLES {
        if let Err(err) = libr9::putenv(name, value.as_bytes()) {
            libr9::report(name, err);
        }
    }
}

/// Run the program at `path` in a child made with `flags`, and return its status, which
/// is [`NO_SHELL`] if there is no such program.
fn run(path: &str, args: &[&str], flags: u64) -> Result<String, Error> {
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG | flags)? {
        Forked::Child => {
            libr9::exec(path, args);
            libr9::report(path, libr9::last_error());
            libr9::exits(NO_SHELL)
        }
        Forked::Parent(pid) => pid,
    };
    loop {
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return Ok(ended.status),
            Err(err) if err != "interrupted" => return Err(err),
            _ => {}
        }
    }
}

/// Unmount `/tmp`, take away what is posted in `/srv`, and end every process but this one
/// and the kernel's, which can't be.
fn end_all() -> Result<(), Error> {
    let _ = libr9::path_unmount(None, "/tmp");
    let own = libr9::own_pid()?;
    loop {
        for posted in Dir::open("/srv")?.read_all()? {
            let _ = libr9::path_remove(&format!("/srv/{}", posted.name));
        }
        let others = libr9::processes()?.into_iter().filter(|process| process.pid != own);
        if others.filter(|process| kill(process.pid).is_ok()).count() == 0 {
            return Ok(());
        }
        libr9::sleep(1);
    }
}

fn kill(pid: u64) -> Result<(), Error> {
    File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE)?.write(b"kill")
}
