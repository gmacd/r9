//! The first user program: it readies the machine for a user, and keeps a shell running
//! on the console.
//!
//! The kernel starts it with the console as its descriptors 0, 1 and 2, and with the
//! devices already in their places in the name space.  To that it adds the programs of
//! the boot archive on `/bin`, its files of `rc` on `/rc` and the scripts among them after the
//! programs, a `ramfs` on `/tmp`, and the variables of a user.
//!
//! The shell is a login, so the profile sets its prompt and its functions.  After several in
//! a row that ended at once the next reads no profile, as that may be what ends them.
//!
//! Each shell has a note group of its own, for which it takes the console's interrupt key,
//! and copies of the name space, the environment and the descriptors.  So what one does to
//! them, the next doesn't see.  When a shell ends another is started, after a pause if it
//! lived for less than a second, so one that ends at once doesn't keep the machine busy.
//! What a shell that ended left running goes on, and is nobody's child: the kernel frees
//! such a process when it ends.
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

/// What the name space gets of the boot archive: a directory, where it goes, and how.
const BINDS: [(&str, &str, u64); 3] = [
    ("/boot/bin", "/bin", libr9::MREPL),
    ("/boot/rc", "/rc", libr9::MREPL),
    ("/rc/bin", "/bin", libr9::MAFTER),
];

/// The variables of a shell, whose elements a `\x01` separates.
const VARIABLES: [(&str, &str); 4] =
    [("path", ".\x01/bin"), ("home", "/tmp"), ("user", "none"), ("service", "terminal")];

/// How often a shell that can't be started is tried again, as memory may be short, and how
/// many that end at once are enough to do without a profile.
const TRIES: usize = 5;

/// How long a shell lives, in nanoseconds, if it is no trouble to start the next at once.
const LONG_ENOUGH: i64 = 1_000_000_000;

/// How long `init` waits before it does again what went wrong, in milliseconds.
const PAUSE_MS: u64 = 1000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let _ = libr9::on_note(|_| true);
    set_up();
    libr9::println!("init: starting rc");
    let (mut failures, mut short_lives) = (0, 0);
    loop {
        let start = libr9::nsec();
        let has_profile = short_lives < TRIES;
        if !has_profile {
            libr9::println!("init: starting rc without a profile");
        }
        let flags = if has_profile { "-il" } else { "-i" };
        let ended = run(SHELL, &[flags], libr9::RFNOTEG | libr9::RFENVG | libr9::RFNAMEG);
        let is_missing = ended.as_ref().is_ok_and(|status| status == NO_SHELL);
        failures = if is_missing { failures + 1 } else { 0 };
        match ended.as_deref() {
            Ok(HALT) => break,
            Ok(NO_SHELL) if failures == TRIES => libr9::exits(NO_SHELL),
            Ok(NO_SHELL) => {}
            Ok("") => libr9::println!("init: rc ended"),
            Ok(status) => libr9::println!("init: rc ended: {status}"),
            Err(err) => libr9::eprintln!("init: {SHELL}: {err}"),
        }
        if libr9::nsec() - start < LONG_ENOUGH {
            short_lives += 1;
            libr9::sleep(PAUSE_MS);
        } else {
            short_lives = 0;
        }
    }
    while !end_all().unwrap_or_else(|err| {
        libr9::eprintln!("init: {HALT}: {err}");
        false
    }) {
        libr9::sleep(1);
    }
    libr9::exits("init: halt")
}

/// Make the name space and the environment.  What fails is reported, and a shell without
/// it is better than none.
fn set_up() {
    for (new, old, how) in BINDS {
        if let Err(err) = libr9::path_bind(new, old, how) {
            libr9::report(new, err);
        }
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
/// is [`NO_SHELL`] if the program could not be started.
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

/// Unmount `/tmp`, take away what is posted in `/srv`, and kill every process but this one
/// and the kernel's, which can't be.  Return whether there was none.
fn end_all() -> Result<bool, Error> {
    let _ = libr9::path_unmount(None, "/tmp");
    for posted in Dir::open("/srv")?.read_all()? {
        let _ = libr9::path_remove(&format!("/srv/{}", posted.name));
    }
    let own = libr9::own_pid()?;
    let others = libr9::processes()?.into_iter().filter(|process| process.pid != own);
    let is_there = |pid| !kill(pid).is_err_and(|err| err != "interrupted");
    Ok(others.filter(|process| is_there(process.pid)).count() == 0)
}

fn kill(pid: u64) -> Result<(), Error> {
    File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE)?.write(b"kill")
}
