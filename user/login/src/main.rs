//! `login [name]` asks for a user's password and runs a shell for them, with nothing of its caller's but
//! descriptors 0 to 2.  Only the host's owner can.
//!
//! One run is one try: `init` runs it again.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use core::sync::atomic::{AtomicBool, Ordering};

use fileserver::{GROUPS_MAX, Groups};
use libr9::{Error, File, Forked, KEEPER, KEYS, NAMESPACE, USERS, Unseen, read_text};
use password::{Pressed, Typed};

/// The word before a password is asked for.
const ASKED: &str = "password: ";

/// The most bytes of the list of passwords and of a name.
const LIST_MAX: usize = 1024 * 1024;
const NAME_MAX: usize = 64;

/// The time after a wrong password, in milliseconds.
const PAUSE_MS: u64 = 2000;

/// The status of a try that failed, whichever of the name and the password was wrong.
const WRONG: &str = "login incorrect";

/// Whether a try is being checked.  An interrupt then does nothing, as it would save the pause after a wrong
/// one.
static IS_TRIED: AtomicBool = AtomicBool::new(false);

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut names = libr9::flags().operands();
    let (name, None) = (names.next(), names.next()) else { libr9::usage("login [name]") };
    match libr9::is_host_owner() {
        Ok(true) => {}
        Ok(false) => libr9::fail("login", "only the owner of the machine lets others in".into()),
        Err(err) => libr9::fail("/dev/user", err),
    }
    let name = name.map_or_else(ask_name, String::from);
    let mut typed = Typed::default();
    let _ = libr9::on_note(|note| note == "interrupt" && IS_TRIED.load(Ordering::Relaxed));
    ask_password(&mut typed);
    IS_TRIED.store(true, Ordering::Relaxed);
    let is_right = is_right(&name, &typed);
    typed.clear();
    if !is_right {
        pause();
        libr9::eprintln!("{WRONG}");
        libr9::exits(WRONG);
    }
    IS_TRIED.store(false, Ordering::Relaxed);
    match libr9::run_apart(|| become_shell(&name)) {
        Ok(ended) if ended.status.is_empty() => libr9::exits(""),
        Ok(ended) => libr9::exits(&format!("{name}: {}", ended.status)),
        Err(err) => libr9::fail("login", err),
    }
}

/// Wait for [`PAUSE_MS`], also if notes come, which end a sleep.
fn pause() {
    let end = libr9::nsec() + PAUSE_MS as i64 * 1_000_000;
    while let left @ 1.. = end - libr9::nsec() {
        libr9::sleep(left as u64 / 1_000_000 + 1);
    }
}

fn ask_name() -> String {
    libr9::print(2, format_args!("login: "));
    let mut line = [0; NAME_MAX];
    let read = File::open("/dev/cons", libr9::OREAD).and_then(|cons| cons.read(&mut line));
    let len = read.unwrap_or_else(|err| libr9::fail("/dev/cons", err));
    let name = core::str::from_utf8(&line[..len]).unwrap_or("").trim();
    if name.is_empty() {
        libr9::exits("no name")
    }
    name.into()
}

fn ask_password(typed: &mut Typed) {
    let asked = Unseen::open().and_then(|console| {
        console.ask(ASKED, |byte| match typed.push(byte) {
            Pressed::More => None,
            pressed => Some(pressed),
        })
    });
    match asked {
        Ok(Pressed::Enter) => {}
        Ok(_) => libr9::exits("interrupted"),
        Err(err) => libr9::fail("/dev/cons", err),
    }
}

/// Whether `name` can log in with the password that was typed.  A child looks, as only [`KEEPER`] can read the
/// list.  One that can't look ends the program.
fn is_right(name: &str, typed: &Typed) -> bool {
    let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            if let Err((what, err)) = libr9::become_user(KEEPER, "/", NAMESPACE, false) {
                libr9::fail(what, err);
            }
            match check(name, typed.bytes()) {
                Ok(true) => libr9::exits(""),
                Ok(false) => libr9::exits(WRONG),
                Err((what, err)) => libr9::fail(&what, err),
            }
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => libr9::fail("fork", err),
    };
    match libr9::wait_for(child) {
        Ok(ended) if ended.status.is_empty() => true,
        Ok(ended) if ended.status == WRONG => false,
        Ok(ended) => libr9::exits(&ended.status),
        Err(err) => libr9::fail("wait", err),
    }
}

/// Whether `password` is that of the user `name`, and the home of that user is theirs or none.  The owner
/// of the disk gets in without a home, but not into one that another has taken.  The time that this takes
/// doesn't say what was wrong.
fn check(name: &str, password: &[u8]) -> Result<bool, (String, Error)> {
    for list in [USERS, KEYS] {
        libr9::check_list(list)?;
    }
    let read = |path: &str, max| read_text(path, max).map_err(|err| (path.into(), err));
    let users =
        Groups::new(&read(USERS, GROUPS_MAX + 1)?).map_err(|err| (USERS.into(), err.into()))?;
    let is_right = password::check(&read(KEYS, LIST_MAX)?, name, password);
    let is_right = is_right.map_err(|err| (name.into(), err.into()))?;
    if !(is_right & users.has_line(name) & fileserver::is_user(name) & (name != KEEPER)) {
        return Ok(false);
    }
    let home = libr9::home_of(name);
    let stat = libr9::path_stat(&home);
    let is_owner = is_owner(name)?;
    let is_theirs = stat.as_ref().is_ok_and(|stat| stat.is_dir() && stat.uid == name);
    if is_theirs || stat.is_err() && is_owner {
        return Ok(true);
    }
    let why = if stat.as_ref().is_ok_and(|stat| stat.is_dir()) && is_owner {
        "is a directory of somebody else's"
    } else {
        "isn't a directory of that user's that can be seen"
    };
    Err((home, Error::from(format!("{why}: newuser(1)").as_str())))
}

/// Whether `name` owns the disk, and so gets in without a home.  Nobody else does, as `newuser` lets who has none
/// write beside the homes for a moment, and must have nobody at work then who came in as that user.
fn is_owner(name: &str) -> Result<bool, (String, Error)> {
    let root = libr9::path_stat("/n/disk").map_err(|err| ("/n/disk".into(), err))?;
    Ok(root.uid == name)
}

/// Have this process be the shell of `name`, in their home if they have one.
fn become_shell(name: &str) -> ! {
    let home = libr9::home_of(name);
    if let Err((what, err)) = libr9::become_user(name, &home, NAMESPACE, false) {
        libr9::fail(what, err)
    }
    if let Err(err) = libr9::path_chdir(&home) {
        libr9::report(&home, err);
        let _ = libr9::path_chdir("/");
    }
    libr9::exec("/bin/rc", &["-l"]);
    libr9::fail("/bin/rc", libr9::last_error())
}
