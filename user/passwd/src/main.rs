//! `passwd [-d] name` sets the password of a user, or takes it away.  Only the host's owner can.
//!
//! The list of passwords belongs to `adm`, so this becomes that user once it has asked.  From then on it has
//! nothing of its caller's name space.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;

use fileserver::{GROUPS_MAX, Groups};
use libr9::{Error, KEEPER, KEYS, NAMESPACE, NewFile, USERS, Unseen};
use password::{COST, Pressed, Typed};

/// The permissions of the list of passwords.
const PERMS: u32 = 0o600;

/// The most bytes of a list.
const LIST_MAX: usize = 1024 * 1024;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut is_removed = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'd' => is_removed = true,
            _ => usage(),
        }
    }
    let mut names = flags.operands();
    let (Some(name), None) = (names.next(), names.next()) else { usage() };
    match libr9::is_host_owner() {
        Ok(true) => {}
        Ok(false) => libr9::fail(name, "only the owner of the machine sets passwords".into()),
        Err(err) => libr9::fail("/dev/user", err),
    }
    check_listed(name);

    let mut typed = Typed::default();
    let mut times = Vec::new();
    if !is_removed {
        ask_twice(name, &mut typed, &mut times);
    }
    if let Err((what, err)) = libr9::become_user(KEEPER, "/", NAMESPACE, false) {
        libr9::fail(what, err);
    }
    libr9::finish_replace(KEYS).unwrap_or_else(|err| libr9::fail(KEYS, err));
    check_listed(name);
    let _ = libr9::on_note(libr9::remove_unfinished);
    let keys = read_keys().unwrap_or_else(|err| libr9::fail(KEYS, err));
    let keys = if is_removed {
        password::remove(&keys, name)
    } else {
        let pid = libr9::own_pid().unwrap_or(0).to_le_bytes();
        let clock = read_list("/dev/time").unwrap_or_default();
        let salt =
            password::salt(&[&times, &pid, clock.as_bytes(), name.as_bytes(), keys.as_bytes()]);
        let set = salt.and_then(|salt| password::set(&keys, name, typed.bytes(), salt, COST));
        typed.clear();
        set.unwrap_or_else(|err| libr9::fail(name, err.into()))
    };
    if let Err(err) = write_keys(&keys) {
        libr9::fail(KEYS, err);
    }
}

fn usage() -> ! {
    libr9::usage("passwd [-d] name")
}

/// End unless the lists can be believed and `name` is a user of the disk.
fn check_listed(name: &str) {
    for list in [USERS, KEYS] {
        libr9::check_list(list).unwrap_or_else(|(what, err)| libr9::fail(&what, err));
    }
    let users = libr9::read_text(USERS, GROUPS_MAX + 1).and_then(|text| Ok(Groups::new(&text)?));
    match users {
        Ok(users) if users.has_line(name) && fileserver::is_user(name) => {}
        Ok(_) => libr9::fail(name, "no such user".into()),
        Err(err) => libr9::fail(USERS, err),
    }
}

/// Have the new password typed, until it is one that can be set and was typed the same twice.  The time of
/// each key goes to `times`.
fn ask_twice(name: &str, typed: &mut Typed, times: &mut Vec<u8>) {
    let console = Unseen::open().unwrap_or_else(|err| libr9::fail("/dev/cons", err));
    loop {
        ask(&console, &alloc::format!("new password for {name}: "), typed, times);
        if let Err(err) = password::check_new(typed.bytes()) {
            libr9::eprintln!("{err}");
            continue;
        }
        let mut again = Typed::default();
        ask(&console, "the same again: ", &mut again, times);
        if typed.bytes() == again.bytes() {
            return;
        }
        libr9::eprintln!("these were not the same");
    }
}

/// Have a password typed, in place of what `typed` has.  End if who types gives up.
fn ask(console: &Unseen, prompt: &str, typed: &mut Typed, times: &mut Vec<u8>) {
    typed.clear();
    let asked = console.ask(prompt, |byte| {
        times.extend_from_slice(&libr9::nsec().to_le_bytes());
        match typed.push(byte) {
            Pressed::More => None,
            pressed => Some(pressed),
        }
    });
    match asked {
        Ok(Pressed::Enter) => {}
        Ok(_) => libr9::exits("interrupted"),
        Err(err) => libr9::fail("/dev/cons", err),
    }
}

fn read_list(path: &str) -> Result<String, Error> {
    libr9::read_text(path, LIST_MAX)
}

/// The list of passwords, which is empty if there is none.  One that a cut left under another name while it was
/// replaced must have its name back before, or all passwords in it would be lost.
fn read_keys() -> Result<String, Error> {
    match read_list(KEYS) {
        Err(err) if err.is_not_found() => Ok(String::new()),
        keys => keys,
    }
}

/// Replace the list of passwords, which nobody but its owner can read at any time.
fn write_keys(keys: &str) -> Result<(), Error> {
    let mut file = NewFile::create(KEYS, PERMS)?;
    file.set_mode(PERMS)?;
    file.write(keys.as_bytes())?;
    file.finish()
}
