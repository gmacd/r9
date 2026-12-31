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

use fileserver::Groups;
use libr9::{Error, File, Forked, NAMESPACE, Unseen, path_stat, read_text};
use password::{Pressed, Typed};

/// The user whose lists these are, and their directory.
const KEEPER: &str = "adm";
const DIR: &str = "/n/disk/adm";

/// The lists, and the permissions that nobody else may have for them.
const FILES: [(&str, u32); 4] =
    [("", 0o022), ("/owner", 0o022), ("/users", 0o022), ("/keys", 0o077)];

/// Where the homes are.
const HOMES: &str = "/n/disk/usr";

/// The most bytes of a list and of a name.
const LIST_MAX: usize = 1024 * 1024;
const NAME_MAX: usize = 64;

/// The time after a wrong password, in milliseconds.
const PAUSE_MS: u64 = 2000;

/// The status of a try that failed, whichever of the name and the password was wrong.
const WRONG: &str = "login incorrect";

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
    ask_password(&mut typed);
    let is_right = is_right(&name, &typed);
    typed.clear();
    if !is_right {
        libr9::sleep(PAUSE_MS);
        libr9::eprintln!("{WRONG}");
        libr9::exits(WRONG);
    }
    match libr9::run_apart(|| become_shell(&name)) {
        Ok(ended) if ended.status.is_empty() => libr9::exits(""),
        Ok(ended) => libr9::exits(&format!("{name}: {}", ended.status)),
        Err(err) => libr9::fail("login", err),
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
        console.ask("password: ", |byte| match typed.push(byte) {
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

/// Whether `password` is that of the user `name`.  The time that this takes doesn't say what was wrong.
fn check(name: &str, password: &[u8]) -> Result<bool, (String, Error)> {
    for (file, others) in FILES {
        let path = format!("{DIR}{file}");
        let stat = path_stat(&path).map_err(|err| (path.clone(), err))?;
        if stat.uid != KEEPER || stat.gid != KEEPER || stat.mode & others != 0 {
            return Err((path, "others can change or read it".into()));
        }
    }
    let read = |file: &str| {
        let path = format!("{DIR}{file}");
        read_text(&path, LIST_MAX).map_err(|err| (path, err))
    };
    let users = Groups::new(&read("/users")?).map_err(|err| (DIR.into(), err.into()))?;
    let is_right = password::check(&read("/keys")?, name, password);
    let is_right = is_right.map_err(|err| (name.into(), err.into()))?;
    Ok(is_right & users.has_line(name) & fileserver::is_user(name) & (name != KEEPER))
}

/// Have this process be the shell of `name`, in their home if they have one.
fn become_shell(name: &str) -> ! {
    let home = format!("{HOMES}/{name}");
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
