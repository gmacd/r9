//! `newuser name` adds a user to the list of the disk and makes their home.  Only the host's owner can.
//!
//! Nobody can give a file to another user, so the new user makes the home.  For that `/usr` is open to their
//! group for a moment, and the host's owner is a member of that group.  Each step is done by a child that has
//! become who may do it, and the server reads a changed list when the next one mounts the disk.  An interrupt
//! doesn't stop it half way.  After a cut in the middle the same command does what is missing.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;

use fileserver::Groups;
use libr9::{Error, File, Forked, NAMESPACE, NewFile, OREAD, Stat};

/// The user whose list it is, and the list.
const KEEPER: &str = "adm";
const USERS: &str = "/n/disk/adm/users";

/// Where the homes are.
const HOMES: &str = "/n/disk/usr";

/// The most bytes of the list.
const LIST_MAX: usize = 1024 * 1024;

/// The permissions of a home and of the `tmp` in it.
const HOME_PERM: u32 = 0o755;
const TMP_PERM: u32 = 0o700;

/// The permission of a group to make files in a directory.
const GROUP_WRITE: u32 = 0o020;

/// What a step comes to: nothing, or what failed and why.
type Done = Result<(), (String, Error)>;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut names = libr9::flags().operands();
    let (Some(name), None) = (names.next(), names.next()) else { libr9::usage("newuser name") };
    if !fileserver::is_user(name) || name == KEEPER {
        libr9::fail(name, fileserver::ERR_BADUSER.into());
    }
    match libr9::is_host_owner() {
        Ok(true) => {}
        Ok(false) => libr9::fail(name, "only the owner of the machine makes users".into()),
        Err(err) => libr9::fail("/dev/user", err),
    }
    let owner = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    if name == owner {
        libr9::fail(name, "is the owner of the machine".into());
    }

    let had_line = groups().has_line(name);
    let home = format!("{HOMES}/{name}");
    let tmp = format!("{home}/tmp");
    if had_line && is_dir_of(&home, name) && is_dir_of(&tmp, name) && !is_open_to(name) {
        libr9::fail(name, "is a user already".into());
    }
    let _ = libr9::on_note(|note| note == "interrupt");
    let was_member = had_line && groups().has_member(name, &owner);
    as_user(KEEPER, || change_list(|list| Ok(fileserver::add_user(list, name, &owner)?)));
    as_user(&owner, || open_homes(name));
    as_user(name, || {
        make_dir(&home, HOME_PERM, name)?;
        make_dir(&tmp, TMP_PERM, name)
    });
    as_user(&owner, || close_homes(&owner));
    if !was_member {
        as_user(KEEPER, || change_list(|list| Ok(fileserver::remove_member(list, name, &owner))));
        as_user(&owner, || Ok(()));
    }
    libr9::println!("{name} can log in once passwd {name} has set a password");
}

/// Do `f` in a child that has become `user`, with a mount of the disk of their own, and wait for it.  End if it
/// fails, which it has said.
fn as_user(user: &str, f: impl FnOnce() -> Done) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            if let Err((what, err)) = libr9::become_user(user, "/", NAMESPACE, false) {
                libr9::fail(what, err);
            }
            let _ = libr9::on_note(libr9::remove_unfinished);
            if let Err((what, err)) = f() {
                libr9::fail(&what, err);
            }
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
    loop {
        match libr9::wait() {
            Ok(ended) if ended.status.is_empty() => return,
            Ok(ended) => libr9::exits(&ended.status),
            Err(err) if err.is_interrupted() => {}
            Err(err) => libr9::fail("wait", err),
        }
    }
}

fn groups() -> Groups {
    let groups = libr9::read_text(USERS, LIST_MAX).and_then(|text| Ok(Groups::new(&text)?));
    groups.unwrap_or_else(|err| libr9::fail(USERS, err))
}

/// Replace the list by what `change` makes of it.
fn change_list(change: impl FnOnce(&str) -> Result<String, Error>) -> Done {
    let replace = || {
        let list = change(&libr9::read_text(USERS, LIST_MAX)?)?;
        let file = NewFile::beside(USERS)?;
        file.write(list.as_bytes())?;
        file.finish()
    };
    replace().map_err(|err| (USERS.into(), err))
}

fn is_dir_of(path: &str, name: &str) -> bool {
    libr9::path_stat(path).is_ok_and(|stat| stat.is_dir() && stat.uid == name)
}

/// Whether the group of `name` has the directory of the homes, as after a cut.
fn is_open_to(name: &str) -> bool {
    libr9::path_stat(HOMES).is_ok_and(|stat| stat.gid == name)
}

/// Let the group of `name` make files in the directory of the homes.  It has the group before it is open.
fn open_homes(name: &str) -> Done {
    let open = || {
        let mode = libr9::path_stat(HOMES)?.mode;
        let set = |stat| libr9::path_wstat(HOMES, &stat);
        set(Stat { mode: mode & !GROUP_WRITE, ..Stat::unchanged() })?;
        set(Stat { gid: name, ..Stat::unchanged() })?;
        set(Stat { mode: mode | GROUP_WRITE, ..Stat::unchanged() })
    };
    open().map_err(|err| (HOMES.into(), err))
}

/// Close the directory of the homes to the group again, and then give it that of `owner`.
fn close_homes(owner: &str) -> Done {
    let close = || {
        let mode = libr9::path_stat(HOMES)?.mode & !GROUP_WRITE;
        libr9::path_wstat(HOMES, &Stat { mode, ..Stat::unchanged() })?;
        libr9::path_wstat(HOMES, &Stat { gid: owner, ..Stat::unchanged() })
    };
    close().map_err(|err| (HOMES.into(), err))
}

/// Make the directory `path`, unless `name` has it already.
fn make_dir(path: &str, perm: u32, name: &str) -> Done {
    if is_dir_of(path, name) {
        return Ok(());
    }
    let made = File::create(path, OREAD, libr9::DMDIR | perm).map(drop);
    made.map_err(|err| (path.into(), err))
}
