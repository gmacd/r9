//! `newuser name` adds a user to the list of the disk and makes their home.  Only the host's owner can.
//!
//! Nobody can give a file to another user, so the new user makes the home.  For that `/usr` is open to their
//! group for a moment, and the host's owner is a member of that group.  Nobody else may be in it, nor may the
//! user have a process.  Each step is done by a child that has become who may do it, and the server reads a
//! changed list when the next one mounts the disk.
//!
//! All is done in the name space of [`NAMESPACE`], so that what is looked at is the disk that is changed.
//!
//! What could be wrong is looked at before the first step.  The steps that close `/usr` and take the owner out
//! of the group are done whatever comes of the others, and no interrupt or hangup stops them.  After a cut the
//! same command does what is missing.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;

use fileserver::{GROUPS_MAX, Groups};
use libr9::{Error, File, Forked, HOMES, KEEPER, NAMESPACE, NewFile, OREAD, Stat, USERS};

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

    if let Err((what, err)) = libr9::become_user(&owner, "/", NAMESPACE, false) {
        libr9::fail(what, err);
    }
    let finish = || libr9::finish_replace(USERS).map_err(|err| (USERS.into(), err));
    if !as_user(KEEPER, finish) {
        libr9::exits("not finished")
    }
    libr9::check_list(USERS).unwrap_or_else(|(what, err)| libr9::fail(&what, err));
    let groups = groups();
    if !groups.has_only(name, &[name, &owner]) {
        libr9::fail(name, "is a group of others already".into());
    }
    let home = libr9::home_of(name);
    let tmp = format!("{home}/tmp");
    let has_home = is_theirs(&home, name);
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    let has_process =
        |user: &str| processes.iter().any(|one| one.owner == user && !one.is_broken());
    if has_process(name) {
        libr9::fail(name, "has a process that must end first".into());
    }
    if !has_home && has_process("none") {
        libr9::fail("none", "has a process that must end first: it can be that user's".into());
    }
    let has_all = has_home && is_theirs(&tmp, name);
    let before = libr9::path_stat(HOMES).unwrap_or_else(|err| libr9::fail(HOMES, err));
    let is_cut = before.gid == name || groups.has_member(name, &owner);
    if groups.has_line(name) && has_all && !is_cut {
        libr9::fail(name, "is a user already".into());
    }
    let (mode, group) = match before.gid == name {
        true => (before.mode & !GROUP_WRITE, &owner),
        false => (before.mode, &before.gid),
    };
    if !groups.has_member(group, &owner) {
        libr9::fail(HOMES, "has a group that you aren't in, and couldn't get it back".into());
    }

    let _ = libr9::on_note(|note| ["interrupt", "hangup"].contains(&note));
    let is_made =
        as_user(KEEPER, || change_list(|list| Ok(fileserver::add_user(list, name, &owner)?)))
            && (has_home || as_user(&owner, || open_homes(name, mode)))
            && as_user(name, || {
                make_dir(&home, HOME_PERM, name)?;
                make_dir(&tmp, TMP_PERM, name)
            });
    let is_closed = has_home && !is_cut || as_user(&owner, || close_homes(group, mode));
    let is_left =
        as_user(KEEPER, || change_list(|list| Ok(fileserver::remove_member(list, name, &owner))));
    let is_read = as_user(&owner, || Ok(()));
    if !(is_made && is_closed && is_left && is_read) {
        libr9::fail(name, "not finished: do the same again once the cause is gone".into());
    }
    libr9::println!("{name} can log in once passwd {name} has set a password");
}

/// Do `f` in a child that has become `user`, with a mount of the disk of their own, and wait for it.  Whether it
/// was done; what failed has been said.
fn as_user(user: &str, f: impl FnOnce() -> Done) -> bool {
    let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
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
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => {
            libr9::report("fork", err);
            return false;
        }
    };
    libr9::wait_for(child).is_ok_and(|ended| ended.status.is_empty())
}

fn groups() -> Groups {
    let groups = libr9::read_text(USERS, GROUPS_MAX + 1).and_then(|text| Ok(Groups::new(&text)?));
    groups.unwrap_or_else(|err| libr9::fail(USERS, err))
}

/// Replace the list by what `change` makes of it.
fn change_list(change: impl FnOnce(&str) -> Result<String, Error>) -> Done {
    let replace = || {
        let old = libr9::read_text(USERS, GROUPS_MAX + 1)?;
        let list = change(&old)?;
        if list == old {
            return Ok(());
        }
        if list.len() > GROUPS_MAX {
            return Err("no room for another user".into());
        }
        let file = NewFile::beside(USERS)?;
        file.write(list.as_bytes())?;
        file.finish()
    };
    replace().map_err(|err| (USERS.into(), err))
}

/// Whether the directory `path` is there.  End if something else is, or a directory of somebody else.
fn is_theirs(path: &str, name: &str) -> bool {
    match libr9::path_stat(path) {
        Ok(stat) if stat.is_dir() && stat.uid == name => true,
        Ok(_) => libr9::fail(path, "belongs to somebody else".into()),
        Err(err) if err.is_not_found() => false,
        Err(err) => libr9::fail(path, err),
    }
}

/// Let the group of `name` make files in the directory of the homes, whose mode is `mode`.  It has the group
/// before it is open.
fn open_homes(name: &str, mode: u32) -> Done {
    set_homes(Stat { mode: mode & !GROUP_WRITE, ..Stat::unchanged() })?;
    set_homes(Stat { gid: name, ..Stat::unchanged() })?;
    set_homes(Stat { mode: mode | GROUP_WRITE, ..Stat::unchanged() })
}

/// Close the directory of the homes again, and then give it the group `group` and the mode `mode`.
fn close_homes(group: &str, mode: u32) -> Done {
    set_homes(Stat { mode: mode & !GROUP_WRITE, ..Stat::unchanged() })?;
    set_homes(Stat { gid: group, ..Stat::unchanged() })?;
    set_homes(Stat { mode, ..Stat::unchanged() })
}

fn set_homes(change: Stat) -> Done {
    libr9::path_wstat(HOMES, &change).map_err(|err| (HOMES.into(), err))
}

/// Make the directory `path`, unless `name` has it already.
fn make_dir(path: &str, perm: u32, name: &str) -> Done {
    if is_theirs(path, name) {
        return Ok(());
    }
    let made = File::create(path, OREAD, libr9::DMDIR | perm).map(drop);
    made.map_err(|err| (path.into(), err))
}
