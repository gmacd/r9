//! The lists of the disk: who its users are, and their passwords.

use alloc::format;
use alloc::string::String;

use crate::{Error, path_stat};

/// The user whose lists they are.
pub const KEEPER: &str = "adm";

/// The list of the users and groups, and that of the passwords.
pub const USERS: &str = "/n/disk/adm/users";
pub const KEYS: &str = "/n/disk/adm/keys";

/// Where the homes are.
pub const HOMES: &str = "/n/disk/usr";

/// The permissions of others to change a file, and to do anything with it.
const CHANGE: u32 = 0o022;
const ALL: u32 = 0o077;

/// Fail with the file that is wrong unless only [`KEEPER`] and the owner of the disk's root can have changed the
/// list at `path`, by the owners and modes that are there now and by who changed it last.  A list of
/// passwords must also be hidden from others.  `diskfs` asks the same of the groups that it uses.  One that
/// isn't there passes, if only those two could have removed it.
pub fn check_list(path: &str) -> Result<(), (String, Error)> {
    let look = |path: &str| path_stat(path).map_err(|err| (path.into(), err));
    let (root, dir) = (look("/n/disk")?, look("/n/disk/adm")?);
    let is_keeper =
        |user: &str| !["", "none"].contains(&user) && (user == KEEPER || user == root.uid);
    let check = |path: &str, user: &str, open: u32| {
        let is_right = is_keeper(user) && open == 0;
        let wrong = "others can have changed or read it: see diskfs(4)";
        if is_right { Ok(()) } else { Err((path.into(), wrong.into())) }
    };
    check("/n/disk", &root.uid, root.mode & CHANGE)?;
    check("/n/disk/adm", &dir.uid, dir.mode & CHANGE)?;
    let list = match path_stat(path) {
        Err(err) if err.is_not_found() => return Ok(()),
        list => list.map_err(|err| (path.into(), err))?,
    };
    check(path, &list.uid, list.mode & if path == KEYS { ALL } else { CHANGE })?;
    check(path, &list.muid, 0)
}

/// The path of the home of `user`.
pub fn home_of(user: &str) -> String {
    format!("{HOMES}/{user}")
}
