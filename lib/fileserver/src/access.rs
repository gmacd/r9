//! Who may do what with a file.

use alloc::string::String;

use ninep::{DMDIR, Qid};

use crate::table::ERR_NOMEM;

/// The most bytes in the name of a user or group.
pub const USER_MAX: usize = 27;

pub const ERR_BADUSER: &str = "bad user name";
pub const ERR_PERM: &str = "permission denied";

/// The user who owns nothing and is in no group, whatever a file or the list of groups says.
pub const NOBODY: &str = "none";

/// The permission to read a file or directory.
pub const READ: u32 = 4;

/// The permission to write a file, or to make, remove and rename files in a directory.
pub const WRITE: u32 = 2;

/// The permission to execute a file, or to look a name up in a directory.
pub const EXECUTE: u32 = 1;

/// The name of a user or group.
#[derive(Clone, Copy, Debug)]
pub struct Name {
    len: u8,
    bytes: [u8; USER_MAX],
}

impl Name {
    pub(crate) const EMPTY: Name = Name { len: 0, bytes: [0; USER_MAX] };

    /// The name `name`, or [`ERR_BADUSER`] when it is longer than [`USER_MAX`] bytes.
    pub fn new(name: &str) -> Result<Name, &'static str> {
        let mut bytes = [0; USER_MAX];
        bytes.get_mut(..name.len()).ok_or(ERR_BADUSER)?.copy_from_slice(name.as_bytes());
        Ok(Name { len: name.len() as u8, bytes })
    }

    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len as usize]).unwrap_or("")
    }
}

/// Whether `name` is one that the kernel lets a user have, other than that of nobody: 1 to
/// [`USER_MAX`] bytes, which are letters, digits, `_`, `.` or characters beyond ASCII but for
/// controls and white space, with no `.` first.
pub fn is_user(name: &str) -> bool {
    let is_right = |c: char| match c.is_ascii() {
        true => c.is_ascii_alphanumeric() || c == '_' || c == '.',
        false => !c.is_control() && !c.is_whitespace(),
    };
    is_somebody(name)
        && name.len() <= USER_MAX
        && !name.starts_with('.')
        && name.chars().all(is_right)
}

/// What a stat record says of a file, but for its name.
#[derive(Clone, Copy, Debug)]
pub struct Attributes {
    pub qid: Qid,
    pub mode: u32,
    pub atime: u32,
    pub mtime: u32,
    pub length: u64,
    pub uid: Name,
    pub gid: Name,
    pub muid: Name,
}

impl Attributes {
    pub(crate) fn is_dir(&self) -> bool {
        self.mode & DMDIR != 0
    }
}

/// The user whom the lists of users, groups and passwords of a disk belong to.
pub const KEEPER: &str = "adm";

/// The most bytes of the list of groups.
pub const GROUPS_MAX: usize = 64 * 1024;

/// The groups and who is in them: a line `id:name:leader:member,member` for each, and lines that begin
/// with `#`, which say nothing.  Of two lines
/// for one name the first counts.  A user is in the group of their own name without a line, and
/// leads that when no line gives it a leader or members.
#[derive(Default)]
pub struct Groups {
    text: String,
    /// Whether nobody leads a group, as there is a list that can't be used.
    is_unknown: bool,
}

impl Groups {
    /// The groups that `text` lists.
    pub fn new(text: &str) -> Result<Groups, &'static str> {
        let mut own = String::new();
        own.try_reserve_exact(text.len()).map_err(|_| ERR_NOMEM)?;
        own.push_str(text);
        Ok(Groups { text: own, is_unknown: false })
    }

    /// The groups when there is a list that can't be used.  Each user is in the group of their own
    /// name, and nobody leads any, as the list may have named another leader.
    pub fn unknown() -> Groups {
        Groups { text: String::new(), is_unknown: true }
    }

    /// Whether nobody leads or is in the group `name` but some of `users`.
    pub fn has_only(&self, name: &str, users: &[&str]) -> bool {
        let (leader, members) = self.find(name);
        members.split(',').chain([leader]).all(|it| it.is_empty() || users.contains(&it))
    }

    /// Whether there is a line for `name`, which each user has who can log in.
    pub fn has_line(&self, name: &str) -> bool {
        self.lines().any(|line| line.split(':').nth(1) == Some(name))
    }

    fn lines(&self) -> impl Iterator<Item = &str> {
        self.text.lines().filter(|line| !line.starts_with('#'))
    }

    /// The leader and the members of the group `name`, both empty when there is no such line.
    fn find(&self, name: &str) -> (&str, &str) {
        let line = self.lines().find(|line| line.split(':').nth(1) == Some(name));
        let mut fields = line.unwrap_or("").split(':').skip(2);
        (fields.next().unwrap_or(""), fields.next().unwrap_or(""))
    }

    /// Whether `user` is a member of `group`.  A leader who is not listed is none.
    pub fn has_member(&self, group: &str, user: &str) -> bool {
        is_somebody(user) && (user == group || self.find(group).1.split(',').any(|it| it == user))
    }

    /// Whether `user` leads `group`, as each member does when it names no leader.
    pub fn has_leader(&self, group: &str, user: &str) -> bool {
        let (leader, members) = self.find(group);
        let is_led = match (leader, members) {
            ("", "") => user == group,
            ("", members) => members.split(',').any(|it| it == user),
            (leader, _) => user == leader,
        };
        is_somebody(user) && is_led && !self.is_unknown
    }

    /// Whether `user` has all the permissions `wanted` for a file: each may come from another of
    /// the sets of bits that count for them.
    pub fn allow(&self, file: &Attributes, user: &str, wanted: u32) -> bool {
        let mut bits = file.mode;
        if owns(file, user) {
            bits |= file.mode >> 6 | file.mode >> 3;
        }
        if self.has_member(file.gid.as_str(), user) {
            bits |= file.mode >> 3;
        }
        wanted & !bits == 0
    }

    /// Whether `user` may set the mode and the time of a file.
    pub fn may_administer(&self, file: &Attributes, user: &str) -> bool {
        owns(file, user) || self.has_leader(file.gid.as_str(), user)
    }

    /// Whether `user` may give a file to the group `group`.
    pub fn may_regroup(&self, file: &Attributes, user: &str, group: &str) -> bool {
        owns(file, user) && self.has_member(group, user)
            || self.has_leader(file.gid.as_str(), user) && self.has_leader(group, user)
    }
}

fn is_somebody(user: &str) -> bool {
    !user.is_empty() && user != NOBODY
}

fn owns(file: &Attributes, user: &str) -> bool {
    is_somebody(user) && file.uid.as_str() == user
}
