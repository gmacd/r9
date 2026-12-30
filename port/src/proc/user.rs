//! Whom a process belongs to, after Plan 9: a name, which a child has from its parent, and the
//! host's owner, whose machine it is.
//!
//! The host's owner may take any other name, and everybody that of [`NOBODY`].  There is no way
//! back.  Each look at who asks is in the hold of the table lock that makes the change.

use super::*;
use crate::dev::ERR_PERM;

/// The most bytes in the name of a user.
pub const USER_LEN: usize = 27;

/// Who has only the rights that everybody has.
pub const NOBODY: &str = "none";

/// Whose the files are that hold the list of users and their passwords.
const KEEPER: &str = "adm";

/// The error string for a name that no user can have.
pub const ERR_BADUSER: &str = "bad user name";

/// The error string for a change of user by a process that shares a group with another.
pub const ERR_SHARED: &str = "files, name space or environment are shared";

/// The name of a user: 1 to [`USER_LEN`] bytes, which are letters, digits, `_`, `.` or characters
/// beyond ASCII but for controls and white space, with no `.` first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct User {
    bytes: [u8; USER_LEN],
    len: u8,
}

impl User {
    /// The host's owner until [`set_host_owner`] names another.
    pub(super) const FIRST: User = User::known("r9");

    /// The user of the name `name`, which keeps the rules.
    const fn known(name: &str) -> User {
        let mut bytes = [0; USER_LEN];
        bytes.split_at_mut(name.len()).0.copy_from_slice(name.as_bytes());
        User { bytes, len: name.len() as u8 }
    }

    /// The user of the name `name`.
    pub fn new(name: &[u8]) -> crate::Result<User> {
        let is_right = |c: char| match c.is_ascii() {
            true => c.is_ascii_alphanumeric() || c == '_' || c == '.',
            false => !c.is_control() && !c.is_whitespace(),
        };
        let text = core::str::from_utf8(name).map_err(|_| ERR_BADUSER)?;
        let is_name = (1..=USER_LEN).contains(&name.len()) && !text.starts_with('.');
        if is_name && text.chars().all(is_right) { Ok(User::known(text)) } else { Err(ERR_BADUSER) }
    }

    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len.into()]).unwrap_or("")
    }
}

/// The host's owner.
pub fn host_owner() -> User {
    with_table(|table| table.owner)
}

/// The user of the running process, or the host's owner when there is none.
pub fn user() -> User {
    with_table(|table| asker(table))
}

/// Whether the running process is the host's owner's, as is what runs without one.
pub fn is_host_owner() -> bool {
    with_table(|table| asker(table) == table.owner)
}

fn asker(table: &Table) -> User {
    let me = up().and_then(|me| table.slot_of(me));
    me.map_or(table.owner, |idx| table.procs[idx].user)
}

/// How many of the `all` places of a table the running process may use, which are the first.  The
/// last `kept` are for the host's owner, who can log in and repair what fills the others.
pub fn places(all: usize, kept: usize) -> usize {
    if is_host_owner() { all } else { all - kept }
}

/// Who made something, but the host's owner: a user, who for [`NOBODY`] is only the note group that
/// made it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Maker {
    user: User,
    note_group: usize,
}

impl Maker {
    /// The running process, unless it is the host's owner's.
    pub fn caller() -> Option<Maker> {
        with_table(|table| {
            let proc = &table.procs[up().and_then(|me| table.slot_of(me))?];
            let maker = Maker { user: proc.user, note_group: proc.note_group };
            (proc.user != table.owner).then_some(maker)
        })
    }

    /// Whether the running process counts as the one that made it.
    pub fn is_caller(&self) -> bool {
        let same = |other: Maker| {
            other.user == self.user
                && (self.user.as_str() != NOBODY || other.note_group == self.note_group)
        };
        Maker::caller().is_some_and(same)
    }

    pub fn user(&self) -> User {
        self.user
    }
}

/// Have the running process belong to `user` from now on, in a new note group, and stop after an
/// exec no more.  Only the host's owner may become another than [`NOBODY`].  A process that shares
/// its open files, its name space or its environment with another may not: what one of them opens,
/// binds or sets would be the other's.
pub fn become_user(user: User) -> crate::Result<()> {
    let me = up().expect("become_user: no process runs");
    with_table(|table| {
        let idx = table.slot_of(me).expect("become_user: process has no slot");
        if table.procs[idx].user != table.owner && user.as_str() != NOBODY {
            return Err(ERR_PERM);
        }
        let own = &table.procs[idx];
        let shares = |other: &Proc| {
            is_same(&own.fdg, &other.fdg)
                || is_same(&own.ns, &other.ns)
                || is_same(&own.env, &other.env)
        };
        if table.procs.iter().any(|other| other.pid != me && shares(other)) {
            return Err(ERR_SHARED);
        }
        let note_group = table.new_note_group();
        let proc = &mut table.procs[idx];
        (proc.user, proc.note_group) = (user, note_group);
        proc.stops.pass_execs();
        Ok(())
    })
}

/// Whether both have the same group.
fn is_same<T>(one: &Option<Arc<T>>, other: &Option<Arc<T>>) -> bool {
    one.as_ref().zip(other.as_ref()).is_some_and(|(one, other)| Arc::ptr_eq(one, other))
}

/// Have `owner` be the host's owner in place of the one there is, with all that one's processes.
/// Only the host's owner may do this, and once.
pub fn set_host_owner(owner: User) -> crate::Result<()> {
    if [NOBODY, KEEPER].contains(&owner.as_str()) {
        return Err(ERR_BADUSER);
    }
    let me = up().expect("set_host_owner: no process runs");
    with_table(|table| {
        let idx = table.slot_of(me).expect("set_host_owner: process has no slot");
        let old = table.owner;
        if table.has_owner || table.procs[idx].user != old {
            return Err(ERR_PERM);
        }
        (table.owner, table.has_owner) = (owner, true);
        table.procs.iter_mut().filter(|proc| proc.user == old).for_each(|proc| proc.user = owner);
        Ok(())
    })
}
