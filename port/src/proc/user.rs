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
pub const ERR_SHARED: &str = "files, name space, environment or memory are shared";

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
    #[cfg(test)]
    pub(crate) fn for_test(user: User) -> Maker {
        Maker { user, note_group: 0 }
    }

    /// The running process, unless it is the host's owner's.
    pub fn caller() -> Option<Maker> {
        with_table(|table| Maker::of(table, up().and_then(|me| table.slot_of(me))?))
    }

    /// The process in the slot `idx`, unless it is the host's owner's.
    fn of(table: &Table, idx: usize) -> Option<Maker> {
        let proc = &table.procs[idx];
        let maker = Maker { user: proc.user, note_group: proc.note_group };
        (proc.user != table.owner).then_some(maker)
    }

    /// Who has an owner's rights to look into and control the process in the slot `idx`, or `None`
    /// for the host's owner alone.
    pub(super) fn who_controls(table: &Table, idx: usize) -> Option<Maker> {
        Maker::of(table, idx).filter(|_| !table.procs[idx].is_closed)
    }

    /// Whether the running process counts as the one that made it.
    pub fn is_caller(&self) -> bool {
        Maker::caller().is_some_and(|caller| caller.is_same(self))
    }

    fn is_same(&self, other: &Maker) -> bool {
        self.user == other.user
            && (self.user.as_str() != NOBODY || self.note_group == other.note_group)
    }

    pub fn user(&self) -> User {
        self.user
    }
}

/// Who has an owner's rights to look into and control the process `pid`: its user, for [`NOBODY`]
/// only in its note group.  `None` is the host's owner alone, who has those of a process that has
/// changed its user until it runs another program, and of one that is gone.
pub fn owner_of(pid: Pid) -> Option<Maker> {
    with_table(|table| {
        let idx = table.procs.iter().position(|proc| proc.is_live() && proc.pid == pid)?;
        Maker::who_controls(table, idx)
    })
}

/// The note group of the process `pid`, for the running one to have the interrupt key send its note
/// there.  Fails with [`ERR_PERM`] for a kernel process, which is in none, and for one that the
/// running process may not control and that isn't itself.
pub fn group_to_interrupt(pid: Pid) -> crate::Result<usize> {
    with_table(|table| {
        let is_it = |proc: &Proc| proc.is_live() && proc.pid == pid;
        let idx = table.procs.iter().position(is_it).ok_or(ERR_GONE)?;
        let own = up().and_then(|me| table.slot_of(me));
        let may = own.is_none_or(|own| own == idx || may_control(table, own, idx));
        match table.procs[idx].note_group {
            0 => Err(ERR_PERM),
            group => may.then_some(group).ok_or(ERR_PERM),
        }
    })
}

/// Whether the process in the slot `sender` may control the one in the slot `idx`.
pub(super) fn may_control(table: &Table, sender: usize, idx: usize) -> bool {
    let Some(sender) = Maker::of(table, sender) else { return true };
    Maker::who_controls(table, idx).is_some_and(|controls| controls.is_same(&sender))
}

/// Have the running process belong to `user` from now on, in a new note group, and forget what
/// debuggers want of it.  Only the host's owner may become another than [`NOBODY`].  A process that shares
/// its open files, its name space, its environment or its memory with another may not: what one of
/// them opens, binds, sets or writes would be the other's.  One that has ended doesn't count for the
/// memory, though that is still there until its CPU has let go of it; one that is kept for a debugger does.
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
        let is_sharing = table.procs.iter().any(|other| other.pid != me && shares(other));
        let has_memory = |other| {
            [Membership::Full, Membership::Kept]
                .iter()
                .any(|&membership| table.is_member_beside(other, idx, membership))
        };
        if is_sharing || (0..NPROC).any(|other| other != idx && has_memory(other)) {
            return Err(ERR_SHARED);
        }
        let note_group = table.new_note_group();
        let proc = &mut table.procs[idx];
        (proc.user, proc.note_group, proc.is_closed) = (user, note_group, true);
        stop::forget(table, idx);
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
