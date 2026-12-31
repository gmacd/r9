//! A disk from before r9 had users is given to one of them, whole and in one step.
//!
//! What such a disk says of its files proves nothing, as anybody could set it.  So each file becomes the
//! user's, whoever had it, and none stays that others may write.  Whoever could write `/adm` could give
//! themselves any group, so an `/adm` that is there is put aside under another name and a new one is
//! made, of a text that is only here.
//!
//! The new `/adm` gets its name last, in one write.  So a disk with which this was cut short has none,
//! and doesn't pass for one that was done.  It can be done again then, and what the first time left of
//! its own is removed.

use alloc::{format, string::String};

use super::*;

/// What the new directory is called until all is in it.
const UNFINISHED: &str = "adm.new";

/// What the old one is called, with a number after it if that is taken.
const OLD: &str = "adm.old";

/// The names that are tried.
const NAMES_MAX: u32 = 1000;

/// The blocks that the new files may take, with those by which the root and its pointers may grow.
const BLOCKS_WANTED: u32 = 8;

/// The directory and what is in it.
const FILES_WANTED: u32 = 1 + TEXTS as u32;
const TEXTS: usize = 3;

/// The error for a user who can't have the disk.
pub const ERR_NOT_OWNER: &str = "the disk can't be given to a user of that name";

/// The error for a disk without room for `/adm`.
pub const ERR_NO_ROOM: &str = "too full: the new /adm takes up to 8 blocks and 4 files";

/// The error for a disk that isn't as it was written.
pub const ERR_NOT_GIVEN: &str = "a file is still another user's, or open to others";

/// What [`Fs::hand_over`] does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandOver {
    /// The files and directories that become the user's.
    pub files: usize,
    /// How many of them others could write, by their modes.
    pub open: usize,
    /// The new name of the `/adm` that was there, unless there was nothing of anybody's in it.
    pub old: Option<String>,
}

impl HandOver {
    /// What was done for `user`, or would be, in lines that begin with `start`.
    pub fn describe(&self, start: &str, user: &str, is_done: bool) -> String {
        let [gave, closed, made] = match is_done {
            true => ["gave", "closed", "made"],
            false => ["would give", "would close", "would make"],
        };
        let old = self.old.as_ref();
        let old = old.map_or(String::new(), |old| format!(", and the old one is called /{old}"));
        let HandOver { files, open, .. } = self;
        format!(
            "{start}{gave} {files} files and directories to {user}\n\
             {start}{closed} {open} of them that others could write\n\
             {start}{made} /adm new, with {user} as the owner of the machine{old}\n"
        )
    }
}

/// A file of the new `/adm`: its name, its text and its mode.
type Text = (&'static str, String, u32);

/// What is on the disk for [`Fs::hand_over`] to take away, and the names that are free.
struct Found {
    /// The `/adm` that is there, and whether that has only what this writes.
    adm: Option<(Id, bool)>,
    /// A new directory that was begun, and the name for this one.
    begun: Option<Id>,
    unfinished: String,
    old: String,
    /// The inodes of the files that this wrote before.
    own: Vec<u32>,
}

impl<D: Device> Fs<D> {
    /// What [`hand_over`](Fs::hand_over) would do for `user`.  This changes nothing, and fails if that
    /// would.
    pub fn plan_hand_over(&mut self, user: &str) -> Result<HandOver, &'static str> {
        Ok(self.plan(user)?.1)
    }

    /// Have all files belong to `user`, who also counts as the one who changed them last, and let
    /// nobody else write them.  Make `/adm` new: `adm`'s, with the user as the machine's owner, who
    /// needs no password, a list of the groups of both, and no passwords.  Nothing may have the disk
    /// open.  When this is cut short it can be done again.
    pub fn hand_over(&mut self, user: &str, time: u32) -> Result<HandOver, &'static str> {
        self.check_writable()?;
        let (found, plan) = self.plan(user)?;
        let by = By { uid: user, time };
        if let Some(id) = found.begun {
            self.remove_own(id, by)?;
        }
        if let Some((id, is_own)) = found.adm {
            if is_own {
                self.rename(id, &found.unfinished, by)?;
                self.remove_own(id, by)?;
            } else {
                let mode = self.mode(id)? & !0o077;
                self.wstat(id, &Stat { mode, ..Stat::unchanged() }, by)?;
                self.rename(id, &found.old, by)?;
            }
        }
        let given = owner(user)?;
        for first in (0..self.layout.inodes).step_by(BLOCK / INODE_LEN) {
            self.take_among(first, given)?;
        }
        self.flush()?;
        let own = self.make_adm(user, &found.unfinished, by)?;
        self.check_given(user, &own)?;
        self.rename(own[0], GROUPS[0], by)?;
        Ok(plan)
    }

    fn plan(&mut self, user: &str) -> Result<(Found, HandOver), &'static str> {
        if !fileserver::is_user(user) || user == KEEPER {
            return Err(ERR_NOT_OWNER);
        }
        let found = self.find_adm(user)?;
        let mut plan = HandOver::default();
        let (mut free, mut blocks) = (0, self.free);
        for ino in ROOT_INO..self.layout.inodes {
            let inode = self.read_inode(ino)?;
            if !inode.is_used {
                free += 1;
            } else if found.own.contains(&ino) {
                free += 1;
                blocks += blocks_in(inode.length);
            } else {
                plan.files += 1;
                plan.open += usize::from(inode.mode & OTHERS_WRITE != 0);
            }
        }
        if free < FILES_WANTED || blocks < BLOCKS_WANTED {
            return Err(ERR_NO_ROOM);
        }
        plan.old = found.adm.filter(|&(_, is_own)| !is_own).map(|_| found.old.clone());
        Ok((found, plan))
    }

    fn find_adm(&mut self, user: &str) -> Result<Found, &'static str> {
        let texts = texts(user);
        let mut own = Vec::new();
        let adm = match self.look_up(GROUPS[0])? {
            Some(id) => Some((id, self.find_own(id, &texts, &mut own)?)),
            None => None,
        };
        let (mut begun, mut unfinished) = (None, None);
        for name in names(UNFINISHED) {
            begun = self.look_up(&name)?;
            let is_free = match begun {
                Some(id) => self.find_own(id, &texts, &mut own)?,
                None => true,
            };
            if is_free {
                unfinished = Some(name);
                break;
            }
        }
        let mut old = None;
        for name in names(OLD) {
            if self.look_up(&name)?.is_none() {
                old = Some(name);
                break;
            }
        }
        let (unfinished, old) = (unfinished.ok_or(ERR_EXISTS)?, old.ok_or(ERR_EXISTS)?);
        Ok(Found { adm, begun, unfinished, old, own })
    }

    /// The file `name` of the root, if there is one.
    fn look_up(&mut self, name: &str) -> Result<Option<Id>, &'static str> {
        match self.walk(ROOT, name) {
            Err(ERR_NOENT) => Ok(None),
            id => id.map(Some),
        }
    }

    /// Whether `dir` is a directory with nothing but files of `texts`, or the beginnings of those.  Then
    /// its inode and theirs are added to `own`.
    fn find_own(
        &mut self,
        dir: Id,
        texts: &[Text; TEXTS],
        own: &mut Vec<u32>,
    ) -> Result<bool, &'static str> {
        let (ino, inode) = self.inode(dir)?;
        if !inode.is_dir() {
            return Ok(false);
        }
        let mut found = Vec::new();
        found.push(ino);
        for at in 0..blocks_in(inode.length) * SLOTS {
            let Some(entry) = self.read_entry(&inode, at)? else { continue };
            let file = self.read_used(entry.ino)?;
            let text = texts.iter().find(|(name, ..)| *name == entry.name());
            let Some((_, text, _)) = text.filter(|_| !file.is_dir()) else { return Ok(false) };
            let mut data = [0; 128];
            let len = file.length as usize;
            if file.length > text.len() as u64 || len > data.len() {
                return Ok(false);
            }
            let count = self.read(file.id(entry.ino), 0, &mut data[..len])?;
            if count != len || !text.as_bytes().starts_with(&data[..len]) {
                return Ok(false);
            }
            found.push(entry.ino);
        }
        own.append(&mut found);
        Ok(true)
    }

    /// Remove the directory `dir`, which has only files.
    fn remove_own(&mut self, dir: Id, by: By<'_>) -> Result<(), &'static str> {
        let (_, inode) = self.inode(dir)?;
        for at in 0..blocks_in(inode.length) * SLOTS {
            if let Some(entry) = self.read_entry(&inode, at)? {
                let file = self.read_used(entry.ino)?;
                self.remove(file.id(entry.ino), by)?;
            }
        }
        self.remove(dir, by)
    }

    fn rename(&mut self, id: Id, name: &str, by: By<'_>) -> Result<(), &'static str> {
        self.wstat(id, &Stat { name, ..Stat::unchanged() }, by)
    }

    /// Give the files whose inodes are in the block that starts with the inode `first`.
    #[inline(never)]
    fn take_among(&mut self, first: u32, user: Owner) -> Result<(), &'static str> {
        let at = self.layout.inode_place(first).0;
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        let mut is_changed = false;
        for (ino, bytes) in (first..).zip(block.as_chunks_mut::<INODE_LEN>().0) {
            if !(ROOT_INO..self.layout.inodes).contains(&ino) {
                continue;
            }
            let inode = Inode::decode(bytes, &self.layout)?;
            let mode = inode.mode & !OTHERS_WRITE;
            let given = Inode { uid: user, gid: user, muid: user, mode, ..inode };
            if inode.is_used && given != inode {
                given.encode(bytes);
                is_changed = true;
            }
        }
        if is_changed { self.write_block(at, &block) } else { Ok(()) }
    }

    /// Make the new directory as `name`, and give its path and those of its files.
    fn make_adm(
        &mut self,
        user: &str,
        name: &str,
        by: By<'_>,
    ) -> Result<[Id; 1 + TEXTS], &'static str> {
        let mut made = [self.create(ROOT, name, DMDIR | 0o755, by)?; 1 + TEXTS];
        for ((name, text, mode), at) in texts(user).iter().zip(1..) {
            made[at] = self.create(made[0], name, *mode, by)?;
            self.write(made[at], 0, text.as_bytes(), by)?;
        }
        let keeper = Stat { uid: KEEPER, gid: KEEPER, muid: KEEPER, ..Stat::unchanged() };
        for id in made.into_iter().rev() {
            self.wstat(id, &keeper, by)?;
        }
        Ok(made)
    }

    /// Fail unless each file is the user's, or `adm`'s if it is one of `own`, and closed to others.
    fn check_given(&mut self, user: &str, own: &[Id]) -> Result<(), &'static str> {
        for ino in ROOT_INO..self.layout.inodes {
            let inode = self.read_inode(ino)?;
            let whose = if own.contains(&inode.id(ino)) { KEEPER } else { user };
            let is_right = inode.mode & OTHERS_WRITE == 0
                && [inode.uid, inode.gid, inode.muid].iter().all(|name| name.as_str() == whose);
            if inode.is_used && !is_right {
                return Err(ERR_NOT_GIVEN);
            }
        }
        Ok(())
    }
}

/// The names to try for `name`.
fn names(name: &str) -> impl Iterator<Item = String> {
    (0..NAMES_MAX).map(move |at| if at == 0 { name.into() } else { format!("{name}{at}") })
}

/// The files of the new `/adm` of a machine that is `user`'s.
fn texts(user: &str) -> [Text; TEXTS] {
    [
        ("owner", format!("{user} nologin\n"), 0o644),
        (GROUPS[1], format!("1:{KEEPER}:{KEEPER}:\n2:{user}:{user}:\n"), 0o644),
        ("keys", String::new(), 0o600),
    ]
}
