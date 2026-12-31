//! A disk from before r9 had users is given to one of them, whole and in one step.
//!
//! What such a disk says of its files proves nothing, as anybody could set it.  So each file becomes the
//! user's, whoever had it, and none stays that others may write.  Whoever could write `/adm` could give
//! themselves any group, so an `/adm` that is there is put aside under another name and a new one is
//! made, of a text that is only here.
//!
//! The new `/adm` gets its name last, in one write.  So once the old one is aside, a disk with which
//! this was cut short has none, and it can be done again: what the first time left of its own is
//! removed.  An `/adm` that is there proves nothing by itself, as it may be an old one.

use alloc::{collections::BTreeMap, format, string::String};

use super::*;

/// What the new directory is called until all is in it.
const UNFINISHED: &str = "adm.new";

/// What the old one is called, with a number after it if that is taken.
const OLD: &str = "adm.old";

/// The names that are tried.
const NAMES_MAX: u32 = 1000;

/// The blocks that the new files take, and those by which the root grows with its pointers if it has no
/// place for a name.  What is left of the second after a cut isn't wanted again.
const BLOCKS_WANTED: u32 = 3;
const ROOT_BLOCKS_WANTED: u32 = 3;

/// The file that names the machine's owner.
const TEXT_OWNER: &str = "owner";

/// The directory and what is in it.
const FILES_WANTED: u32 = 1 + TEXTS as u32;
const TEXTS: usize = 3;

/// The error for a user who can't have the disk.
pub const ERR_NOT_OWNER: &str = "the disk can't be given to a user of that name";

/// The error for a disk without room for `/adm`.
pub const ERR_NO_ROOM: &str = "too full: the new /adm takes up to 6 blocks and 4 files, so \
    remove something";

/// The error for a root in which two files have one name, of those that this step uses.
pub const ERR_TWO_NAMES: &str = "two files in the root have one name that begins with adm: serve the \
    disk with -a and rename one";

/// The error for a disk on which all names for the old `/adm` are taken.
pub const ERR_NAMES: &str = "all names from adm.old to adm.old999 are taken: remove one";

/// The error for a disk that isn't as it was written.
pub const ERR_NOT_GIVEN: &str = "the disk isn't right after it was written: a file \
    is another user's or open to others, or /adm isn't what it should be";

/// What [`Fs::hand_over`] does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandOver {
    /// The files and directories of the disk, without those that this step writes.
    pub files: usize,
    /// How many of them are somebody else's until then, or were changed last by somebody else.
    pub others: usize,
    /// How many of them others could write, by their modes.
    pub open: usize,
    /// The directories that those are in, in the order of their paths, and how many are in each.
    pub open_in: Vec<(String, usize)>,
    /// Whether nothing of this is left to do: no file is another's or open to others, and `/adm` is just
    /// what this makes.
    pub is_complete: bool,
    /// The new name of the `/adm` that was there, unless there was nothing of anybody's in it.
    pub old: Option<String>,
}

impl HandOver {
    /// What was done for `user`, or would be, in lines that begin with `start`.
    pub fn describe(&self, start: &str, user: &str, is_done: bool) -> String {
        if self.is_complete && !is_done {
            let files = self.files;
            return format!(
                "{start}all is done: {files} files and directories are {user}'s, and /adm is right\n"
            );
        }
        let [gave, closed, made] = match is_done {
            true => ["gave", "closed", "made"],
            false => ["would give", "would close", "would make"],
        };
        let old = self.old.as_ref();
        let old = old.map_or(String::new(), |old| format!(", and the old one is called /{old}"));
        let HandOver { files, others, open, .. } = self;
        let dirs = if is_done { &[][..] } else { &self.open_in };
        let dirs = dirs.iter().map(|(dir, count)| format!("{start}  {count} in {dir}\n"));
        let dirs: String = dirs.collect();
        format!(
            "{start}{gave} {others} of {files} files and directories to {user}\n\
             {start}{closed} {open} of them that others could write\n{dirs}\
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
    /// Whether that is whole, and `adm`'s with the right modes.
    is_made: bool,
    /// A new directory that was begun, and the name for this one.
    begun: Option<Id>,
    unfinished: String,
    old: String,
    /// The inodes of the files that this wrote before.
    own: Vec<u32>,
    /// Whether the root has a place for one more name.
    has_place: bool,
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
        let is_whole = self.look_up(GROUPS[0])? == Some(own[0])
            && self.is_made(own[0], user)?
            && matches!(self.find_groups()?, (Some(_), true));
        if is_whole { Ok(plan) } else { Err(ERR_NOT_GIVEN) }
    }

    fn plan(&mut self, user: &str) -> Result<(Found, HandOver), &'static str> {
        if !fileserver::is_user(user) || user == KEEPER {
            return Err(ERR_NOT_OWNER);
        }
        let found = self.find_adm(user)?;
        let mut plan = HandOver::default();
        let (mut free, mut blocks) = (0, self.free);
        let mut open_in = BTreeMap::new();
        self.each_inode(|ino, inode| {
            if !inode.is_used {
                free += 1;
            } else if found.own.contains(&ino) {
                free += 1;
                blocks += blocks_in(inode.length);
            } else {
                let is_users = |name: &Owner| name.as_str() == user;
                plan.files += 1;
                plan.others +=
                    usize::from(![inode.uid, inode.gid, inode.muid].iter().all(is_users));
                if inode.mode & OTHERS_WRITE != 0 {
                    plan.open += 1;
                    let parent = if ino == ROOT_INO { ROOT_INO } else { inode.parent };
                    *open_in.entry(parent).or_insert(0) += 1;
                }
            }
            Ok(())
        })?;
        let wanted = BLOCKS_WANTED + if found.has_place { 0 } else { ROOT_BLOCKS_WANTED };
        if free < FILES_WANTED || blocks < wanted {
            return Err(ERR_NO_ROOM);
        }
        let mut lost = 0;
        for (dir, count) in open_in {
            match self.path_of(dir) {
                Ok(path) => plan.open_in.push((path, count)),
                Err(_) => lost += count,
            }
        }
        if lost > 0 {
            plan.open_in.push((LOST.into(), lost));
        }
        plan.open_in.sort();
        plan.is_complete =
            found.is_made && found.begun.is_none() && (plan.others, plan.open) == (0, 0);
        plan.old = found.adm.filter(|&(_, is_own)| !is_own).map(|_| found.old.clone());
        Ok((found, plan))
    }

    fn find_adm(&mut self, user: &str) -> Result<Found, &'static str> {
        let has_place = self.look_at_root()?;
        let mut own = Vec::new();
        let adm = match self.look_up(GROUPS[0])? {
            Some(id) => Some((id, self.find_own(id, user, &mut own)?)),
            None => None,
        };
        let is_made = match adm {
            Some((id, true)) => self.is_made(id, user)?,
            _ => false,
        };
        let (mut begun, mut unfinished) = (None, None);
        for name in names(UNFINISHED) {
            begun = self.look_up(&name)?;
            let is_free = match begun {
                Some(id) => self.find_own(id, user, &mut own)?,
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
        let (unfinished, old) = (unfinished.ok_or(ERR_NAMES)?, old.ok_or(ERR_NAMES)?);
        let has_place = has_place || begun.is_some() || adm.is_some_and(|(_, is_own)| is_own);
        Ok(Found { adm, is_made, begun, unfinished, old, own, has_place })
    }

    /// Fail if two entries of the root have one name that begins as [`GROUPS`] does, which no change of
    /// a file makes, and give whether there is a place for one more name.  One in a hole doesn't
    /// count, as that would need a block.
    fn look_at_root(&mut self) -> Result<bool, &'static str> {
        let root = self.read_inode(ROOT_INO)?;
        let mut has_place = false;
        for block in 0..blocks_in(root.length) {
            let mut names = 0;
            for at in block * SLOTS..(block + 1) * SLOTS {
                let Some(entry) = self.read_entry(&root, at)? else { continue };
                names += 1;
                let name = entry.name();
                if name.starts_with(GROUPS[0])
                    && self
                        .find(&root, Want::Name(name))?
                        .entry
                        .is_none_or(|(first, _)| first != at)
                {
                    return Err(ERR_TWO_NAMES);
                }
            }
            let is_there = self.lookup(&root, block, &mut [0; BLOCK])? != 0;
            has_place |= is_there && names < SLOTS;
        }
        Ok(has_place)
    }

    /// The path of the directory with the inode `ino`.  A cut can leave a file whose directory is gone,
    /// and then there is none.
    fn path_of(&mut self, mut ino: u32) -> Result<String, &'static str> {
        let mut path = String::new();
        for _ in 0..self.layout.inodes {
            if ino == ROOT_INO {
                return Ok(if path.is_empty() { "/".into() } else { path });
            }
            let parent = self.read_used(ino)?.parent;
            let above = self.read_used(parent)?;
            let (_, entry) = self.find_ino(&above, ino)?;
            path = format!("/{}{path}", entry.name());
            ino = parent;
        }
        Err(ERR_DAMAGED)
    }

    /// The file `name` of the root, if there is one.
    fn look_up(&mut self, name: &str) -> Result<Option<Id>, &'static str> {
        self.look_in(ROOT, name)
    }

    fn look_in(&mut self, dir: Id, name: &str) -> Result<Option<Id>, &'static str> {
        match self.walk(dir, name) {
            Err(ERR_NOENT) => Ok(None),
            id => id.map(Some),
        }
    }

    /// Whether `dir`, which has nothing but what this writes, has all of it for `user`, as `adm`'s and
    /// with the modes that this gives.
    fn is_made(&mut self, dir: Id, user: &str) -> Result<bool, &'static str> {
        let (_, inode) = self.inode(dir)?;
        let mut count = 0;
        for at in 0..blocks_in(inode.length) * SLOTS {
            count += usize::from(self.read_entry(&inode, at)?.is_some());
        }
        let mut is_right = self.is_keepers(dir, DMDIR | 0o755)? && count == texts(user).len();
        for (name, text, mode) in texts(user) {
            let Some(id) = self.look_in(dir, name)? else { return Ok(false) };
            let mut data = [0; 128];
            let len = self.read(id, 0, &mut data)?;
            is_right &= data[..len] == *text.as_bytes() && self.is_keepers(id, mode)?;
        }
        Ok(is_right)
    }

    /// Whether the file is `adm`'s in each way, with just this mode.
    fn is_keepers(&mut self, id: Id, mode: u32) -> Result<bool, &'static str> {
        let (_, inode) = self.inode(id)?;
        let is_whose =
            [inode.uid, inode.gid, inode.muid].iter().all(|name| name.as_str() == KEEPER);
        Ok(is_whose && inode.mode == mode)
    }

    /// Whether `dir` is a directory with nothing but what this writes, for `user` or whoever its file of
    /// the machine's owner names, or the beginnings of that.  Then its inode and those of its files are
    /// added to `own`.  What can't be read isn't.
    fn find_own(&mut self, dir: Id, user: &str, own: &mut Vec<u32>) -> Result<bool, &'static str> {
        let (ino, inode) = self.inode(dir)?;
        if !inode.is_dir() {
            return Ok(false);
        }
        let mut data = [0; 128];
        let named = match self.walk(dir, TEXT_OWNER) {
            Ok(id) => self.read(id, 0, &mut data).unwrap_or(0),
            Err(_) => 0,
        };
        let named = core::str::from_utf8(&data[..named]).ok().and_then(|text| text.split_once(' '));
        let named = named.map(|(name, _)| name).filter(|name| fileserver::is_user(name));
        let texts = texts(named.unwrap_or(user));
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
            let count = self.read(file.id(entry.ino), 0, &mut data[..len]);
            if count != Ok(len) || !text.as_bytes().starts_with(&data[..len]) {
                return Ok(false);
            }
            found.push(entry.ino);
        }
        own.append(&mut found);
        Ok(true)
    }

    /// Remove the directory `dir`, which has only files.  The one that says whose they are goes last, so
    /// that [`find_own`](Fs::find_own) knows the rest after a cut.
    fn remove_own(&mut self, dir: Id, by: By<'_>) -> Result<(), &'static str> {
        let (_, inode) = self.inode(dir)?;
        for is_owner in [false, true] {
            for at in 0..blocks_in(inode.length) * SLOTS {
                let Some(entry) = self.read_entry(&inode, at)? else { continue };
                if (entry.name() == TEXT_OWNER) == is_owner {
                    let file = self.read_used(entry.ino)?;
                    self.remove(file.id(entry.ino), by)?;
                }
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
        self.each_inode(|ino, inode| {
            let whose = if own.contains(&inode.id(ino)) { KEEPER } else { user };
            let is_right = inode.mode & OTHERS_WRITE == 0
                && [inode.uid, inode.gid, inode.muid].iter().all(|name| name.as_str() == whose);
            if inode.is_used && !is_right { Err(ERR_NOT_GIVEN) } else { Ok(()) }
        })
    }

    /// Do `f` with each inode and its number, by one read for each block of them.
    fn each_inode(
        &mut self,
        mut f: impl FnMut(u32, &Inode) -> Result<(), &'static str>,
    ) -> Result<(), &'static str> {
        let mut block = [0; BLOCK];
        for first in (0..self.layout.inodes).step_by(BLOCK / INODE_LEN) {
            self.dev.read(self.layout.inode_place(first).0, &mut block)?;
            for (ino, bytes) in (first..).zip(block.as_chunks::<INODE_LEN>().0) {
                if (ROOT_INO..self.layout.inodes).contains(&ino) {
                    f(ino, &Inode::decode(bytes, &self.layout)?)?;
                }
            }
        }
        Ok(())
    }
}

/// The names to try for `name`.
fn names(name: &str) -> impl Iterator<Item = String> {
    (0..NAMES_MAX).map(move |at| if at == 0 { name.into() } else { format!("{name}{at}") })
}

/// Where files are whose directory is gone.
const LOST: &str = "no directory";

/// The files of the new `/adm` of a machine that is `user`'s.
fn texts(user: &str) -> [Text; TEXTS] {
    [
        (TEXT_OWNER, format!("{user} nologin\n"), 0o644),
        (GROUPS[1], format!("1:{KEEPER}:{KEEPER}:\n2:{user}:{user}:\n"), 0o644),
        ("keys", String::new(), 0o600),
    ]
}
