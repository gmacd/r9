//! The files and directories, each known by the path number of its qid.

use alloc::{format, vec::Vec};

use fileserver::{Attributes, By, ERR_NOMEM, Groups, Id, Name};
use ninep::{DMAPPEND, DMDIR, DMTMP, Qid, Stat};

mod handover;

pub use handover::{ERR_NAMES, ERR_NO_ROOM, ERR_NOT_GIVEN, ERR_NOT_OWNER, ERR_TWO_NAMES, HandOver};

use crate::file::Bitmap;
use crate::layout::*;
use crate::*;

/// The root directory.
pub const ROOT: Id = ROOT_INO as Id;

/// The most files open at once.
pub const NOPEN: usize = 256;

/// The seconds after which the time of the last access is written anew though nothing has changed.
const DAY: u32 = 24 * 60 * 60;

/// What [`Fs::settle`] has done, with the name of the file.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Settled<'a> {
    /// The old file has its name again.
    Back(&'a str),
    /// A new file that was not in its place is gone.
    Removed(&'a str),
    /// The new file of this name, which may be the only copy, was kept.
    Kept(&'a str),
}

/// The file that lists the users and groups, by the names on the way to it.
const GROUPS: [&str; 2] = ["adm", "users"];

/// The most bytes that it may have.
pub const GROUPS_MAX: usize = 64 * 1024;

/// What is said of a list of users and groups that is no text, or too long.
pub const ERR_GROUPS: &str = "/adm/users: not used, as it is no text of up to 64 kilobytes";

/// What is said when others could have changed the list, or removed it.
pub const ERR_OPEN_GROUPS: &str = "/adm/users: nobody leads a group, as others could have \
    changed the list: the root, /adm and the list must not be writable by group or others, \
    and must be adm's or the root's owner's, as must the last change of the list. \
    Read the list before you mend that: a touch or an edit accepts what is in it";

/// What is said when there is no list, and others could have removed it.
pub const ERR_NO_GROUPS: &str = "/adm/users: nobody leads a group, as there is no list and others \
    could have removed it: the root, and /adm if it is there, must not be writable by group or \
    others, and must be adm's or the root's owner's";

/// What is said of a list on a disk that is damaged there.
pub const ERR_LOST_GROUPS: &str = "/adm/users: not used, as the disk is damaged there";

/// What is said when the list can't be read now.
pub const ERR_OLD_GROUPS: &str = "/adm/users: can't be read now, so no change of it counts";

/// The error for a list that was put aside for a new one, which has not come yet.
pub const ERR_ASIDE_GROUPS: &str = "/adm/users: put aside for a new one that didn't come: -r gives \
    it back";

/// The bits of a mode that let others than the owner write a file.
const OTHERS_WRITE: u32 = 0o022;

/// Who changed a file last while two have a part in its text.
const NOBODY: &str = "none";

/// Whose the list of users may be besides the root's owner.
const KEEPER: &str = "adm";

/// A file that `count` fids have open, and whether it has been removed since.
#[derive(Clone, Copy)]
pub(crate) struct Open {
    id: Id,
    count: u32,
    is_removed: bool,
}

/// What [`Fs::find`] looks for in a directory.
enum Want<'a> {
    Name(&'a str),
    Ino(u32),
    Any,
}

/// What [`Fs::find`] found: the entry and its slot, and else a slot for a new one.
struct Found {
    entry: Option<(u32, Entry)>,
    room: u32,
}

/// The file system on the device `D`.  A change that has returned is on the disk.
///
/// Blocks are read to the stack, and an operation has no more than two there at once: a
/// function with one of its own is not inlined, so that those called in turn share the
/// room.  This is two blocks itself, and `mount` returns it by value.
///
/// The permissions of files are kept but not enforced, and the same goes for the mode
/// bit that lets one fid at a time open a file.
pub struct Fs<D> {
    pub(crate) dev: D,
    pub(crate) layout: Layout,
    pub(crate) bitmap: Bitmap,
    pub(crate) free: u32,
    pub(crate) next_block: u32,
    next_ino: u32,
    opens: [Open; NOPEN],
    pub(crate) is_stopped: bool,
    is_read_only: bool,
    /// Whether the write that goes on has changed what the file had before: its bytes, or a block
    /// of its pointers.
    pub(crate) must_undo: bool,
    /// The list of groups that [`new_groups`](Fs::new_groups) gave last, if there was one, and
    /// whether it was trusted.
    pub(crate) known_groups: Option<(Option<Qid>, bool)>,
    /// What was wrong with it at the last look.
    wrong_groups: Option<&'static str>,
    report: fn(&str),
}

/// Make an empty file system that takes all of `dev`, in place of what is there.  The
/// root belongs to the user of `by` and that user's group.
pub fn format<D: Device>(dev: &mut D, by: By<'_>) -> Result<Layout, &'static str> {
    let layout = Layout::new(dev.count())?;
    let user = owner(by.uid)?;
    let mut block = [0; BLOCK];
    dev.write(SUPER, &block)?;
    dev.write(layout.copy(), &block)?;
    dev.flush()?;
    for at in BITMAP..layout.table {
        let first = (at - BITMAP) * BITS;
        block.fill(0xff);
        for free in first.max(layout.data)..first.saturating_add(BITS).min(layout.copy()) {
            let bit = free - first;
            block[bit as usize / 8] ^= 1 << (bit % 8);
        }
        dev.write(at, &block)?;
    }
    block.fill(0);
    let root = Inode {
        mode: DMDIR | 0o755,
        is_used: true,
        atime: by.time,
        mtime: by.time,
        parent: ROOT_INO,
        uid: user,
        gid: user,
        muid: user,
        ..Inode::free(0)
    };
    let (_, start) = layout.inode_place(ROOT_INO);
    root.encode(&mut block[start..start + INODE_LEN]);
    for at in layout.table..layout.data {
        dev.write(at, &block)?;
        block.fill(0);
    }
    dev.flush()?;
    layout.encode_to(&mut block);
    dev.write(layout.copy(), &block)?;
    dev.flush()?;
    dev.write(SUPER, &block)?;
    dev.flush()?;
    Ok(layout)
}

/// The layout that the superblocks of `dev` give, and which of the two are good.
#[inline(never)]
pub(crate) fn read_layout<D: Device>(dev: &mut D) -> Result<(Layout, [bool; 2]), &'static str> {
    let count = dev.count();
    if count < BLOCKS_MIN {
        return Err(ERR_FORMAT);
    }
    let mut block = [0; BLOCK];
    dev.read(SUPER, &mut block)?;
    match Layout::decode(&block, count) {
        Ok(layout) => {
            dev.read(layout.copy(), &mut block)?;
            Ok((layout, [true, layout.is_encoded(&block)]))
        }
        Err(err) => {
            let is_cut = Layout::decode(&block, u32::MAX).is_ok();
            dev.read(count - 1, &mut block)?;
            match Layout::decode(&block, count) {
                Ok(layout) if layout.blocks == count => Ok((layout, [false, true])),
                _ => Err(if is_cut { ERR_CUT } else { err }),
            }
        }
    }
}

impl<D: Device> Fs<D> {
    /// The file system that is on `dev`.
    pub fn mount(mut dev: D) -> Result<Fs<D>, &'static str> {
        let (layout, _) = read_layout(&mut dev)?;
        let mut fs = Fs {
            dev,
            layout,
            bitmap: Bitmap::EMPTY,
            free: 0,
            next_block: layout.data,
            next_ino: ROOT_INO,
            opens: [Open { id: 0, count: 0, is_removed: false }; NOPEN],
            is_stopped: false,
            is_read_only: false,
            must_undo: false,
            known_groups: None,
            wrong_groups: None,
            report: |_| (),
        };
        fs.free = fs.count_free()?;
        Ok(fs)
    }

    /// Refuse all changes from now on, but that the time a file was last read is not kept is no
    /// error.
    pub fn read_only(mut self) -> Fs<D> {
        self.is_read_only = true;
        self
    }

    fn check_writable(&self) -> Result<(), &'static str> {
        if self.is_read_only { Err(ERR_READONLY) } else { Ok(()) }
    }

    /// Give the device back.
    pub fn into_device(self) -> D {
        self.dev
    }

    /// The device, which nothing but this file system may change.
    pub fn device_mut(&mut self) -> &mut D {
        &mut self.dev
    }

    /// Where the parts of the disk are.
    pub fn layout(&self) -> Layout {
        self.layout
    }

    /// How many blocks no file has.
    pub fn free_blocks(&self) -> u32 {
        self.free
    }

    /// Write a block, or fail when a write has failed before.
    pub(crate) fn write_block(&mut self, at: u32, data: &Block) -> Result<(), &'static str> {
        if self.is_stopped {
            return Err(ERR_STOPPED);
        }
        self.dev.write(at, data).inspect_err(|_| self.is_stopped = true)
    }

    /// Wait until all that was written is safe.  Once that failed it always does, as a disk may say
    /// only once that it lost a write.
    pub fn flush(&mut self) -> Result<(), &'static str> {
        if self.is_stopped {
            return Err(ERR_STOPPED);
        }
        self.dev.flush().inspect_err(|_| self.is_stopped = true)
    }

    #[inline(never)]
    fn read_inode(&mut self, ino: u32) -> Result<Inode, &'static str> {
        let (at, start) = self.layout.inode_place(ino);
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        Inode::decode(&block[start..start + INODE_LEN], &self.layout)
    }

    /// The inode `ino`, which another block says is of a file.
    fn read_used(&mut self, ino: u32) -> Result<Inode, &'static str> {
        let inode = self.read_inode(ino)?;
        if inode.is_used { Ok(inode) } else { Err(ERR_DAMAGED) }
    }

    #[inline(never)]
    pub(crate) fn write_inode(&mut self, ino: u32, inode: &Inode) -> Result<(), &'static str> {
        let (at, start) = self.layout.inode_place(ino);
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        inode.encode(&mut block[start..start + INODE_LEN]);
        self.write_block(at, &block)
    }

    /// The number of a free inode, and its next generation.
    #[inline(never)]
    fn find_inode(&mut self) -> Result<(u32, u32), &'static str> {
        let mut block = [0; BLOCK];
        let mut loaded = 0;
        for _ in 0..self.layout.inodes {
            let ino = self.next_ino;
            self.next_ino = if ino + 1 < self.layout.inodes { ino + 1 } else { ROOT_INO };
            let (at, start) = self.layout.inode_place(ino);
            if at != loaded {
                self.dev.read(at, &mut block)?;
                loaded = at;
            }
            let inode = Inode::decode(&block[start..start + INODE_LEN], &self.layout);
            if let Ok(Inode { is_used: false, generation, .. }) = inode {
                return Ok((ino, generation.wrapping_add(1)));
            }
        }
        Err(ERR_FULL)
    }

    /// Have `report` told what is wrong with the list of groups, once until that is another thing or
    /// nothing.
    pub fn set_report(&mut self, report: fn(&str)) {
        self.report = report;
    }

    /// The groups of `/adm/users`, or `None` when it hasn't changed since this gave them last, and the
    /// default without that file.  They are [unknown](Groups::unknown) when the list can't be used,
    /// or when somebody could have changed or removed it who is neither `adm` nor the owner of the
    /// root.  That goes by owners and modes, so it says nothing of what was done to the disk while
    /// it was served without checks.  While the list is replaced this fails, and what was known counts.
    pub fn new_groups(&mut self) -> Result<Option<Groups>, &'static str> {
        let (found, groups) = match self.find_groups() {
            Ok(found)
                if self.known_groups == Some(found)
                    && self.wrong_groups != Some(ERR_OLD_GROUPS) =>
            {
                return Ok(None);
            }
            Ok(found @ (None, false)) => (Some(found), Err(ERR_NO_GROUPS)),
            Ok(found @ (_, false)) => (Some(found), Err(ERR_OPEN_GROUPS)),
            Ok(found @ (None, true)) => (Some(found), Ok(Groups::default())),
            Ok(found @ (Some(qid), true)) => (Some(found), self.read_groups(qid.path)),
            Err(err) => (None, Err(err)),
        };
        let (wrong, groups) = match groups {
            Ok(groups) => (None, Ok(groups)),
            Err(ERR_GROUPS | ERR_ISDIR) => (Some(ERR_GROUPS), Ok(Groups::unknown())),
            Err(err @ (ERR_OPEN_GROUPS | ERR_NO_GROUPS)) => (Some(err), Ok(Groups::unknown())),
            Err(ERR_DAMAGED) => (Some(ERR_LOST_GROUPS), Ok(Groups::unknown())),
            Err(err) => (Some(ERR_OLD_GROUPS), Err(err)),
        };
        if let Some(wrong) = wrong.filter(|_| self.wrong_groups != wrong) {
            (self.report)(wrong);
        }
        self.wrong_groups = wrong;
        let groups = groups?;
        self.known_groups = found;
        Ok(Some(groups))
    }

    /// The qid of the list of groups, if there is one, and whether only `adm` and the owner of the root
    /// can have changed or removed it, by the owners and modes that are there now.
    fn find_groups(&mut self) -> Result<(Option<Qid>, bool), &'static str> {
        let root = self.attributes(ROOT)?;
        let is_closed = |file: &Attributes| file.mode & OTHERS_WRITE == 0;
        let is_keeper = |name: &Name| {
            fileserver::is_user(name.as_str())
                && [KEEPER, root.uid.as_str()].contains(&name.as_str())
        };
        let mut is_trusted = is_closed(&root) && is_keeper(&root.uid);
        let mut last = root;
        for name in GROUPS {
            let id = match self.walk(last.qid.path, name) {
                Err(ERR_NOENT) if is_trusted && self.is_aside(last.qid.path, name)? => {
                    return Err(ERR_ASIDE_GROUPS);
                }
                Err(ERR_NOENT | ERR_NOTDIR) => return Ok((None, is_trusted)),
                id => id?,
            };
            last = self.attributes(id)?;
            is_trusted &= is_closed(&last) && is_keeper(&last.uid);
        }
        Ok((Some(last.qid), is_trusted && is_keeper(&last.muid)))
    }

    /// Whether the file `name` of the directory `dir` was put aside while another takes its place.
    fn is_aside(&mut self, dir: Id, name: &str) -> Result<bool, &'static str> {
        match self.walk(dir, &format!("{name}{ASIDE}")) {
            Err(ERR_NOENT) => Ok(false),
            aside => aside.map(|_| true),
        }
    }

    /// The groups that the file `id` lists.
    fn read_groups(&mut self, id: Id) -> Result<Groups, &'static str> {
        let len = self.file(id)?.1.length;
        let len = usize::try_from(len).ok().filter(|&len| len <= GROUPS_MAX).ok_or(ERR_GROUPS)?;
        let mut text = Vec::new();
        text.try_reserve_exact(len).map_err(|_| ERR_NOMEM)?;
        text.resize(len, 0);
        let mut at = 0;
        while at < len {
            match self.read(id, at as u64, &mut text[at..])? {
                0 => return Err(ERR_DAMAGED),
                count => at += count,
            }
        }
        Groups::new(core::str::from_utf8(&text).map_err(|_| ERR_GROUPS)?)
    }

    /// Have all files that belong to a user or group of `from` belong to `to`, which must be a name
    /// that somebody can have, and return how many those were.  Who changed a file last stays.  When this is cut short some have been given,
    /// and it can be done again.
    pub fn give(&mut self, from: &[&str], to: &str) -> Result<usize, &'static str> {
        self.check_writable()?;
        let to = Some(to).filter(|to| fileserver::is_user(to)).ok_or(ERR_BADOWNER)?;
        let to = owner(to)?;
        let mut given = 0;
        for first in (0..self.layout.inodes).step_by(BLOCK / INODE_LEN) {
            given += self.give_among(first, from, to)?;
        }
        self.flush()?;
        Ok(given)
    }

    /// Do [`give`](Fs::give) for the inodes of the block that starts with the inode `first`.
    #[inline(never)]
    fn give_among(&mut self, first: u32, from: &[&str], to: Owner) -> Result<usize, &'static str> {
        let at = self.layout.inode_place(first).0;
        let mut block = [0; BLOCK];
        self.dev.read(at, &mut block)?;
        let mut given = 0;
        for (ino, bytes) in (first..).zip(block.as_chunks_mut::<INODE_LEN>().0) {
            if !(ROOT_INO..self.layout.inodes).contains(&ino) {
                continue;
            }
            let mut inode = Inode::decode(bytes, &self.layout)?;
            let mut is_given = false;
            for owner in [&mut inode.uid, &mut inode.gid] {
                if inode.is_used && from.contains(&owner.as_str()) && owner.as_str() != to.as_str()
                {
                    (*owner, is_given) = (to, true);
                }
            }
            if is_given {
                inode.encode(bytes);
                given += 1;
            }
        }
        if given > 0 {
            self.write_block(at, &block)?;
        }
        Ok(given)
    }

    /// The inode of the file `id`, and its number.
    fn inode(&mut self, id: Id) -> Result<(u32, Inode), &'static str> {
        let ino = id as u32;
        if !(ROOT_INO..self.layout.inodes).contains(&ino) {
            return Err(ERR_GONE);
        }
        let inode = self.read_inode(ino)?;
        if inode.is_used && inode.id(ino) == id { Ok((ino, inode)) } else { Err(ERR_GONE) }
    }

    /// The inode of the file `id`, which must not be a directory, and its number.
    fn file(&mut self, id: Id) -> Result<(u32, Inode), &'static str> {
        let (ino, inode) = self.inode(id)?;
        if inode.is_dir() { Err(ERR_ISDIR) } else { Ok((ino, inode)) }
    }

    fn opened(&mut self, id: Id) -> Option<&mut Open> {
        self.opens.iter_mut().find(|open| open.count > 0 && open.id == id)
    }

    fn is_removed(&mut self, id: Id) -> bool {
        self.opened(id).is_some_and(|open| open.is_removed)
    }

    /// The directory that holds `id`, or an error when it has been removed.
    pub fn parent(&mut self, id: Id) -> Result<Id, &'static str> {
        let (_, inode) = self.inode(id)?;
        if self.is_removed(id) {
            return Err(ERR_GONE);
        }
        Ok(self.read_used(inode.parent)?.id(inode.parent))
    }

    pub fn is_dir(&mut self, id: Id) -> Result<bool, &'static str> {
        Ok(self.inode(id)?.1.is_dir())
    }

    /// The mode, as in a stat record.
    pub fn mode(&mut self, id: Id) -> Result<u32, &'static str> {
        Ok(self.inode(id)?.1.mode)
    }

    /// What the file `id` is.  The length of a directory is 0, as in its stat.
    pub fn attributes(&mut self, id: Id) -> Result<Attributes, &'static str> {
        let (_, inode) = self.inode(id)?;
        let name = |owner: &Owner| Name::new(owner.as_str());
        Ok(Attributes {
            qid: self.qid_of(id, &inode),
            mode: inode.mode,
            atime: inode.atime,
            mtime: inode.mtime,
            length: if inode.is_dir() { 0 } else { inode.length },
            uid: name(&inode.uid)?,
            gid: name(&inode.gid)?,
            muid: name(&inode.muid)?,
        })
    }

    /// The qid, whose version is 0 once all changes have ended.  Contents may have changed
    /// then without a version that says so.
    pub fn qid(&mut self, id: Id) -> Result<Qid, &'static str> {
        let inode = self.inode(id)?.1;
        Ok(self.qid_of(id, &inode))
    }

    fn qid_of(&self, id: Id, inode: &Inode) -> Qid {
        let version = if self.is_stopped { 0 } else { inode.version };
        Qid { path: id, version, ty: (inode.mode >> 24) as u8 }
    }

    /// Look through the slots of the directory `dir`.
    #[inline(never)]
    fn find(&mut self, dir: &Inode, want: Want<'_>) -> Result<Found, &'static str> {
        let mut block = [0; BLOCK];
        let mut room = None;
        for index in 0..blocks_in(dir.length) {
            self.read_file_block(dir, index, &mut block)?;
            for slot in 0..SLOTS {
                let at = index * SLOTS + slot;
                let Some(entry) = Entry::decode(&block, slot, &self.layout)? else {
                    room = room.or(Some(at));
                    continue;
                };
                let is_wanted = match want {
                    Want::Name(name) => entry.name() == name,
                    Want::Ino(ino) => entry.ino == ino,
                    Want::Any => true,
                };
                if is_wanted {
                    return Ok(Found { entry: Some((at, entry)), room: at });
                }
            }
        }
        Ok(Found { entry: None, room: room.unwrap_or(blocks_in(dir.length) * SLOTS) })
    }

    /// The slot and the entry of the inode `ino` in its directory `dir`.
    fn find_ino(&mut self, dir: &Inode, ino: u32) -> Result<(u32, Entry), &'static str> {
        self.find(dir, Want::Ino(ino))?.entry.ok_or(ERR_DAMAGED)
    }

    /// Write the slot `slot` of the directory `dir`, whose inode is then to be written.
    fn store_slot(
        &mut self,
        dir: &mut Inode,
        slot: u32,
        bytes: &[u8; SLOT_LEN],
    ) -> Result<(), &'static str> {
        let within = (slot % SLOTS) as usize * SLOT_LEN;
        let offset = (slot / SLOTS) as u64 * BLOCK as u64 + within as u64;
        self.make_room(dir, offset, bytes.len())?;
        self.store(dir, offset, bytes)?;
        dir.length = dir.length.next_multiple_of(BLOCK as u64);
        Ok(())
    }

    /// The file `name` leads to from the directory `dir`, where `..` is the directory
    /// above, and the root's is itself.
    pub fn walk(&mut self, dir: Id, name: &str) -> Result<Id, &'static str> {
        let above = self.parent(dir)?;
        let (_, inode) = self.inode(dir)?;
        if !inode.is_dir() {
            return Err(ERR_NOTDIR);
        }
        if name == ".." {
            return Ok(above);
        }
        let (_, entry) = self.find(&inode, Want::Name(name))?.entry.ok_or(ERR_NOENT)?;
        Ok(self.read_used(entry.ino)?.id(entry.ino))
    }

    /// Fail unless the directory `dir` can have a new file called `name`.
    fn check_new_name(&mut self, dir: Id, name: &str) -> Result<(), &'static str> {
        check_name(name)?;
        match self.walk(dir, name) {
            Ok(_) => Err(ERR_EXISTS),
            Err(ERR_NOENT) => Ok(()),
            Err(err) => Err(err),
        }
    }

    /// Make an empty file in the directory `dir`, or a directory when `mode` has
    /// [`DMDIR`].  It belongs to the user of `by` and the group of `dir`.
    pub fn create(
        &mut self,
        dir: Id,
        name: &str,
        mode: u32,
        by: By<'_>,
    ) -> Result<Id, &'static str> {
        self.check_writable()?;
        self.check_new_name(dir, name)?;
        if mode & !(DMDIR | MODES) != 0 {
            return Err(ERR_BADMODE);
        }
        let user = owner(by.uid)?;
        let (parent, mut above) = self.inode(dir)?;
        let slot = self.find(&above, Want::Name(name))?.room;
        if slot / SLOTS >= FILE_BLOCKS {
            return Err(ERR_FULL);
        }
        self.check_room(&above, slot / SLOTS, slot / SLOTS)?;
        let (ino, generation) = self.find_inode()?;
        let inode = Inode {
            mode,
            is_used: true,
            atime: by.time,
            mtime: by.time,
            parent,
            uid: user,
            gid: above.gid,
            muid: user,
            ..Inode::free(generation)
        };
        self.write_inode(ino, &inode)?;
        self.store_slot(&mut above, slot, &Entry::new(ino, name)?.encode())?;
        touch(&mut above, user, by.time);
        self.write_inode(parent, &above)?;
        self.flush()?;
        Ok(inode.id(ino))
    }

    /// Take the file `id` out of its directory, and free it unless it is open.
    pub fn remove(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str> {
        self.check_writable()?;
        self.parent(id)?;
        if id == ROOT {
            return Err(ERR_ROOT);
        }
        let (ino, mut inode) = self.inode(id)?;
        if inode.is_dir() && self.find(&inode, Want::Any)?.entry.is_some() {
            return Err(ERR_NOTEMPTY);
        }
        let user = owner(by.uid)?;
        let parent = inode.parent;
        let mut above = self.read_used(parent)?;
        let (slot, _) = self.find_ino(&above, ino)?;
        self.store_slot(&mut above, slot, &[0; SLOT_LEN])?;
        match self.opened(id) {
            Some(open) => open.is_removed = true,
            None => self.free_file(ino, &mut inode)?,
        }
        touch(&mut above, user, by.time);
        self.write_inode(parent, &above)?;
        self.flush()
    }

    /// Free the inode `ino`, which no directory has, and its blocks.
    fn free_file(&mut self, ino: u32, inode: &mut Inode) -> Result<(), &'static str> {
        inode.is_used = false;
        self.resize(ino, inode, 0)
    }

    /// Note that one more fid has the file `id` open.  A file that is open can be used
    /// after it is removed, until as many calls of [`close`](Fs::close).
    pub fn open(&mut self, id: Id) -> Result<(), &'static str> {
        self.parent(id)?;
        if let Some(open) = self.opened(id) {
            open.count += 1;
            return Ok(());
        }
        *self.find_open_room()? = Open { id, count: 1, is_removed: false };
        Ok(())
    }

    /// The place for one more open file.
    pub(crate) fn find_open_room(&mut self) -> Result<&mut Open, &'static str> {
        self.opens.iter_mut().find(|open| open.count == 0).ok_or(ERR_TOOMANY)
    }

    /// Note that one fid fewer has the file `id` open, and free the file when it has
    /// been removed and that was the last.
    pub fn close(&mut self, id: Id) -> Result<(), &'static str> {
        let Some(open) = self.opened(id) else { return Ok(()) };
        open.count -= 1;
        if open.count > 0 || !open.is_removed {
            return Ok(());
        }
        let (ino, mut inode) = self.inode(id)?;
        self.free_file(ino, &mut inode)?;
        self.flush()
    }

    /// Fill `buf` with the bytes of the file `id` at `offset`, and give how many there
    /// are: none at its end or past it.
    pub fn read(&mut self, id: Id, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let (_, inode) = self.file(id)?;
        let left = inode.length.saturating_sub(offset);
        let count = usize::try_from(left).unwrap_or(usize::MAX).min(buf.len());
        let mut block = [0; BLOCK];
        let mut done = 0;
        while done < count {
            let at = offset + done as u64;
            let start = (at % BLOCK as u64) as usize;
            let len = (count - done).min(BLOCK - start);
            self.read_file_block(&inode, (at / BLOCK as u64) as u32, &mut block)?;
            buf[done..done + len].copy_from_slice(&block[start..start + len]);
            done += len;
        }
        Ok(count)
    }

    /// Write all of `data` to the file `id` at `offset`, with zeros before it when that
    /// is past the end, or at the end when the file is one to append to.  Writing
    /// nothing changes nothing.  After an error some of what the file had may be written
    /// over, for which its version is raised.  What was written after its end is taken out again,
    /// and when that fails too, all changes end.
    ///
    /// A text of somebody else's is nobody's before it is written over, and the writer's once that is
    /// done.  So a power cut or an error never leaves the text of one in the name of the other.
    pub fn write(
        &mut self,
        id: Id,
        offset: u64,
        data: &[u8],
        by: By<'_>,
    ) -> Result<(), &'static str> {
        self.check_writable()?;
        let check_end = |offset: u64| {
            let end = offset.checked_add(data.len() as u64);
            end.filter(|&end| end <= FILE_MAX).ok_or(ERR_FILEMAX)
        };
        let (ino, mut inode) = self.file(id)?;
        let offset = if inode.mode & DMAPPEND != 0 { inode.length } else { offset };
        check_end(offset)?;
        if data.is_empty() {
            return Ok(());
        }
        let user = owner(by.uid)?;
        self.make_room(&inode, offset, data.len())?;
        if user != inode.muid && offset < inode.length {
            inode.muid = owner(NOBODY)?;
            self.write_inode(ino, &inode)?;
            self.flush()?;
        }
        let mut old = inode;
        self.must_undo = false;
        let stored = self.store(&mut inode, offset, data).and_then(|()| {
            touch(&mut inode, user, by.time);
            self.write_inode(ino, &inode)
        });
        if stored.is_err() {
            let is_same = user == old.muid;
            touch(&mut old, if is_same { user } else { owner(NOBODY)? }, by.time);
            let is_undone = self.end_at_length(ino, &mut old).is_ok();
            self.is_stopped |= self.must_undo && !is_undone;
            let _ = self.flush();
            return stored;
        }
        self.flush()
    }

    /// Cut the file `id` to `len` bytes, or lengthen it to that with zeros, for which
    /// it takes no blocks.
    pub fn set_len(&mut self, id: Id, len: u64, by: By<'_>) -> Result<(), &'static str> {
        self.check_writable()?;
        if len > FILE_MAX {
            return Err(ERR_FILEMAX);
        }
        let (ino, mut inode) = self.file(id)?;
        touch(&mut inode, owner(by.uid)?, by.time);
        self.resize(ino, &mut inode, len)?;
        self.flush()
    }

    /// Set the time the file `id` was last read, which [`read`](Fs::read) does not.  It is written
    /// only if the one that is there is older than the last change of the file, or not within a day
    /// of `time`, so that reading costs few writes.  A change that is later than `time` doesn't
    /// count: on a machine without a clock that is each file it was given.
    pub fn set_atime(&mut self, id: Id, time: u32) -> Result<(), &'static str> {
        if self.is_read_only {
            return Ok(());
        }
        let (ino, mut inode) = self.inode(id)?;
        let is_changed = inode.atime < inode.mtime && inode.mtime <= time;
        if !is_changed && inode.atime.abs_diff(time) < DAY {
            return Ok(());
        }
        inode.atime = time;
        self.write_inode(ino, &inode)?;
        self.flush()
    }

    /// Put the stat record of the file `id` in `buf`, and give its length.  A file that
    /// has been removed has an empty name.
    pub fn stat(&mut self, id: Id, buf: &mut [u8]) -> Result<usize, &'static str> {
        let (ino, inode) = self.inode(id)?;
        if id == ROOT {
            return encode_stat(self.qid_of(id, &inode), &inode, "/", buf);
        }
        if self.is_removed(id) {
            return encode_stat(self.qid_of(id, &inode), &inode, "", buf);
        }
        let above = self.read_used(inode.parent)?;
        let (_, entry) = self.find_ino(&above, ino)?;
        encode_stat(self.qid_of(id, &inode), &inode, entry.name(), buf)
    }

    /// Fill `buf` with the whole stat records of the files in the directory `dir` from
    /// the place `from` on, and give their length and the place after them.  The first
    /// place is 0, and the length is 0 at the end.  A place stays good while files come
    /// and go: a file that stays is given once.
    pub fn read_dir(
        &mut self,
        dir: Id,
        from: u32,
        buf: &mut [u8],
    ) -> Result<(usize, u32), &'static str> {
        let (_, inode) = self.inode(dir)?;
        if !inode.is_dir() {
            return Err(ERR_NOTDIR);
        }
        let mut block = [0; BLOCK];
        let mut len = 0;
        for index in from / SLOTS..blocks_in(inode.length) {
            self.read_file_block(&inode, index, &mut block)?;
            for slot in 0..SLOTS {
                let at = index * SLOTS + slot;
                let entry = Entry::decode(&block, slot, &self.layout)?;
                let Some(entry) = entry.filter(|_| at >= from) else { continue };
                let file = self.read_used(entry.ino)?;
                match encode_stat(
                    self.qid_of(file.id(entry.ino), &file),
                    &file,
                    entry.name(),
                    &mut buf[len..],
                ) {
                    Ok(n) => len += n,
                    Err(_) if len > 0 => return Ok((len, at)),
                    Err(_) => return Err(ERR_COUNT),
                }
            }
        }
        Ok((len, from.max(blocks_in(inode.length) * SLOTS)))
    }

    /// Make the changes `wanted` has over [`Stat::unchanged`]: the name, the mode but for
    /// [`DMDIR`], the mtime, the length of a file, and the uid, gid and muid.  Any
    /// other is refused, and then nothing changes.  A file that has been removed has no
    /// name to change.  A new length or mtime makes the user of `by` the muid, unless `wanted` has one.
    ///
    /// The name and the mode are in two blocks.  When [`DMTMP`] changes with the name, the name is
    /// written first, unless it is one that [`unfinished`] knows: so a file that was only half
    /// renamed is never one that [`settle`](Fs::settle) removes.  When the second write fails, this
    /// is an error although the file has the new name.
    pub fn wstat(&mut self, id: Id, wanted: &Stat<'_>, by: By<'_>) -> Result<(), &'static str> {
        self.check_writable()?;
        const KEEP: Stat<'static> = Stat::unchanged();
        let (ino, mut inode) = self.inode(id)?;
        let fixed = (wanted.ty, wanted.dev, wanted.qid, wanted.atime);
        if fixed != (KEEP.ty, KEEP.dev, KEEP.qid, KEEP.atime) {
            return Err(ERR_FIXED);
        }
        if *wanted == KEEP {
            return self.flush();
        }
        let is_marked = inode.mode & DMTMP != 0;
        if wanted.mode != KEEP.mode {
            if (wanted.mode ^ inode.mode) & !MODES != 0 {
                return Err(ERR_BADMODE);
            }
            inode.mode = wanted.mode;
        }
        let user = owner(by.uid)?;
        let mut renamed = match self.check_rename(id, ino, &inode, wanted.name)? {
            Some(slot) => Some((slot, self.read_used(inode.parent)?)),
            None => None,
        };
        if wanted.length != KEEP.length {
            if wanted.length > FILE_MAX {
                return Err(ERR_FILEMAX);
            }
            if inode.is_dir() {
                return Err(ERR_ISDIR);
            }
            inode.mtime = by.time;
        }
        if wanted.mtime != KEEP.mtime {
            inode.mtime = wanted.mtime;
        }
        if (wanted.length, wanted.mtime) != (KEEP.length, KEEP.mtime) {
            inode.muid = user;
        }
        for (name, field) in [
            (wanted.uid, &mut inode.uid),
            (wanted.gid, &mut inode.gid),
            (wanted.muid, &mut inode.muid),
        ] {
            if !name.is_empty() {
                *field = owner(name)?;
            }
        }
        inode.version = inode.version.wrapping_add(1);
        let len = if wanted.length == KEEP.length { inode.length } else { wanted.length };
        let is_mark_changed = is_marked != (inode.mode & DMTMP != 0);
        let is_name_first = is_mark_changed && unfinished(wanted.name).is_none();
        if is_name_first && let Some((slot, above)) = &mut renamed {
            self.store_slot(above, *slot, &Entry::new(ino, wanted.name)?.encode())?;
        }
        self.resize(ino, &mut inode, len)?;
        if let Some((slot, mut above)) = renamed {
            if !is_name_first {
                self.store_slot(&mut above, slot, &Entry::new(ino, wanted.name)?.encode())?;
            }
            touch(&mut above, user, by.time);
            self.write_inode(inode.parent, &above)?;
        }
        self.flush()
    }

    /// End the replacements of files that a loss of power cut short, and tell `report` what was
    /// done.  Each file that is called something with [`ASIDE`] at the end gets its name back, if
    /// nothing else has that: the old one had been put aside, and the new one was not in its place.
    /// Where there is a file of the name, the one put aside stays.  A new file that did not get its
    /// name is removed after that: one with [`DMTMP`] and a name as [`unfinished`] says, if there
    /// is a file of the name that it was to get.  Else it may be the only whole copy, and
    /// stays, without the mark, so that it isn't removed later when there is such a file.
    ///
    /// `aside` is what [`check`] or [`repair`] found.  Only those directories are read, or, when
    /// they are too many, all inodes.
    pub fn settle(
        &mut self,
        aside: &Aside,
        by: By<'_>,
        mut report: impl FnMut(Settled),
    ) -> Result<(), &'static str> {
        if let Some(dirs) = aside.dirs() {
            return dirs.iter().try_for_each(|&dir| self.settle_dir(dir, by, &mut report));
        }
        for first in (0..self.layout.inodes).step_by(BLOCK / INODE_LEN) {
            let dirs = self.dirs_among(first)?;
            for (ino, _) in (first..).zip(dirs).filter(|&(_, is_dir)| is_dir) {
                self.settle_dir(ino, by, &mut report)?;
            }
        }
        Ok(())
    }

    /// Which inodes of the block that starts with the inode `first` are of directories.
    #[inline(never)]
    fn dirs_among(&mut self, first: u32) -> Result<[bool; BLOCK / INODE_LEN], &'static str> {
        let mut block = [0; BLOCK];
        self.dev.read(self.layout.inode_place(first).0, &mut block)?;
        let mut are_dirs = [false; BLOCK / INODE_LEN];
        for (is_dir, bytes) in are_dirs.iter_mut().zip(block.as_chunks::<INODE_LEN>().0) {
            let inode = Inode::decode(bytes, &self.layout);
            *is_dir = inode.is_ok_and(|inode| inode.is_used && inode.is_dir());
        }
        Ok(are_dirs)
    }

    /// Do [`settle`](Fs::settle) for the directory with the inode `ino`.
    fn settle_dir(
        &mut self,
        ino: u32,
        by: By<'_>,
        report: &mut impl FnMut(Settled),
    ) -> Result<(), &'static str> {
        let dir = self.read_used(ino)?;
        for at in 0..blocks_in(dir.length) * SLOTS {
            let Some(entry) = self.read_entry(&dir, at)? else { continue };
            let name = entry.name().strip_suffix(ASIDE).filter(|name| check_name(name).is_ok());
            let Some(name) = name else { continue };
            let file = self.read_used(entry.ino)?;
            if file.is_dir() || self.find(&dir, Want::Name(name))?.entry.is_some() {
                continue;
            }
            let wanted = Stat { name, muid: file.muid.as_str(), ..Stat::unchanged() };
            self.wstat(file.id(entry.ino), &wanted, by)?;
            report(Settled::Back(name));
        }
        for at in 0..blocks_in(dir.length) * SLOTS {
            let Some(entry) = self.read_entry(&dir, at)? else { continue };
            let Some(whose) = unfinished(entry.name()) else { continue };
            let file = self.read_used(entry.ino)?;
            if file.is_dir() || file.mode & DMTMP == 0 {
                continue;
            }
            if self.find(&dir, Want::Name(whose))?.entry.is_some() {
                self.remove(file.id(entry.ino), by)?;
                report(Settled::Removed(entry.name()));
            } else {
                let wanted = Stat { mode: file.mode & !DMTMP, ..Stat::unchanged() };
                self.wstat(file.id(entry.ino), &wanted, by)?;
                report(Settled::Kept(entry.name()));
            }
        }
        Ok(())
    }

    /// The entry in the slot `at` of the directory `dir`.
    #[inline(never)]
    fn read_entry(&mut self, dir: &Inode, at: u32) -> Result<Option<Entry>, &'static str> {
        let mut block = [0; BLOCK];
        self.read_file_block(dir, at / SLOTS, &mut block)?;
        Entry::decode(&block, at % SLOTS, &self.layout)
    }

    /// The slot to write when the file `id` is to be called `name`: `None` when it is
    /// already, or `name` is empty.
    fn check_rename(
        &mut self,
        id: Id,
        ino: u32,
        inode: &Inode,
        name: &str,
    ) -> Result<Option<u32>, &'static str> {
        if name.is_empty() || id == ROOT && name == "/" {
            return Ok(None);
        }
        if id == ROOT {
            return Err(ERR_ROOT);
        }
        let dir = self.parent(id)?;
        let above = self.read_used(inode.parent)?;
        let (slot, entry) = self.find_ino(&above, ino)?;
        if entry.name() == name {
            return Ok(None);
        }
        self.check_new_name(dir, name)?;
        Ok(Some(slot))
    }
}

/// Note that what the file holds has changed.
fn touch(inode: &mut Inode, user: Owner, time: u32) {
    inode.version = inode.version.wrapping_add(1);
    inode.mtime = time;
    inode.muid = user;
}

/// Put the stat record of the file with `qid` in `buf`, and give its length.
fn encode_stat(qid: Qid, inode: &Inode, name: &str, buf: &mut [u8]) -> Result<usize, &'static str> {
    Stat {
        ty: 0,
        dev: 0,
        qid,
        mode: inode.mode,
        atime: inode.atime,
        mtime: inode.mtime,
        length: if inode.is_dir() { 0 } else { inode.length },
        name,
        uid: inode.uid.as_str(),
        gid: inode.gid.as_str(),
        muid: inode.muid.as_str(),
    }
    .encode(buf)
}
