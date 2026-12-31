//! The files and directories, each known by the path number of its qid.

use alloc::string::String;
use alloc::vec::Vec;

use fileserver::{
    Attributes, By, ERR_GONE, ERR_ISDIR, ERR_NOMEM, FID_COST, Id, Name, Table, reserve_one, shrink,
    trim,
};
use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, Qid, Stat};

use crate::budget::Budget;

/// The root directory.
pub(crate) const ROOT: Id = 1;

/// The most bytes in a file.
pub const FILE_MAX: usize = 16 * 1024 * 1024;

/// The most bytes in a name.
pub const NAME_MAX: usize = 255;

/// What a file costs of the budget besides its name and its bytes: its place in
/// the tree and in its directory, each a quarter used at the least.
pub(crate) const NODE_COST: usize = 896;

const _: () = assert!(4 * (size_of::<(Id, Node)>() + size_of::<Id>()) <= NODE_COST);

/// The permissions of a file.
const PERMS: u32 = 0o777;

/// The mode bits a file can have besides [`DMDIR`].
const MODES: u32 = PERMS | DMAPPEND | DMEXCL | DMTMP;

pub(crate) const ERR_NOENT: &str = "file does not exist";
pub(crate) const ERR_EXISTS: &str = "file already exists";
pub(crate) const ERR_NOTDIR: &str = "not a directory";
pub(crate) const ERR_NOTEMPTY: &str = "directory not empty";
pub(crate) const ERR_ROOT: &str = "cannot change the root";
pub(crate) const ERR_BADNAME: &str = "bad file name";
pub(crate) const ERR_BADMODE: &str = "mode bits not supported";
pub(crate) const ERR_FIXED: &str = "type, dev, qid and atime cannot change";
pub(crate) const ERR_FILEMAX: &str = "file too large";
pub(crate) const ERR_COUNT: &str = "count too small for a directory entry";

/// What a file holds: its bytes, or the files of a directory from the oldest to
/// the newest, which is the order of their numbers.
enum Body {
    File(Vec<u8>),
    Dir(Vec<Id>),
}

/// A file or directory.  The root is its own parent, and a file that has been
/// removed has none.
struct Node {
    name: String,
    parent: Option<Id>,
    mode: u32,
    version: u32,
    atime: u32,
    mtime: u32,
    opens: usize,
    uid: Name,
    gid: Name,
    /// Who changed what the file holds last.
    muid: Name,
    body: Body,
}

impl Node {
    fn bytes(&self) -> Result<&Vec<u8>, &'static str> {
        match &self.body {
            Body::File(bytes) => Ok(bytes),
            Body::Dir(_) => Err(ERR_ISDIR),
        }
    }

    fn files(&self) -> Result<&Vec<Id>, &'static str> {
        match &self.body {
            Body::Dir(files) => Ok(files),
            Body::File(_) => Err(ERR_NOTDIR),
        }
    }

    /// The bytes of the file, to change.
    fn bytes_mut(&mut self) -> Result<&mut Vec<u8>, &'static str> {
        match &mut self.body {
            Body::File(bytes) => Ok(bytes),
            Body::Dir(_) => Err(ERR_ISDIR),
        }
    }

    /// The files of the directory, to change.
    fn files_mut(&mut self) -> Result<&mut Vec<Id>, &'static str> {
        match &mut self.body {
            Body::Dir(files) => Ok(files),
            Body::File(_) => Err(ERR_NOTDIR),
        }
    }

    /// Note that `user` has changed what the file holds at `time`.
    fn touch(&mut self, user: Name, time: u32) {
        self.version = self.version.wrapping_add(1);
        self.mtime = time;
        self.muid = user;
    }

    /// What the file costs of the budget.
    fn cost(&self) -> usize {
        NODE_COST + self.name.len() + self.bytes().map_or(0, Vec::capacity)
    }
}

/// The tree, whose path numbers are never given again.  A file that has been removed
/// stays until nobody has it open.
/// All that it holds is taken from the budget, which the fids share.
pub struct Tree {
    pub(crate) budget: Budget,
    nodes: Table<Id, Node>,
    last: Id,
}

impl Tree {
    /// A tree with an empty root of `owner`'s, or an error when `budget` or the memory does not
    /// hold that.  The root has the time 0 until something changes it.  Only its owner can make files
    /// there, or everybody when nobody owns it.
    pub fn new(budget: usize, owner: &str) -> Result<Tree, &'static str> {
        let mut tree = Tree { budget: Budget::new(budget), nodes: Table::new(), last: 0 };
        let mode = if fileserver::is_user(owner) { 0o755 } else { PERMS };
        let owner = Name::new(owner)?;
        tree.add(ROOT, "/", DMDIR | mode, owner, owner, 0)?;
        Ok(tree)
    }

    /// Add the next file, empty, whose directory `dir` does not have it yet.
    fn add(
        &mut self,
        dir: Id,
        name: &str,
        mode: u32,
        user: Name,
        group: Name,
        time: u32,
    ) -> Result<Id, &'static str> {
        let name = new_name(name)?;
        let is_dir = mode & DMDIR != 0;
        let body = if is_dir { Body::Dir(Vec::new()) } else { Body::File(Vec::new()) };
        let node = Node {
            name,
            parent: Some(dir),
            mode,
            version: 0,
            atime: time,
            mtime: time,
            opens: 0,
            uid: user,
            gid: group,
            muid: user,
            body,
        };
        self.nodes.reserve()?;
        self.budget.take(node.cost())?;
        self.last += 1;
        self.nodes.insert(self.last, node);
        Ok(self.last)
    }

    /// How many more bytes the files and fids may take.
    pub fn room(&self) -> usize {
        self.budget.room()
    }

    fn node(&self, id: Id) -> Result<&Node, &'static str> {
        self.nodes.get(id).ok_or(ERR_GONE)
    }

    fn node_mut(&mut self, id: Id) -> Result<&mut Node, &'static str> {
        self.nodes.get_mut(id).ok_or(ERR_GONE)
    }

    /// The directory that holds `id`, or an error when it has been removed.
    fn above(&self, id: Id) -> Result<Id, &'static str> {
        self.node(id)?.parent.ok_or(ERR_GONE)
    }

    fn qid_of(&self, id: Id) -> Result<Qid, &'static str> {
        let node = self.node(id)?;
        Ok(Qid { path: id, version: node.version, ty: (node.mode >> 24) as u8 })
    }

    fn stat_of(&self, id: Id) -> Result<Stat<'_>, &'static str> {
        let node = self.node(id)?;
        Ok(Stat {
            ty: 0,
            dev: 0,
            qid: self.qid_of(id)?,
            mode: node.mode,
            atime: node.atime,
            mtime: node.mtime,
            length: node.bytes().map_or(0, |bytes| bytes.len() as u64),
            name: &node.name,
            uid: node.uid.as_str(),
            gid: node.gid.as_str(),
            muid: node.muid.as_str(),
        })
    }

    /// The file `name` leads to from the directory `dir`, where `..` is the
    /// directory above, and the root's is itself.
    fn find(&self, dir: Id, name: &str) -> Result<Id, &'static str> {
        let above = self.above(dir)?;
        let files = self.node(dir)?.files()?;
        if name == ".." {
            return Ok(above);
        }
        let is_named = |id: &Id| self.nodes.get(*id).is_some_and(|node| node.name == name);
        files.iter().copied().find(is_named).ok_or(ERR_NOENT)
    }

    /// Fail unless the directory `dir` can have a new file called `name`.
    fn check_new_name(&self, dir: Id, name: &str) -> Result<(), &'static str> {
        let is_bad = |b: u8| b == b'/' || b.is_ascii_control();
        if matches!(name, "" | "." | "..") || name.len() > NAME_MAX || name.bytes().any(is_bad) {
            return Err(ERR_BADNAME);
        }
        match self.find(dir, name) {
            Ok(_) => Err(ERR_EXISTS),
            Err(ERR_NOENT) => Ok(()),
            Err(err) => Err(err),
        }
    }

    /// Free the file `id` when it has been removed and nobody has it open.
    fn free_unused(&mut self, id: Id) {
        if self.nodes.get(id).is_some_and(|node| node.parent.is_none() && node.opens == 0) {
            let freed = self.nodes.remove(id).map_or(0, |node| node.cost());
            self.budget.give(freed);
        }
    }

    /// Make room in the file `id` for `len` bytes, at most [`FILE_MAX`].  A file
    /// that grows gets a quarter more than it had, when there is that much, so
    /// that it is not copied for each write.
    fn reserve(&mut self, id: Id, len: usize) -> Result<(), &'static str> {
        let bytes = self.nodes.get_mut(id).ok_or(ERR_GONE)?.bytes_mut()?;
        let had = bytes.capacity();
        if len <= had {
            return Ok(());
        }
        let mut result = Ok(());
        for room in [len.max(had + had / 4).min(FILE_MAX), len] {
            result = self.budget.take(room - had);
            if result.is_err() {
                continue;
            }
            if bytes.try_reserve_exact(room - bytes.len()).is_ok() {
                return Ok(());
            }
            self.budget.give(room - had);
            result = Err(ERR_NOMEM);
        }
        result
    }

    /// Cut the file `id` to `len` bytes, or fill it up to that with zeros.
    fn set_len(&mut self, id: Id, len: u64, by: By<'_>) -> Result<(), &'static str> {
        let user = Name::new(by.uid)?;
        let len = usize::try_from(len).ok().filter(|&len| len <= FILE_MAX).ok_or(ERR_FILEMAX)?;
        self.reserve(id, len)?;
        let node = self.nodes.get_mut(id).ok_or(ERR_GONE)?;
        let bytes = node.bytes_mut()?;
        let had = bytes.capacity();
        if len < bytes.len() {
            bytes.truncate(len);
            shrink(bytes, len);
        }
        fill(bytes, len);
        self.budget.give(had - bytes.capacity());
        node.touch(user, by.time);
        Ok(())
    }

    /// The number of files, and what they cost of the budget.
    #[cfg(test)]
    pub(crate) fn usage(&self) -> (usize, usize) {
        (self.nodes.len(), self.nodes.values().map(Node::cost).sum())
    }
}

impl fileserver::Tree for Tree {
    fn root(&self) -> Id {
        ROOT
    }

    fn parent(&mut self, id: Id) -> Result<Id, &'static str> {
        self.above(id)
    }

    fn attributes(&mut self, id: Id) -> Result<Attributes, &'static str> {
        let Stat { qid, mode, atime, mtime, length, uid, gid, muid, .. } = self.stat_of(id)?;
        let [uid, gid, muid] = [Name::new(uid)?, Name::new(gid)?, Name::new(muid)?];
        Ok(Attributes { qid, mode, atime, mtime, length, uid, gid, muid })
    }

    fn walk(&mut self, dir: Id, name: &str) -> Result<Id, &'static str> {
        self.find(dir, name)
    }

    /// Make an empty file in the directory `dir`, or a directory when `mode` has
    /// [`DMDIR`].
    fn create(&mut self, dir: Id, name: &str, mode: u32, by: By<'_>) -> Result<Id, &'static str> {
        self.check_new_name(dir, name)?;
        if mode & !(DMDIR | MODES) != 0 {
            return Err(ERR_BADMODE);
        }
        let user = Name::new(by.uid)?;
        reserve_one(self.node_mut(dir)?.files_mut()?)?;
        let group = self.node(dir)?.gid;
        let id = self.add(dir, name, mode, user, group, by.time)?;
        let dir = self.node_mut(dir)?;
        dir.files_mut()?.push(id);
        dir.touch(user, by.time);
        Ok(id)
    }

    /// Take the file `id` out of its directory, and free it unless it is open.
    fn remove(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str> {
        let dir = self.above(id)?;
        if id == ROOT {
            return Err(ERR_ROOT);
        }
        if self.node(id)?.files().is_ok_and(|files| !files.is_empty()) {
            return Err(ERR_NOTEMPTY);
        }
        let user = Name::new(by.uid)?;
        let dir = self.node_mut(dir)?;
        let files = dir.files_mut()?;
        files.retain(|&file| file != id);
        trim(files);
        dir.touch(user, by.time);
        self.node_mut(id)?.parent = None;
        self.free_unused(id);
        Ok(())
    }

    /// Note that one more fid has the file `id` open.
    fn open(&mut self, id: Id) -> Result<(), &'static str> {
        self.above(id)?;
        self.node_mut(id)?.opens += 1;
        Ok(())
    }

    /// Note that one fid fewer has the file `id` open.
    fn close(&mut self, id: Id) -> Result<(), &'static str> {
        if let Some(node) = self.nodes.get_mut(id) {
            node.opens -= 1;
        }
        self.free_unused(id);
        Ok(())
    }

    fn read(&mut self, id: Id, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let bytes = self.node(id)?.bytes()?;
        let start = usize::try_from(offset).unwrap_or(usize::MAX).min(bytes.len());
        let len = buf.len().min(bytes.len() - start);
        buf[..len].copy_from_slice(&bytes[start..start + len]);
        Ok(len)
    }

    /// The place after a file is its number: the next has a higher one.
    fn read_dir(
        &mut self,
        dir: Id,
        from: u64,
        buf: &mut [u8],
    ) -> Result<(usize, u64), &'static str> {
        let files = self.node(dir)?.files()?;
        let (mut len, mut last) = (0, from);
        for &file in &files[files.partition_point(|&id| id <= from)..] {
            match self.stat_of(file)?.encode(&mut buf[len..]) {
                Ok(n) => len += n,
                Err(_) if len > 0 => break,
                Err(_) => return Err(ERR_COUNT),
            }
            last = file;
        }
        Ok((len, last))
    }

    /// Write all of `data` to the file `id` at `offset`, with zeros before it
    /// when that is past the end, or at the end of one with [`DMAPPEND`], whatever `offset` is.
    /// Writing nothing changes nothing.
    fn write(&mut self, id: Id, offset: u64, data: &[u8], by: By<'_>) -> Result<(), &'static str> {
        let node = self.node(id)?;
        let start = match node.mode & DMAPPEND != 0 {
            true => node.bytes()?.len(),
            false => usize::try_from(offset).map_err(|_| ERR_FILEMAX)?,
        };
        let end = start.checked_add(data.len()).filter(|&end| end <= FILE_MAX);
        let end = end.ok_or(ERR_FILEMAX)?;
        if data.is_empty() {
            return Ok(());
        }
        let user = Name::new(by.uid)?;
        self.reserve(id, end)?;
        let node = self.node_mut(id)?;
        let bytes = node.bytes_mut()?;
        fill(bytes, start);
        let (over, new) = data.split_at(data.len().min(bytes.len() - start));
        bytes[start..start + over.len()].copy_from_slice(over);
        bytes.extend_from_slice(new);
        node.touch(user, by.time);
        Ok(())
    }

    fn empty(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str> {
        self.set_len(id, 0, by)
    }

    fn set_atime(&mut self, id: Id, time: u32) -> Result<(), &'static str> {
        self.node_mut(id)?.atime = time;
        Ok(())
    }

    fn stat(&mut self, id: Id, buf: &mut [u8]) -> Result<usize, &'static str> {
        self.stat_of(id)?.encode(buf)
    }

    /// Make the changes `wanted` has over [`Stat::unchanged`]: the name, the mode but for [`DMDIR`], the time
    /// of the last write, the length of a file, and the owner, the group and who changed it last.  A new
    /// length or time makes the user of `by` that.  Any other is refused, and then nothing changes.  A file
    /// that has been removed has no name to change.
    fn wstat(&mut self, id: Id, wanted: &Stat<'_>, by: By<'_>) -> Result<(), &'static str> {
        const KEEP: Stat<'static> = Stat::unchanged();
        let node = self.node(id)?;
        let Stat { name, mode, mtime, length, uid, gid, muid, .. } = *wanted;
        let allowed = Stat { name, mode, mtime, length, uid, gid, muid, ..KEEP };
        if *wanted != allowed {
            return Err(ERR_FIXED);
        }
        if wanted.mode != KEEP.mode && (wanted.mode ^ node.mode) & !MODES != 0 {
            return Err(ERR_BADMODE);
        }
        let user = Name::new(by.uid)?;
        let named = |name: &str, was| if name.is_empty() { Ok(was) } else { Name::new(name) };
        let (uid, gid) = (named(uid, node.uid)?, named(gid, node.gid)?);
        let is_changed = (wanted.length, wanted.mtime) != (KEEP.length, KEEP.mtime);
        let muid = named(muid, if is_changed { user } else { node.muid })?;
        let had = node.name.len();
        let name = if wanted.name == KEEP.name || wanted.name == node.name {
            None
        } else if id == ROOT {
            return Err(ERR_ROOT);
        } else {
            self.check_new_name(self.above(id)?, wanted.name)?;
            Some(new_name(wanted.name)?)
        };
        let taken = name.as_ref().map_or(0, String::len);
        self.budget.take(taken)?;
        if wanted.length != KEEP.length {
            self.set_len(id, wanted.length, by).inspect_err(|_| self.budget.give(taken))?;
        }
        if let Some(name) = name {
            let dir = self.above(id)?;
            self.node_mut(dir)?.touch(user, by.time);
            self.node_mut(id)?.name = name;
            self.budget.give(had);
        }
        let node = self.node_mut(id)?;
        if wanted.mode != KEEP.mode {
            node.mode = wanted.mode;
        }
        if wanted.mtime != KEEP.mtime {
            node.mtime = wanted.mtime;
        }
        (node.uid, node.gid, node.muid) = (uid, gid, muid);
        Ok(())
    }

    fn take_fid(&mut self) -> Result<(), &'static str> {
        self.budget.take_for_fid(FID_COST)
    }

    fn give_fid(&mut self) {
        self.budget.give(FID_COST);
    }
}

/// Add zeros to `bytes` up to `len`, which it has room for.  They go in many at a
/// time: one at a time is slow without optimization.
fn fill(bytes: &mut Vec<u8>, len: usize) {
    const ZEROS: &[u8] = &[0; 4096];
    while bytes.len() < len {
        bytes.extend_from_slice(&ZEROS[..ZEROS.len().min(len - bytes.len())]);
    }
}

/// A copy of `name` with nothing to spare.
fn new_name(name: &str) -> Result<String, &'static str> {
    let mut copy = String::new();
    copy.try_reserve_exact(name.len()).map_err(|_| ERR_NOMEM)?;
    copy.push_str(name);
    Ok(copy)
}
