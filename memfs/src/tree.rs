//! The files and directories, each known by the path number of its qid.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use ninep::{DMDIR, Qid, Stat};

/// The path number of a file's qid, never given to another file.
pub(crate) type Id = u64;

/// The root directory.
pub(crate) const ROOT: Id = 1;

/// The most bytes in a file.
pub const FILE_MAX: usize = 16 * 1024 * 1024;

/// The most bytes in a name.
pub const NAME_MAX: usize = 255;

/// The user and group of every file.
pub const OWNER: &str = "none";

/// The mode bits a file can have besides [`DMDIR`].
const PERMS: u32 = 0o777;

pub(crate) const ERR_NOENT: &str = "file does not exist";
pub(crate) const ERR_EXISTS: &str = "file already exists";
pub(crate) const ERR_GONE: &str = "file has been removed";
pub(crate) const ERR_NOTDIR: &str = "not a directory";
pub(crate) const ERR_ISDIR: &str = "is a directory";
pub(crate) const ERR_NOTEMPTY: &str = "directory not empty";
pub(crate) const ERR_ROOT: &str = "cannot change the root";
pub(crate) const ERR_BADNAME: &str = "bad file name";
pub(crate) const ERR_BADMODE: &str = "mode bits not supported";
pub(crate) const ERR_FIXED: &str = "only name, mode and length can change";
pub(crate) const ERR_FILEMAX: &str = "file too large";
pub(crate) const ERR_NOMEM: &str = "out of memory";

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
    opens: usize,
    body: Body,
}

impl Node {
    fn is_dir(&self) -> bool {
        matches!(self.body, Body::Dir(_))
    }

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

    /// The bytes of the file, to change, which gives it a new version.
    fn change_bytes(&mut self) -> Result<&mut Vec<u8>, &'static str> {
        match &mut self.body {
            Body::File(bytes) => {
                self.version = self.version.wrapping_add(1);
                Ok(bytes)
            }
            Body::Dir(_) => Err(ERR_ISDIR),
        }
    }

    /// The files of the directory, to change, which gives it a new version.
    fn change_files(&mut self) -> Result<&mut Vec<Id>, &'static str> {
        match &mut self.body {
            Body::Dir(files) => {
                self.version = self.version.wrapping_add(1);
                Ok(files)
            }
            Body::File(_) => Err(ERR_NOTDIR),
        }
    }
}

/// The tree.  A file that has been removed stays until nobody has it open.
pub(crate) struct Tree {
    nodes: BTreeMap<Id, Node>,
    last: Id,
}

impl Tree {
    /// A tree with an empty root.
    pub(crate) fn new() -> Tree {
        let root = Node {
            name: String::from("/"),
            parent: Some(ROOT),
            mode: DMDIR | PERMS,
            version: 0,
            opens: 0,
            body: Body::Dir(Vec::new()),
        };
        Tree { nodes: BTreeMap::from([(ROOT, root)]), last: ROOT }
    }

    fn node(&self, id: Id) -> Result<&Node, &'static str> {
        self.nodes.get(&id).ok_or(ERR_GONE)
    }

    fn node_mut(&mut self, id: Id) -> Result<&mut Node, &'static str> {
        self.nodes.get_mut(&id).ok_or(ERR_GONE)
    }

    /// The directory that holds `id`, or an error when it has been removed.
    pub(crate) fn parent(&self, id: Id) -> Result<Id, &'static str> {
        self.node(id)?.parent.ok_or(ERR_GONE)
    }

    pub(crate) fn is_dir(&self, id: Id) -> Result<bool, &'static str> {
        Ok(self.node(id)?.is_dir())
    }

    pub(crate) fn qid(&self, id: Id) -> Result<Qid, &'static str> {
        let node = self.node(id)?;
        Ok(Qid { path: id, version: node.version, ty: (node.mode >> 24) as u8 })
    }

    pub(crate) fn stat(&self, id: Id) -> Result<Stat<'_>, &'static str> {
        let node = self.node(id)?;
        Ok(Stat {
            ty: 0,
            dev: 0,
            qid: self.qid(id)?,
            mode: node.mode,
            atime: 0,
            mtime: 0,
            length: node.bytes().map_or(0, |bytes| bytes.len() as u64),
            name: &node.name,
            uid: OWNER,
            gid: OWNER,
            muid: OWNER,
        })
    }

    /// The file `name` leads to from the directory `dir`, where `..` is the
    /// directory above, and the root's is itself.
    pub(crate) fn walk(&self, dir: Id, name: &str) -> Result<Id, &'static str> {
        let above = self.parent(dir)?;
        let files = self.node(dir)?.files()?;
        if name == ".." {
            return Ok(above);
        }
        let is_named = |id: &Id| self.nodes.get(id).is_some_and(|node| node.name == name);
        files.iter().copied().find(is_named).ok_or(ERR_NOENT)
    }

    /// Fail unless the directory `dir` can have a new file called `name`.
    fn check_new_name(&self, dir: Id, name: &str) -> Result<(), &'static str> {
        let is_bad = |b: u8| b == b'/' || b.is_ascii_control();
        if matches!(name, "" | "." | "..") || name.len() > NAME_MAX || name.bytes().any(is_bad) {
            return Err(ERR_BADNAME);
        }
        match self.walk(dir, name) {
            Ok(_) => Err(ERR_EXISTS),
            Err(ERR_NOENT) => Ok(()),
            Err(err) => Err(err),
        }
    }

    /// Make an empty file in the directory `dir`, or a directory when `mode` has
    /// [`DMDIR`].
    pub(crate) fn create(&mut self, dir: Id, name: &str, mode: u32) -> Result<Id, &'static str> {
        self.check_new_name(dir, name)?;
        if mode & !(DMDIR | PERMS) != 0 {
            return Err(ERR_BADMODE);
        }
        let id = self.last + 1;
        self.node_mut(dir)?.change_files()?.push(id);
        self.last = id;
        let is_dir = mode & DMDIR != 0;
        let body = if is_dir { Body::Dir(Vec::new()) } else { Body::File(Vec::new()) };
        let name = String::from(name);
        self.nodes.insert(id, Node { name, parent: Some(dir), mode, version: 0, opens: 0, body });
        Ok(id)
    }

    /// Take the file `id` out of its directory, and free it unless it is open.
    pub(crate) fn remove(&mut self, id: Id) -> Result<(), &'static str> {
        let dir = self.parent(id)?;
        if id == ROOT {
            return Err(ERR_ROOT);
        }
        if self.node(id)?.files().is_ok_and(|files| !files.is_empty()) {
            return Err(ERR_NOTEMPTY);
        }
        self.node_mut(dir)?.change_files()?.retain(|&file| file != id);
        self.node_mut(id)?.parent = None;
        self.free_unused(id);
        Ok(())
    }

    /// Note that one more fid has the file `id` open.
    pub(crate) fn open(&mut self, id: Id) -> Result<(), &'static str> {
        self.parent(id)?;
        self.node_mut(id)?.opens += 1;
        Ok(())
    }

    /// Note that one fid fewer has the file `id` open.
    pub(crate) fn close(&mut self, id: Id) {
        if let Some(node) = self.nodes.get_mut(&id) {
            node.opens -= 1;
        }
        self.free_unused(id);
    }

    /// Free the file `id` when it has been removed and nobody has it open.
    fn free_unused(&mut self, id: Id) {
        if self.nodes.get(&id).is_some_and(|node| node.parent.is_none() && node.opens == 0) {
            self.nodes.remove(&id);
        }
    }

    /// Up to `count` bytes of the file `id` at `offset`: none at its end or past
    /// it.
    pub(crate) fn read(&self, id: Id, offset: u64, count: usize) -> Result<&[u8], &'static str> {
        let bytes = self.node(id)?.bytes()?;
        let start = usize::try_from(offset).unwrap_or(usize::MAX).min(bytes.len());
        let end = bytes.len().min(start.saturating_add(count));
        Ok(&bytes[start..end])
    }

    /// Write all of `data` to the file `id` at `offset`, with zeros before it
    /// when that is past the end.
    pub(crate) fn write(&mut self, id: Id, offset: u64, data: &[u8]) -> Result<(), &'static str> {
        let start = usize::try_from(offset).map_err(|_| ERR_FILEMAX)?;
        let end = start.checked_add(data.len()).filter(|&end| end <= FILE_MAX);
        let end = end.ok_or(ERR_FILEMAX)?;
        let bytes = self.node_mut(id)?.change_bytes()?;
        if data.is_empty() {
            return Ok(());
        }
        if end > bytes.len() {
            bytes.try_reserve(end - bytes.len()).map_err(|_| ERR_NOMEM)?;
        }
        if start > bytes.len() {
            grow(bytes, start)?;
        }
        let (over, new) = data.split_at(data.len().min(bytes.len() - start));
        bytes[start..start + over.len()].copy_from_slice(over);
        bytes.extend_from_slice(new);
        Ok(())
    }

    /// Cut the file `id` to `len` bytes, or fill it up to that with zeros.
    pub(crate) fn set_len(&mut self, id: Id, len: u64) -> Result<(), &'static str> {
        let len = usize::try_from(len).ok().filter(|&len| len <= FILE_MAX).ok_or(ERR_FILEMAX)?;
        let bytes = self.node_mut(id)?.change_bytes()?;
        if len > bytes.len() {
            return grow(bytes, len);
        }
        bytes.truncate(len);
        bytes.shrink_to_fit();
        Ok(())
    }

    /// Make the changes `wanted` has over [`Stat::unchanged`]: the name, the
    /// permissions, and the length of a file.  Any other is refused, and then
    /// nothing changes.
    pub(crate) fn wstat(&mut self, id: Id, wanted: &Stat<'_>) -> Result<(), &'static str> {
        const KEEP: Stat<'static> = Stat::unchanged();
        let dir = self.parent(id)?;
        let node = self.node(id)?;
        let allowed = Stat { name: wanted.name, mode: wanted.mode, length: wanted.length, ..KEEP };
        if *wanted != allowed {
            return Err(ERR_FIXED);
        }
        let has_name = wanted.name != KEEP.name && wanted.name != node.name;
        if has_name && id == ROOT {
            return Err(ERR_ROOT);
        }
        if has_name {
            self.check_new_name(dir, wanted.name)?;
        }
        if wanted.mode != KEEP.mode && (wanted.mode ^ node.mode) & !PERMS != 0 {
            return Err(ERR_BADMODE);
        }
        if wanted.length != KEEP.length {
            self.set_len(id, wanted.length)?;
        }
        let node = self.node_mut(id)?;
        if has_name {
            node.name = String::from(wanted.name);
        }
        if wanted.mode != KEEP.mode {
            node.mode = wanted.mode;
        }
        Ok(())
    }

    /// The files of the directory `dir` made after the file `last`, which may
    /// have been removed since.
    pub(crate) fn files_after(
        &self,
        dir: Id,
        last: Id,
    ) -> Result<impl Iterator<Item = Id>, &'static str> {
        let files = self.node(dir)?.files()?;
        Ok(files[files.partition_point(|&id| id <= last)..].iter().copied())
    }

    /// The number of files, and of bytes of memory their contents take.
    #[cfg(test)]
    pub(crate) fn usage(&self) -> (usize, usize) {
        let bytes = |node: &Node| node.bytes().map_or(0, Vec::capacity);
        (self.nodes.len(), self.nodes.values().map(bytes).sum())
    }
}

/// Add zeros to `bytes` up to `len`, unless there is no memory for them.  They go
/// in many at a time: one at a time is slow without optimization.
fn grow(bytes: &mut Vec<u8>, len: usize) -> Result<(), &'static str> {
    const ZEROS: &[u8] = &[0; 4096];
    bytes.try_reserve(len - bytes.len()).map_err(|_| ERR_NOMEM)?;
    while bytes.len() < len {
        bytes.extend_from_slice(&ZEROS[..ZEROS.len().min(len - bytes.len())]);
    }
    Ok(())
}
