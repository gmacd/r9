//! What keeps the files.

use ninep::{DMDIR, Stat};

use crate::access::{Attributes, Groups};

/// The error for a file that has been removed.
pub const ERR_GONE: &str = "file has been removed";

/// The path number of a file's qid.
pub type Id = u64;

/// Who makes a change, and when.
#[derive(Clone, Copy, Debug)]
pub struct By<'a> {
    /// The user.
    pub uid: &'a str,
    /// The time, in seconds since 1970.
    pub time: u32,
}

/// A tree of files, each known by the path number of its qid, which is not soon given to
/// another file.  An error is the text for the client.  An operation that fails has
/// changed nothing, unless what the tree is kept on has failed.
///
/// The server says how many fids have a file open.  One that is removed while it is open
/// can be used, and takes its room, until the last [`close`](Tree::close).  What needs it to
/// be in a directory fails with [`ERR_GONE`], and so does everything once it is gone.
pub trait Tree {
    /// The root directory.
    fn root(&self) -> Id;

    /// The directory the file `id` is in, where the root's is itself.  Fails with
    /// [`ERR_GONE`] when it is in none.
    fn parent(&mut self, id: Id) -> Result<Id, &'static str>;

    /// What the file `id` is.  The server looks at the owner, the group and the mode before it has
    /// the tree do anything, so the tree need not.
    fn attributes(&mut self, id: Id) -> Result<Attributes, &'static str>;

    /// The groups that the server is to go by from now on, or `None` if it knows them already.  It
    /// asks at each attach with the checks on, and goes by those that it has when this fails.
    fn new_groups(&mut self) -> Result<Option<Groups>, &'static str> {
        Ok(None)
    }

    /// The file `name` leads to from the directory `dir`, where `..` is the directory
    /// above, and the root's is itself.
    fn walk(&mut self, dir: Id, name: &str) -> Result<Id, &'static str>;

    /// Make an empty file in the directory `dir`, or a directory when `mode` has
    /// [`DMDIR`].
    fn create(&mut self, dir: Id, name: &str, mode: u32, by: By<'_>) -> Result<Id, &'static str>;

    /// Take the file `id`, or empty directory, out of its directory.
    fn remove(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str>;

    /// Fail when the tree has no room for one more open file, before a [`create`](Tree::create) of
    /// one that is to be opened.
    fn check_open_room(&mut self) -> Result<(), &'static str> {
        Ok(())
    }

    /// How many fids may have a file open.  The server counts a file once for each of them, also where the tree
    /// has one place for all.
    fn open_max(&self) -> usize {
        crate::NFID
    }

    /// Note that one more fid has the file `id` open, which must be in a directory.
    fn open(&mut self, id: Id) -> Result<(), &'static str>;

    /// Note that one fid fewer has the file `id` open, also when this fails.
    fn close(&mut self, id: Id) -> Result<(), &'static str>;

    /// Fill `buf` with the bytes of the file `id` at `offset`, and give how many there
    /// are: none at its end or past it.
    fn read(&mut self, id: Id, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str>;

    /// Fill `buf` with the whole stat records of the files in the directory `dir` from the
    /// place `from` on, and give their length and the place after them.  The first place
    /// is 0, and the length is 0 only at the end: it is an error when not even one record
    /// fits.  A place stays good while files come and go.
    fn read_dir(
        &mut self,
        dir: Id,
        from: u64,
        buf: &mut [u8],
    ) -> Result<(usize, u64), &'static str>;

    /// Write all of `data` to the file `id` at `offset`.
    fn write(&mut self, id: Id, offset: u64, data: &[u8], by: By<'_>) -> Result<(), &'static str>;

    /// Cut the file `id` to nothing.
    fn empty(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str>;

    /// Set the time the file `id` was last read, which [`read`](Tree::read) and
    /// [`read_dir`](Tree::read_dir) do not.
    fn set_atime(&mut self, id: Id, time: u32) -> Result<(), &'static str>;

    /// Put the stat record of the file `id` in `buf`, and give its length.
    fn stat(&mut self, id: Id, buf: &mut [u8]) -> Result<usize, &'static str>;

    /// Make the changes `wanted` has over [`Stat::unchanged`], all of them or none.
    fn wstat(&mut self, id: Id, wanted: &Stat<'_>, by: By<'_>) -> Result<(), &'static str>;

    /// Note that the server has one more fid, or fail when the tree has no room for it.
    fn take_fid(&mut self) -> Result<(), &'static str> {
        Ok(())
    }

    /// Note that the server has one fid fewer.
    fn give_fid(&mut self) {}
}

/// The mode of a file that is made with `perm` in a directory of the mode `dir`, by the
/// rule of the protocol: of the bits that let a file be read and written, and all the
/// permissions of a directory, it has only those that `dir` has too.
pub fn new_mode(perm: u32, dir: u32) -> u32 {
    let masked = if perm & DMDIR != 0 { 0o777 } else { 0o666 };
    perm & (!masked | dir & masked)
}
