//! Directories.

use alloc::vec::Vec;
use command::{ERR_NOTDIR, Records};

use crate::{Error, File, OREAD, OwnedStat, Stat, path_stat};

/// An open directory, read an entry at a time.  A command that removes or renames
/// what it finds collects the entries first, with [`read_all`](Dir::read_all):
/// where the next read starts may move when the directory changes.
///
/// A command that takes files and directories, such as `ls` or `rm -r`, opens each
/// as a directory and needs no stat first:
///
/// ```ignore
/// match Dir::open(path) {
///     Ok(dir) => list(dir)?,
///     Err(err) if err.is_not_directory() => show(path)?,
///     Err(err) => return Err(err),
/// }
/// ```
///
/// ```ignore
/// while let Some(entry) = dir.next_entry()? {
/// ```
pub struct Dir {
    file: File,
    records: Records,
}

impl Dir {
    /// Open the directory at `path`.  For any other file the error
    /// [`is_not_directory`](Error::is_not_directory), and the file is not opened,
    /// which could fail in another way or do something.
    pub fn open(path: &str) -> Result<Dir, Error> {
        if !path_stat(path)?.is_dir() {
            return Err(ERR_NOTDIR.into());
        }
        Ok(Dir { file: File::open(path, OREAD)?, records: Records::new() })
    }

    /// The next entry, or `None` at the end, in the order the directory has them.
    /// It lasts until the next call; `OwnedStat::from(&entry)` lasts longer.
    pub fn next_entry(&mut self) -> Result<Option<Stat<'_>>, Error> {
        self.records.next(|buf| self.file.read(buf))
    }

    /// All the entries that are left, to be sorted, or used while the directory
    /// changes.
    pub fn read_all(&mut self) -> Result<Vec<OwnedStat>, Error> {
        let mut entries = Vec::new();
        while let Some(entry) = self.next_entry()? {
            entries.push(OwnedStat::from(&entry));
        }
        Ok(entries)
    }
}
