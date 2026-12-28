//! Directories.

use alloc::vec::Vec;
use command::Records;

use crate::{Error, File, OREAD, OwnedStat, Stat};

/// An open directory, read an entry at a time.  A command that removes or renames
/// what it finds collects the entries first, with [`read_all`](Dir::read_all):
/// where the next read starts may move when the directory changes.
///
/// ```ignore
/// while let Some(entry) = dir.next_entry()? {
/// ```
pub struct Dir {
    file: File,
    records: Records,
}

impl Dir {
    /// Open the directory at `path`.  A file that is none is refused.
    pub fn open(path: &str) -> Result<Dir, Error> {
        let file = File::open(path, OREAD)?;
        if !file.stat()?.is_dir() {
            return Err("not a directory".into());
        }
        Ok(Dir { file, records: Records::new() })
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
