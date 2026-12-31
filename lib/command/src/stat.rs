//! The stat records of files and directories.

use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;

use ninep::{QTTMP, Qid, Stat};

use crate::{Error, grow};

/// A [`Stat`] that has its own strings, to be kept after the buffer it came from
/// is used again.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OwnedStat {
    /// The kind of device the file is on.
    pub ty: u16,
    /// Which device of its kind the file is on, or which mount.
    pub dev: u32,
    pub qid: Qid,
    /// The permissions, and [`DMDIR`](ninep::DMDIR) for a directory.
    pub mode: u32,
    /// When the file was last read, in seconds since the start of 1970.
    pub atime: u32,
    /// When the file was last written, in seconds since the start of 1970.
    pub mtime: u32,
    pub length: u64,
    pub name: String,
    pub uid: String,
    pub gid: String,
    /// Who last changed the file.
    pub muid: String,
}

impl OwnedStat {
    /// Whether the file is a directory.
    pub fn is_dir(&self) -> bool {
        self.qid.is_dir()
    }

    /// Whether both are of one file, whatever names it was reached by.
    pub fn is_same_file(&self, other: &OwnedStat) -> bool {
        let id = |stat: &OwnedStat| (stat.ty, stat.dev, stat.qid.path, stat.qid.ty & !QTTMP);
        id(self) == id(other)
    }

    /// Whether both may be of one file.  A server that is mounted twice has a `dev` for each
    /// mount, and nothing says that its files are the same ones.  Two that differ in no more
    /// than that and in when they were read are taken for one, to be safe.
    pub fn may_be_same_file(&self, other: &OwnedStat) -> bool {
        self.is_same_file(other) || self.is_twin(other) && self.is_unchanged(other)
    }

    /// Whether both have one number and one name on two mounts, as a file has that is reached by
    /// both, whatever is written to it between the two stats.
    pub fn is_twin(&self, other: &OwnedStat) -> bool {
        let id = |stat: &OwnedStat| (stat.ty, stat.qid.path, stat.qid.ty);
        let is_mounted = self.ty == u16::from(b'M') && self.dev != other.dev;
        is_mounted && id(self) == id(other) && self.name == other.name
    }

    /// Whether both say the same, except for the mount and when the file was read.
    pub fn is_unchanged(&self, other: &OwnedStat) -> bool {
        OwnedStat { dev: other.dev, atime: other.atime, ..self.clone() } == *other
    }

    /// The order by name, in bytes.
    pub fn by_name(&self, other: &OwnedStat) -> Ordering {
        self.name.cmp(&other.name)
    }

    /// The order by when the file was last written, latest first, and by name for
    /// files of one time.
    pub fn by_time(&self, other: &OwnedStat) -> Ordering {
        other.mtime.cmp(&self.mtime).then_with(|| self.by_name(other))
    }
}

impl From<&Stat<'_>> for OwnedStat {
    fn from(stat: &Stat) -> OwnedStat {
        OwnedStat {
            ty: stat.ty,
            dev: stat.dev,
            qid: stat.qid,
            mode: stat.mode,
            atime: stat.atime,
            mtime: stat.mtime,
            length: stat.length,
            name: stat.name.into(),
            uid: stat.uid.into(),
            gid: stat.gid.into(),
            muid: stat.muid.into(),
        }
    }
}

/// The records read from a directory and not yet taken.
#[derive(Default)]
pub struct Records {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
}

impl Records {
    /// No records, which take no memory.
    pub const fn new() -> Records {
        Records { bytes: Vec::new(), start: 0, end: 0 }
    }

    /// The next record, or `None` at the end of the directory.  `read` reads as
    /// many whole records as fit, as the kernel does, and 0 bytes at the end.  One
    /// always fits, because the kernel passes on none over 1073 bytes, whatever a
    /// server sends.  After a record that is not sound, those read with it are skipped.
    pub fn next(
        &mut self,
        mut read: impl FnMut(&mut [u8]) -> Result<usize, Error>,
    ) -> Result<Option<Stat<'_>>, Error> {
        if self.start == self.end {
            (self.start, self.end) = (0, 0);
            if self.bytes.is_empty() {
                grow(&mut self.bytes)?;
            }
            self.end = read(&mut self.bytes)?;
        }
        let records = &self.bytes[self.start..self.end];
        if records.is_empty() {
            return Ok(None);
        }
        let start = core::mem::replace(&mut self.start, self.end);
        let stat = Stat::decode(records)?;
        self.start = start + ninep::record_len(records)?;
        Ok(Some(stat))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ERR_NOMEM;
    use crate::testalloc::with_allocations;
    use alloc::format;
    use alloc::vec;

    fn record(name: &str) -> Vec<u8> {
        let stat = Stat { name, uid: "r9", length: 7, ..Stat::unchanged() };
        let mut bytes = vec![0; stat.encoded_len().expect("a length")];
        stat.encode(&mut bytes).expect("it encodes");
        bytes
    }

    /// A directory of `records`, read as the kernel reads one.
    fn dir(records: &[Vec<u8>]) -> impl FnMut(&mut [u8]) -> Result<usize, Error> {
        let mut left = records.iter().peekable();
        move |buf| {
            let mut len = 0;
            while let Some(record) = left.next_if(|record| len + record.len() <= buf.len()) {
                buf[len..len + record.len()].copy_from_slice(record);
                len += record.len();
            }
            Ok(len)
        }
    }

    fn names(records: &[Vec<u8>]) -> Result<Vec<String>, Error> {
        let (mut entries, mut read) = (Records::new(), dir(records));
        let mut names = Vec::new();
        while let Some(stat) = entries.next(&mut read)? {
            names.push(stat.name.into());
        }
        Ok(names)
    }

    #[test]
    fn a_directory_gives_each_record_over_many_reads() {
        let want: Vec<String> = (0..1000).map(|i| format!("file{i}")).collect();
        let records: Vec<_> = want.iter().map(|name| record(name)).collect();
        assert_eq!(names(&records), Ok(want));
        assert_eq!(names(&[]), Ok(vec![]));
    }

    #[test]
    fn a_file_is_known_by_its_device_and_qid() {
        let qid = Qid { path: 7, version: 1, ty: 0 };
        let stat = Stat { ty: 77, dev: 2, qid, name: "a", ..Stat::unchanged() };
        let same = |other: Stat| OwnedStat::from(&stat).is_same_file(&OwnedStat::from(&other));
        assert!(same(Stat { name: "b", qid: Qid { version: 2, ..qid }, length: 0, ..stat }));
        assert!(same(Stat { qid: Qid { ty: QTTMP, ..qid }, ..stat }), "the mark was taken off");
        assert!(!same(Stat { dev: 3, ..stat }));
        assert!(!same(Stat { ty: 0, ..stat }));
        assert!(!same(Stat { qid: Qid { path: 8, ..qid }, ..stat }));
    }

    #[test]
    fn a_file_of_another_mount_may_be_the_same() {
        let qid = Qid { path: 7, version: 1, ty: 0 };
        let stat = Stat { ty: 77, dev: 2, qid, name: "a", ..Stat::unchanged() };
        let may = |one: Stat, other: Stat| {
            OwnedStat::from(&one).may_be_same_file(&OwnedStat::from(&other))
        };
        assert!(may(stat, Stat { dev: 3, atime: 1, ..stat }));
        assert!(may(stat, Stat { name: "b", length: 0, ..stat }));
        assert!(!may(stat, Stat { dev: 3, length: 0, ..stat }));
        assert!(!may(stat, Stat { dev: 3, mtime: 1, ..stat }));
        assert!(!may(stat, Stat { dev: 3, qid: Qid { version: 2, ..qid }, ..stat }));
        assert!(!may(Stat { ty: 99, ..stat }, Stat { ty: 99, dev: 3, ..stat }));

        let twin = |other: Stat| OwnedStat::from(&stat).is_twin(&OwnedStat::from(&other));
        assert!(twin(Stat { dev: 3, length: 0, qid: Qid { version: 2, ..qid }, ..stat }));
        assert!(!twin(Stat { length: 0, ..stat }));
        assert!(!twin(Stat { dev: 3, name: "b", ..stat }));
        assert!(!twin(Stat { dev: 3, qid: Qid { path: 8, ..qid }, ..stat }));
    }

    #[test]
    fn files_are_ordered_by_name_or_latest_first() {
        let files = [("b", 5), ("é", 5), ("a", 1), ("Z", 5), ("ab", 9), ("c", u32::MAX)];
        let mut files =
            files.map(|(name, mtime)| OwnedStat::from(&Stat { name, mtime, ..Stat::unchanged() }));
        let names = |files: &[OwnedStat]| -> Vec<String> {
            files.iter().map(|file| file.name.clone()).collect()
        };
        files.sort_by(OwnedStat::by_name);
        assert_eq!(names(&files), ["Z", "a", "ab", "b", "c", "é"]);
        files.reverse();
        files.sort_by(OwnedStat::by_time);
        assert_eq!(names(&files), ["c", "ab", "Z", "b", "é", "a"]);
    }

    #[test]
    fn a_bad_record_is_an_error_and_is_passed() {
        let good = record("good");
        let mut reads = [[&good[..], &good[..9]].concat(), good.clone(), vec![]].into_iter();
        let mut read = |buf: &mut [u8]| {
            let bytes = reads.next().expect("a read");
            buf[..bytes.len()].copy_from_slice(&bytes);
            Ok(bytes.len())
        };
        let mut entries = Records::new();
        assert_eq!(entries.next(&mut read).map(|stat| stat.is_some()), Ok(true));
        assert_eq!(entries.next(&mut read), Err(ninep::ERR_TRUNCATED.into()));
        assert_eq!(entries.next(&mut read).map(|stat| stat.is_some()), Ok(true));
        assert_eq!(entries.next(&mut read), Ok(None));
    }

    #[test]
    fn no_memory_is_an_error() {
        let (mut entries, mut read) = (Records::new(), dir(&[]));
        let result = with_allocations(0, || entries.next(&mut read).map(|_| ()));
        assert_eq!(result, Err(ERR_NOMEM.into()));
    }
}
