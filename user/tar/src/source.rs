//! An archive that is read.

use alloc::vec::Vec;

use libr9::{Error, File, OwnedStat, report};
use tar::{RECORD, Source};

/// The largest step that a seek takes at once.
const FAR: u64 = i64::MAX as u64;

/// How many errors one after another are ignored, as a file that is gone has no end of them.
pub const ERRORS_MAX: usize = 100;

/// The stat of an archive, by which it is known among other files, unless it is no file with a
/// place of its own.
pub fn identity(file: &File) -> Option<OwnedStat> {
    let has_none = file.is_pipe() || file.is_console() || file.is_null();
    file.stat().ok().filter(|_| !has_none)
}

/// The file of an archive, read by whole records.
pub struct Archive {
    pub file: File,
    record: Vec<u8>,
    /// The part of the record that is still to be given.
    from: usize,
    to: usize,
    can_seek: bool,
    ignores_errors: bool,
    errors: usize,
}

impl Archive {
    pub fn new(file: File, ignores_errors: bool) -> Archive {
        let can_seek = !file.is_pipe() && !file.is_console() && file.seek(0, 1).is_ok();
        let record = alloc::vec![0; RECORD];
        Archive { file, record, from: 0, to: 0, can_seek, ignores_errors, errors: 0 }
    }

    /// Read the next record.  An error that is ignored gives zeros.
    fn refill(&mut self) -> Result<(), Error> {
        self.from = 0;
        self.to = match self.file.read(&mut self.record) {
            Ok(len) => {
                self.errors = 0;
                len
            }
            Err(err) if self.ignores_errors && self.can_seek && self.errors < ERRORS_MAX => {
                self.errors += 1;
                report("ignored", err);
                self.file.seek(RECORD as i64, 1)?;
                self.record.fill(0);
                RECORD
            }
            Err(err) => return Err(err),
        };
        Ok(())
    }
}

impl Source for Archive {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize, Error> {
        if self.from == self.to {
            self.refill()?;
        }
        let len = buf.len().min(self.to - self.from);
        buf[..len].copy_from_slice(&self.record[self.from..self.from + len]);
        self.from += len;
        Ok(len)
    }

    fn skip(&mut self, count: u64) -> Result<bool, Error> {
        let here = (self.to - self.from) as u64;
        if count <= here {
            self.from += count as usize;
            return Ok(true);
        }
        if !self.can_seek || count - here > FAR {
            return Ok(false);
        }
        self.file.seek((count - here) as i64, 1)?;
        self.from = self.to;
        Ok(true)
    }
}
