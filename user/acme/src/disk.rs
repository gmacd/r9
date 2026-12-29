//! The files that the editor reads and writes.

use alloc::vec::Vec;

use acme::Files;
use libr9::{Dir, ERR_NOMEM, Error, File, OwnedStat, Stat};

/// The most bytes that a text is read of, as some files have no end.
const LARGEST: usize = 256 << 20;

/// The milliseconds to wait for the next bytes of a file: `/dev/cons` may never have any.
const PATIENCE: u64 = 5000;

const BLOCK: usize = 8192;

pub struct Disk;

impl Files for Disk {
    /// A file whose replacement was cut short is there again first.
    fn stat(&mut self, path: &str) -> Result<OwnedStat, Error> {
        libr9::path_stat(path).or_else(|err| {
            if err.is_not_found() {
                libr9::finish_replace(path)?;
            }
            libr9::path_stat(path)
        })
    }

    fn read(&mut self, path: &str) -> Result<Vec<u8>, Error> {
        let file = File::open(path, libr9::OREAD)?;
        let mut bytes = Vec::new();
        let mut block = [0; BLOCK];
        loop {
            libr9::alarm(PATIENCE);
            let read = file.read(&mut block);
            libr9::alarm(0);
            let len = match read {
                Err(err) if err.is_interrupted() => return Err("nothing came to read".into()),
                read => read?,
            };
            if len == 0 {
                return Ok(bytes);
            }
            if bytes.len() + len > LARGEST {
                return Err("file too large".into());
            }
            bytes.try_reserve(len).map_err(|_| ERR_NOMEM)?;
            bytes.extend_from_slice(&block[..len]);
        }
    }

    fn list(&mut self, path: &str) -> Result<Vec<OwnedStat>, Error> {
        Dir::open(path)?.read_all()
    }

    fn check_writable(&mut self, path: &str) -> Result<(), Error> {
        File::open(path, libr9::OWRITE).map(drop)
    }

    fn write(&mut self, path: &str, mode: u32, pieces: [&[u8]; 2]) -> Result<(), Error> {
        let file = File::create(path, libr9::OWRITE, mode)?;
        pieces.into_iter().try_for_each(|piece| file.write(piece))?;
        file.close()
    }

    fn set_mode(&mut self, path: &str, mode: u32) -> Result<(), Error> {
        libr9::path_wstat(path, &Stat { mode, ..Stat::unchanged() })
    }

    fn replace(&mut self, path: &str, new: &str) -> Result<(), Error> {
        libr9::path_replace(path, new)
    }

    fn remove(&mut self, path: &str) -> Result<(), Error> {
        libr9::path_remove(path)
    }
}
