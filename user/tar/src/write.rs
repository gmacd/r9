//! Writing an archive.

use alloc::string::String;
use alloc::vec::Vec;

use libr9::{Dir, Error, File, OwnedStat, path, report};
use tar::{Format, Kind, Member, Options, RECORD, Reader, Verb, end, header, padding};

use crate::source::{Archive, ERRORS_MAX, identity};

/// The permissions of a new archive.
const PERMISSIONS: u32 = 0o666;

/// An archive that is written.
struct Writer<'a> {
    file: File,
    /// What its stat was, by which it is known among the files.
    stat: Option<OwnedStat>,
    record: Vec<u8>,
    /// Where in the archive the next byte goes.
    position: u64,
    format: &'a Format,
    is_verbose: bool,
    ignores_errors: bool,
}

/// Write `files` into the archive that the options say.
pub fn write(options: &Options, files: &[&str]) -> Result<(), Error> {
    let (file, position) = match options.archive {
        None => (File::stdout(), 0),
        Some(name) if options.verb == Verb::Create => {
            (File::create(name, libr9::OWRITE, PERMISSIONS)?, 0)
        }
        Some(name) => at_end(File::open(name, libr9::ORDWR)?)?,
    };
    let mut writer = Writer {
        stat: identity(&file),
        file,
        record: Vec::with_capacity(RECORD),
        position,
        format: &options.format,
        is_verbose: options.is_verbose,
        ignores_errors: options.ignores_errors,
    };
    for file in files {
        let mut buf = [0; path::PATH_MAX];
        match path::clean(file, &mut buf) {
            Ok(name) => {
                if name == ".." || name.starts_with("../") {
                    libr9::eprintln!("tar: {name}: a name with .. is made only with R");
                }
                writer.add(name)?;
            }
            Err(err) => report(file, err),
        }
    }
    writer.put(&end(writer.position))?;
    writer.flush()
}

/// The archive `file` at the place where its end begins, and that place.
fn at_end(file: File) -> Result<(File, u64), Error> {
    let mut reader = Reader::new(Archive::new(file, false), false);
    while reader.next_member()?.is_some() {}
    let end = reader.end();
    let file = reader.into_source().file;
    file.seek(end.try_into().map_err(|_| "too large")?, 0)?;
    Ok((file, end))
}

impl Writer<'_> {
    /// Add the file `name`, and what is in it.  Only an error that spoils the archive is returned.
    fn add(&mut self, name: &str) -> Result<(), Error> {
        match File::open(name, libr9::OREAD).and_then(|file| Ok((file.stat()?, file))) {
            Ok((stat, _)) if self.stat.as_ref().is_some_and(|own| own.is_same_file(&stat)) => {
                report(name, "is the archive, and is left out".into());
                Ok(())
            }
            Ok((stat, file)) if stat.is_dir() => {
                drop(file);
                self.add_directory(name, stat)
            }
            Ok((stat, file)) => self.add_file(name, stat, &file),
            Err(err) => {
                report(name, err);
                Ok(())
            }
        }
    }

    fn add_directory(&mut self, name: &str, stat: OwnedStat) -> Result<(), Error> {
        if !self.put_header(name, stat, Kind::Directory)? {
            return Ok(());
        }
        let mut entries = match Dir::open(name).and_then(|mut dir| dir.read_all()) {
            Ok(entries) => entries,
            Err(err) => {
                report(name, err);
                return Ok(());
            }
        };
        entries.sort_by(OwnedStat::by_name);
        for entry in entries {
            let inner = if name == "." && !entry.name.starts_with('#') {
                entry.name
            } else {
                alloc::format!("{}/{}", name.trim_end_matches('/'), entry.name)
            };
            self.add(&inner)?;
        }
        Ok(())
    }

    fn add_file(&mut self, name: &str, stat: OwnedStat, file: &File) -> Result<(), Error> {
        let size = stat.length;
        if !self.put_header(name, stat, Kind::File)? {
            return Ok(());
        }
        let mut buf = alloc::vec![0; RECORD];
        let mut left = size;
        let mut is_short = false;
        let mut errors = 0;
        while left > 0 {
            let most = usize::try_from(left).unwrap_or(usize::MAX).min(buf.len());
            let mut len = 0;
            if !is_short {
                match file.read(&mut buf[..most]) {
                    Ok(0) => {
                        report(name, "has got shorter, and zeros are in its place".into());
                        is_short = true;
                    }
                    Ok(count) => (len, errors) = (count, 0),
                    Err(err) => {
                        report(name, err);
                        errors += 1;
                        buf[..most].fill(0);
                        len = most;
                        let next = (size - left + most as u64) as i64;
                        is_short = !self.ignores_errors
                            || errors == ERRORS_MAX
                            || file.seek(next, 0).is_err();
                    }
                }
            }
            if len == 0 {
                buf[..most].fill(0);
                len = most;
            }
            self.put(&buf[..len])?;
            left -= len as u64;
        }
        self.put(&[0; tar::BLOCK][..padding(size)])?;
        if self.is_verbose {
            libr9::eprintln!("{name}");
        }
        Ok(())
    }

    /// Write the header of the file `name`, and return whether its name had room.
    fn put_header(&mut self, name: &str, stat: OwnedStat, kind: Kind) -> Result<bool, Error> {
        let member = Member {
            name: String::from(name),
            kind,
            mode: stat.mode & 0o777,
            size: if kind == Kind::File { stat.length } else { 0 },
            mtime: stat.mtime,
            user: stat.uid,
            group: stat.gid,
        };
        let Some(blocks) = header(&member, self.format) else {
            report(name, "name too long for this format".into());
            return Ok(false);
        };
        self.put(&blocks)?;
        Ok(true)
    }

    fn put(&mut self, mut bytes: &[u8]) -> Result<(), Error> {
        self.position += bytes.len() as u64;
        while !bytes.is_empty() {
            let (now, rest) = bytes.split_at(bytes.len().min(RECORD - self.record.len()));
            self.record.extend_from_slice(now);
            bytes = rest;
            if self.record.len() == RECORD {
                self.flush()?;
            }
        }
        Ok(())
    }

    fn flush(&mut self) -> Result<(), Error> {
        let done = if self.record.is_empty() { Ok(()) } else { self.file.write(&self.record) };
        self.record.clear();
        done
    }
}
