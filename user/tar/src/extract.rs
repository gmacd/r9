//! Reading an archive.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{
    DMDIR, Date, Error, File, Mode, Output, OwnedStat, Stat, path_stat, path_wstat, report,
};
use tar::{Kind, Member, Options, RECORD, Reader, Verb, destination, is_asked_for};

use crate::source::{Archive, identity};

/// What the files are made from.
struct Extraction<'a> {
    reader: Reader<Archive>,
    /// What the stat of the archive is, by which it is known among the files that are made.
    archive: Option<OwnedStat>,
    options: &'a Options<'a>,
    buf: Vec<u8>,
    /// The directories that were made, each with the last member that is about it.
    directories: BTreeMap<String, Option<Member>>,
}

/// Print or make the members of the archive that the options say, or those that `asked` has.
pub fn read(options: &Options, asked: &[&str]) -> Result<(), Error> {
    let file = match options.archive {
        Some(name) => File::open(name, libr9::OREAD)?,
        None => File::stdin(),
    };
    let archive = identity(&file);
    let source = Archive::new(file, options.ignores_errors);
    let mut extraction = Extraction {
        reader: Reader::new(source, options.skips_damage),
        archive,
        options,
        buf: alloc::vec![0; RECORD],
        directories: BTreeMap::new(),
    };
    let mut out = Output::stdout();
    let mut was_found = alloc::vec![false; asked.len()];
    let mut is_empty = true;
    while let Some(member) = extraction.reader.next_member()? {
        is_empty = false;
        let mut is_wanted = asked.is_empty();
        for (asked, was_found) in asked.iter().zip(&mut was_found) {
            if is_asked_for(&member.name, asked) {
                (is_wanted, *was_found) = (true, true);
            }
        }
        match options.verb {
            _ if !is_wanted => {}
            Verb::Extract => extraction.make(member)?,
            _ => print(&mut out, &member, options.is_verbose),
        }
    }
    extraction.finish_directories();
    if extraction.reader.was_damaged() {
        report("archive", "is damaged, and a part was passed over".into());
    }
    if !extraction.reader.has_end() {
        if is_empty {
            return Err("is empty".into());
        }
        libr9::eprintln!("tar: the archive has no end, and may be a part of one");
    }
    for (asked, _) in asked.iter().zip(was_found).filter(|(_, was_found)| !was_found) {
        report(asked, "not in the archive".into());
    }
    Ok(())
}

fn print(out: &mut Output, member: &Member, is_verbose: bool) {
    if is_verbose {
        let directory = if member.kind == Kind::Directory { DMDIR } else { 0 };
        let date = Date::from_seconds(member.mtime.into());
        write!(
            out,
            "{} {:8} {} {:2} {:02}:{:02} {} ",
            Mode(member.mode | directory),
            member.size,
            date.month_name(),
            date.day,
            date.hour,
            date.minute,
            date.year
        );
    }
    writeln!(out, "{}", member.name);
}

impl Extraction<'_> {
    /// Make the file of `member`.  Only an error that leaves nothing to go on with is returned.
    fn make(&mut self, member: Member) -> Result<(), Error> {
        let Some(path) = destination(&member.name, self.options.is_free) else {
            report(&member.name, "leads out of the directory, and is left out".into());
            return Ok(());
        };
        let made = match member.kind {
            Kind::Directory => self.make_directory(&path, &member),
            Kind::File => match self.create(&path, member.mode) {
                Ok(Some(file)) => {
                    self.copy(&path, &file)?;
                    if self.options.sets_times {
                        set(&member, |change| file.wstat(change)).map(|()| true)
                    } else {
                        Ok(true)
                    }
                }
                Ok(None) => Ok(false),
                Err(err) => Err(err),
            },
            Kind::Other(what) => {
                Err(alloc::format!("is a {what}, which can't be made").as_str().into())
            }
        };
        match made {
            Ok(true) if self.options.is_verbose => libr9::eprintln!("{path}"),
            Ok(_) => {}
            Err(err) => report(&path, err),
        }
        if member.kind == Kind::Directory && matches!(made, Ok(true)) && self.options.sets_times {
            self.directories.insert(path.trim_end_matches('/').into(), Some(member));
        }
        Ok(())
    }

    /// Make the directory at `path`, and return whether it wasn't there before the extraction.
    fn make_directory(&mut self, path: &str, member: &Member) -> Result<bool, Error> {
        match path_stat(path) {
            Ok(stat) if stat.is_dir() => {
                return Ok(self.directories.contains_key(path.trim_end_matches('/')));
            }
            Ok(_) if self.options.is_keeping => return Ok(false),
            Ok(_) => return Err("is there and is no directory".into()),
            Err(_) => {}
        }
        self.make_with_parents(path, libr9::OREAD, DMDIR | 0o700 | member.mode).map(|_| true)
    }

    /// The file at `path`, empty, or `None` when it is there and stays.
    fn create(&mut self, path: &str, mode: u32) -> Result<Option<File>, Error> {
        if let Ok(stat) = path_stat(path) {
            if self.options.is_keeping {
                return Ok(None);
            }
            if stat.is_dir() {
                return Err("is a directory".into());
            }
            if self.archive.as_ref().is_some_and(|archive| archive.may_be_same_file(&stat)) {
                return Err("is the archive, and is left alone".into());
            }
        }
        self.make_with_parents(path, libr9::OWRITE, mode).map(Some)
    }

    /// Copy the bytes of the member to `file`, which is at `path`.
    fn copy(&mut self, path: &str, file: &File) -> Result<(), Error> {
        loop {
            match self.reader.read(&mut self.buf)? {
                0 => return Ok(()),
                len => file.write(&self.buf[..len]).unwrap_or_else(|err| libr9::fail(path, err)),
            }
        }
    }

    /// Create the file at `path`, and the directories above it that aren't there.
    fn make_with_parents(
        &mut self,
        path: &str,
        open_mode: u64,
        permissions: u32,
    ) -> Result<File, Error> {
        let made = File::create(path, open_mode, permissions);
        if made.is_ok() || !path.contains('/') {
            return made;
        }
        for (at, _) in path.match_indices('/').filter(|(at, _)| *at > 0) {
            if path_stat(&path[..at]).is_err() {
                File::create(&path[..at], libr9::OREAD, DMDIR | 0o777)?;
                self.directories.insert(path[..at].into(), None);
            }
        }
        File::create(path, open_mode, permissions)
    }

    /// Set the times of the directories that were made, those in others first.
    fn finish_directories(&mut self) {
        for (path, member) in core::mem::take(&mut self.directories).into_iter().rev() {
            let Some(member) = member else { continue };
            if let Err(err) = set(&member, |change| path_wstat(&path, change)) {
                report(&path, err);
            }
        }
    }
}

/// Set the time and the mode of `member` with `wstat`, and the group and the owner if that can be.
fn set(member: &Member, wstat: impl Fn(&Stat) -> Result<(), Error>) -> Result<(), Error> {
    let directory = if member.kind == Kind::Directory { DMDIR } else { 0 };
    let mode = directory | member.mode;
    let done = wstat(&Stat { mode, mtime: member.mtime, ..Stat::unchanged() });
    for change in [
        Stat { gid: &member.group, ..Stat::unchanged() },
        Stat { uid: &member.user, ..Stat::unchanged() },
    ] {
        let _ = wstat(&change);
    }
    done
}
