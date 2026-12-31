//! Open files, and what is done to a file by its path.

use alloc::vec::Vec;
use alloc::{format, string::String};

use command::{ERR_BOUND, ERR_ELSEWHERE};

use crate::error::check;
use crate::{Dir, Error, OwnedStat, Stat, last_error, output, syscall};

/// The last of the descriptors a program is started with.
const STDERR: u64 = 2;

/// The file whose first number is the seconds since the start of 1970.
pub const TIME: &str = "#c/time";

/// An open file, which is closed when it is dropped.  Descriptors 0, 1 and 2 stay
/// open then.
pub struct File(u64);

impl File {
    /// Open the file at `path`: `mode` is [`OREAD`](crate::OREAD) or the like.
    pub fn open(path: &str, mode: u64) -> Result<File, Error> {
        syscall::open(path, mode).map(File).ok_or_else(last_error)
    }

    /// Make the file at `path` with the permissions `perm`, or empty it when it is
    /// there, and open it.  [`DMDIR`](crate::DMDIR) in `perm` makes a directory,
    /// which is opened with [`OREAD`](crate::OREAD).
    pub fn create(path: &str, mode: u64, perm: u32) -> Result<File, Error> {
        syscall::create(path, mode, perm).map(File).ok_or_else(last_error)
    }

    /// Open the file at `path` to write after what it holds, or make it with the
    /// permissions `perm` when it is not there.
    pub fn append(path: &str, perm: u32) -> Result<File, Error> {
        File::append_with(path, 0, perm)
    }

    /// [`File::append`] with the bits `mode` too, such as [`OCEXEC`](crate::OCEXEC).
    pub fn append_with(path: &str, mode: u64, perm: u32) -> Result<File, Error> {
        let mode = crate::OWRITE | mode;
        match File::open(path, mode) {
            Err(err) if err.is_not_found() => File::create(path, mode, perm),
            opened => opened.and_then(|file| {
                let end = file.stat()?.length;
                file.seek(end as i64, crate::SEEK_SET)?;
                Ok(file)
            }),
        }
    }

    /// The two ends of a new pipe: what is written to one is read from the other.
    pub fn pipe() -> Result<(File, File), Error> {
        syscall::pipe().map(|(a, b)| (File(a), File(b))).ok_or_else(last_error)
    }

    /// The open descriptor `fd`, which is the `File`'s to close from now on.
    pub fn from_fd(fd: u64) -> File {
        File(fd)
    }

    /// Descriptor 0.
    pub fn stdin() -> File {
        File(0)
    }

    /// Descriptor 1.
    pub fn stdout() -> File {
        File(1)
    }

    /// The descriptor.
    pub fn fd(&self) -> u64 {
        self.0
    }

    /// Read once into `buf`, and return the number of bytes, 0 at the end of the
    /// file.  Buffered output is written first.  A note that the program handles ends
    /// this with the error `interrupted`.
    pub fn read(&self, buf: &mut [u8]) -> Result<usize, Error> {
        output::flush();
        syscall::read(self.0, buf).ok_or_else(last_error)
    }

    /// Write all of `bytes` at once, after buffered output.  A note that the program
    /// handles does not end this.
    pub fn write(&self, bytes: &[u8]) -> Result<(), Error> {
        output::flush();
        write_whole(self.0, bytes, -1)
    }

    /// Write all of `bytes` at `offset` at once, after buffered output.
    pub fn write_at(&self, bytes: &[u8], offset: i64) -> Result<(), Error> {
        output::flush();
        write_whole(self.0, bytes, offset)
    }

    /// Tell the server of the file that nothing is written, after buffered output.  Some files take
    /// that for a message: the `data` of a window of `acme` loses the text at its address.  The
    /// other calls that write make no request for no bytes, as a text in pieces may have an empty one.
    pub fn write_nothing(&self) -> Result<(), Error> {
        output::flush();
        loop {
            match syscall::pwrite(self.0, b"", -1).ok_or_else(last_error) {
                Err(err) if err == ERR_INTERRUPTED && !crate::note::is_overdue() => {}
                done => return done.map(drop),
            }
        }
    }

    /// Move to `offset`, counted from where [`SEEK_SET`](crate::SEEK_SET) or the
    /// like says, and return how far that is from the start.
    pub fn seek(&self, offset: i64, whence: u64) -> Result<u64, Error> {
        syscall::seek(self.0, offset, whence).ok_or_else(last_error)
    }

    /// Another descriptor for the same open file.
    pub fn dup(&self) -> Result<File, Error> {
        syscall::dup(self.0, -1).map(File).ok_or_else(last_error)
    }

    /// Make the descriptor `fd`, such as 1, one for the same open file.  What it
    /// was before is closed.
    pub fn dup_to(&self, fd: u64) -> Result<(), Error> {
        check(syscall::dup(self.0, fd as i64).is_some())
    }

    /// The stat of the file.
    pub fn stat(&self) -> Result<OwnedStat, Error> {
        whole_stat(|buf| syscall::fstat(self.0, buf))
    }

    /// The path the file was opened by, from `/` or a device such as `#c`.
    pub fn path(&self) -> Result<String, Error> {
        let mut path = [0; crate::path::PATH_MAX];
        let len = syscall::fd2path(self.0, &mut path).ok_or_else(last_error)?;
        let path = core::str::from_utf8(&path[..len]).map_err(|_| "not text")?;
        Ok(path.into())
    }

    /// Whether the file is the console, or that of a window, which a server has.
    pub fn is_console(&self) -> bool {
        let is_right = |ty| ty == u16::from(b'c') || ty == u16::from(b'M');
        self.stat().is_ok_and(|stat| is_right(stat.ty) && stat.name == "cons")
    }

    /// Whether the file is an end of a pipe, on which a seek does nothing.
    pub fn is_pipe(&self) -> bool {
        self.stat().is_ok_and(|stat| stat.ty == u16::from(b'|'))
    }

    /// Whether the file is `/dev/null`.
    pub fn is_null(&self) -> bool {
        self.stat().is_ok_and(|stat| stat.ty == u16::from(b'c') && stat.name == "null")
    }

    /// Change the fields of the file's stat that `change` has set over
    /// [`Stat::unchanged`].
    pub fn wstat(&self, change: &Stat) -> Result<(), Error> {
        check(syscall::fwstat(self.0, change))
    }

    /// The descriptor, which is the caller's to close from now on.
    pub fn into_fd(self) -> u64 {
        core::mem::ManuallyDrop::new(self).0
    }

    /// Close the file, whatever its descriptor, where it matters that this worked.
    pub fn close(self) -> Result<(), Error> {
        let fd = self.0;
        core::mem::forget(self);
        check(syscall::close(fd))
    }
}

impl Drop for File {
    fn drop(&mut self) {
        if self.0 > STDERR {
            let _ = syscall::close(self.0);
        }
    }
}

/// The decimal number that the file at `path`, such as `#c/pid`, starts with, after any
/// blanks.
pub fn file_number(path: &str) -> Result<u64, Error> {
    let mut buf = [0; 128];
    let len = File::open(path, crate::OREAD)?.read(&mut buf)?;
    let text = core::str::from_utf8(&buf[..len]).unwrap_or("");
    let number = text.split_ascii_whitespace().next().and_then(|word| word.parse().ok());
    number.ok_or_else(|| "not a number".into())
}

/// The error of [`open_post`] for a name that another user made.
pub const ERR_OTHERS_POST: &str = "posted by another user";

/// Open the server posted at `path` in `/srv`, unless its name was made by somebody who is neither
/// the user of this process nor the host's owner, as they could serve anything there.  What `none`
/// has posted is nobody's to trust, as any program can be that user.
pub fn open_post(path: &str) -> Result<File, Error> {
    let before = path_stat(path)?;
    let is_owner = |file| Ok::<_, Error>(short_text(file)? == before.uid);
    if before.uid == "none" || !is_owner("/dev/hostowner")? && before.uid != own_user()? {
        return Err(ERR_OTHERS_POST.into());
    }
    let server = File::open(path, crate::ORDWR)?;
    if path_stat(path)?.qid == before.qid { Ok(server) } else { Err(ERR_OTHERS_POST.into()) }
}

/// Whether this process belongs to the host's owner, who can make a name in `/srv` or `#g` though another
/// user has it.
pub fn is_host_owner() -> Result<bool, Error> {
    Ok(short_text("/dev/hostowner")? == own_user()?)
}

/// The user that this process belongs to.
pub fn own_user() -> Result<String, Error> {
    short_text("/dev/user")
}

/// The text of the file at `path`, of fewer than `max` bytes.
pub fn read_text(path: &str, max: usize) -> Result<String, Error> {
    let file = File::open(path, crate::OREAD)?;
    let mut text = Vec::new();
    let mut piece = [0; 1024];
    while let len @ 1.. = file.read(&mut piece)? {
        if text.len() + len >= max {
            return Err("file too long".into());
        }
        text.try_reserve(len).map_err(|_| crate::ERR_NOMEM)?;
        text.extend_from_slice(&piece[..len]);
    }
    String::from_utf8(text).map_err(|_| "not text".into())
}

/// The text of the file at `path`, which is a name.
fn short_text(path: &str) -> Result<String, Error> {
    let mut name = [0; 64];
    let len = File::open(path, crate::OREAD)?.read(&mut name)?;
    Ok(String::from_utf8_lossy(&name[..len]).into())
}

/// The stat of the file at `path`.
pub fn path_stat(path: &str) -> Result<OwnedStat, Error> {
    whole_stat(|buf| syscall::stat(path, buf))
}

/// Change the fields of the stat of the file at `path` that `change` has set over
/// [`Stat::unchanged`].  This is a rename:
///
/// ```ignore
/// libr9::path_wstat("/tmp/old", &Stat { name: "new", ..Stat::unchanged() })?;
/// ```
pub fn path_wstat(path: &str, change: &Stat) -> Result<(), Error> {
    check(syscall::wstat(path, change))
}

/// Remove the file or empty directory at `path`.
pub fn path_remove(path: &str) -> Result<(), Error> {
    check(syscall::remove(path))
}

/// The error for a name that a file has, which a server says when another is to get it.
const ERR_EXISTS: &str = "file already exists";

/// What the name of a file has at its end while another takes its place.  `diskfs -r` knows it too.
pub(crate) const ASIDE: &str = ".~old";

/// Put the file at `new` in the place of the one at `path`, which need not be there.  Both are in
/// one directory.  To change a file so that a loss of power leaves either the old one or the new
/// one whole, write the new one beside it and close it, and then do this.
///
/// The old one is called something else in between.  It gets its name back when this fails, and
/// from [`finish_replace`] when this was cut short.  When that fails too, nothing has the name
/// `path`, and both files are there under their other names.  Only one program at a time may do
/// either for one `path`: two can lose both files.
///
/// This is refused, with both files as they were, with [`ERR_BOUND`] when `path` leads to a file
/// that is only bound there, and with [`ERR_ELSEWHERE`] when `new` is in another directory of those
/// that are bound to one place, or a directory has the name for the time in between.
pub fn path_replace(path: &str, new: &str) -> Result<(), Error> {
    path_replace_with(path, new, Stat::unchanged().mode)
}

/// Do as [`path_replace`] does, and give the file `mode` with its name.  With
/// [`DMTMP`](crate::DMTMP) on the new file and not in `mode`, and a name `path.~PID.N`, `diskfs -r`
/// removes what a loss of power leaves of it beside `path`.  That must not be the only whole copy,
/// so the mark has to go before `path` is written in place.
pub fn path_replace_with(path: &str, new: &str, mode: u32) -> Result<(), Error> {
    let (dir, name) = split(path);
    let aside = format!("{path}{ASIDE}");
    if split(new).0 != dir {
        return Err("not in one directory".into());
    }
    if name.is_empty() || new == aside {
        return Err("bad file name".into());
    }
    finish_replace(path)?;
    match path_stat(path) {
        Err(err) if err.is_not_found() => return set_place(new, name, mode),
        Err(err) => return Err(err),
        Ok(stat) if stat.is_dir() => return Err("is a directory".into()),
        Ok(old) => check_place(path, &old)?,
    }
    check_beside(new, name)?;
    let elsewhere = |err| if err == ERR_EXISTS { ERR_ELSEWHERE.into() } else { err };
    set_name(path, &format!("{name}{ASIDE}")).map_err(elsewhere)?;
    if let Err(err) = set_place(new, name, mode) {
        let is_back = set_name(&aside, name).is_ok();
        return Err(if is_back { elsewhere(err) } else { err });
    }
    // The new file is in place: what is left here goes at the next call.
    let _ = path_remove(&aside);
    Ok(())
}

/// Finish what a [`path_replace`] of `path` left when it was cut short: the old file gets its name
/// back, or goes if the new one is in place.  It stays when `path` leads to that very file, by a
/// bind, and a directory is left alone.  A program does this before it opens such a file.
pub fn finish_replace(path: &str) -> Result<(), Error> {
    let aside = format!("{path}{ASIDE}");
    let old = match path_stat(&aside) {
        Err(err) if err.is_not_found() => return Ok(()),
        old => old?,
    };
    if old.is_dir() {
        return Ok(());
    }
    match path_stat(path) {
        Err(err) if err.is_not_found() => set_name(&aside, split(path).1),
        Err(err) => Err(err),
        Ok(held) if held.is_same_file(&old) => Ok(()),
        Ok(_) => path_remove(&aside),
    }
}

/// Find out whether what `path` leads to, `file`, has its place there: a directory lists what it
/// holds, whatever is bound to that.
pub(crate) fn check_place(path: &str, file: &OwnedStat) -> Result<(), Error> {
    let (dir, name) = split(path);
    let mut entries = Dir::open(if dir.is_empty() { "/" } else { dir })?;
    while let Some(entry) = entries.next_entry()? {
        if entry.name == name && OwnedStat::from(&entry).is_same_file(file) {
            return Ok(());
        }
    }
    if !path_stat(path)?.is_same_file(file) {
        return Err("another program replaces the file".into());
    }
    Err(ERR_BOUND.into())
}

/// Find out whether the file `new` is in the directory that holds `name`: only there it can't
/// have that name too.
pub(crate) fn check_beside(new: &str, name: &str) -> Result<(), Error> {
    let file = File::open(new, crate::OREAD).or_else(|_| File::open(new, crate::OWRITE))?;
    if file.wstat(&Stat { name, ..Stat::unchanged() }).is_err() {
        return Ok(());
    }
    file.wstat(&Stat { name: split(new).1, ..Stat::unchanged() })?;
    Err(ERR_ELSEWHERE.into())
}

/// Give the file at `new` the name `name` and `mode`.  If that fails with the file in its place, the
/// mode is set once more, which also has the server bring the name to its disk.
fn set_place(new: &str, name: &str, mode: u32) -> Result<(), Error> {
    let made = path_stat(new)?;
    path_wstat(new, &Stat { name, mode, ..Stat::unchanged() }).or_else(|err| {
        let path = format!("{}/{name}", split(new).0);
        let is_placed = path_stat(&path).is_ok_and(|placed| placed.is_same_file(&made));
        if !is_placed {
            return Err(err);
        }
        path_wstat(&path, &Stat { mode, ..Stat::unchanged() })
    })
}

fn set_name(path: &str, name: &str) -> Result<(), Error> {
    path_wstat(path, &Stat { name, ..Stat::unchanged() })
}

/// The directory and the name in `path`.
pub(crate) fn split(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap_or((".", path))
}

/// Make the directory at `path` the current one.
pub fn path_chdir(path: &str) -> Result<(), Error> {
    check(syscall::chdir(path))
}

/// The path of the current directory.
pub fn path_current() -> Result<String, Error> {
    File::open(".", crate::OREAD)?.path()
}

/// Have the path `old` name the file at `new`: `how` is [`MREPL`](crate::MREPL) or
/// the like.
pub fn path_bind(new: &str, old: &str, how: u64) -> Result<(), Error> {
    check(syscall::bind(new, old, how))
}

/// Mount the tree called `spec` that the 9P server at the other end of `server`
/// has on `old`: `how` is [`MREPL`](crate::MREPL) or the like.
pub fn path_mount(server: &File, old: &str, how: u64, spec: Option<&str>) -> Result<(), Error> {
    check(syscall::mount(server.0, u64::MAX, old, how, spec))
}

/// Undo the bind or mount of `new` on `old`, or all of them when it is `None`.
pub fn path_unmount(new: Option<&str>, old: &str) -> Result<(), Error> {
    check(syscall::unmount(new, old))
}

/// The stat that `read` puts the record of into a buffer for the longest.
fn whole_stat(read: impl FnOnce(&mut [u8]) -> Option<usize>) -> Result<OwnedStat, Error> {
    let mut record = [0; syscall::WSTAT_MAX];
    let len = read(&mut record).ok_or_else(last_error)?;
    Ok(OwnedStat::from(&Stat::decode(&record[..len])?))
}

/// The error for a call that a note, or a kill, ended.
const ERR_INTERRUPTED: &str = "interrupted";

/// Write all of `bytes` to `fd`, at `offset`, or where the file is when that is
/// -1.  A write that fails for a note has written nothing, and the program goes on
/// only when it has handled the note, so the write is tried again, unless the program
/// aborts and that takes too long.
pub(crate) fn write_whole(fd: u64, mut bytes: &[u8], mut offset: i64) -> Result<(), Error> {
    while !bytes.is_empty() {
        if crate::note::is_overdue() {
            return Err(ERR_INTERRUPTED.into());
        }
        let count = match syscall::pwrite(fd, bytes, offset).ok_or_else(last_error) {
            Err(err) if err == ERR_INTERRUPTED => continue,
            result => result?,
        };
        if count == 0 {
            return Err("nothing was written".into());
        }
        bytes = &bytes[count..];
        if offset >= 0 {
            offset += count as i64;
        }
    }
    Ok(())
}
