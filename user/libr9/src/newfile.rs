//! Files that are whole before anything sees them under their names.

use alloc::{format, string::String};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};
use core::{ptr, slice, str};

use crate::file::{ASIDE, check_beside, check_place, split};
use crate::{
    DMEXCL, DMTMP, ERR_BOUND, ERR_ELSEWHERE, Error, File, OREAD, OWRITE, Stat, finish_replace,
    own_pid, own_user, path_remove, path_replace_with, path_stat, path_wstat,
};

/// The error for a file that isn't a plain one of a mounted server.
const ERR_NOT_PLAIN: &str = "not a plain file";

/// The error for a file whose group the new one can't have.
const ERR_GROUP: &str = "can't keep the group";

/// The errors for a file that can't take the place of another, or of a directory that takes no new
/// ones.  A full or broken disk has others.
const REFUSALS: [&str; 10] = [
    ERR_BOUND,
    ERR_ELSEWHERE,
    ERR_GROUP,
    ERR_NOT_PLAIN,
    "permission denied",
    "unsupported",
    "mounted directory forbids creation",
    "is a mount point",
    "name too long",
    "bad file name",
];

/// The text of the path of the new file of a [`NewFile`], from before it is there until it is in its
/// place, or null, and its length.
static UNFINISHED: AtomicPtr<u8> = AtomicPtr::new(ptr::null_mut());
static UNFINISHED_LEN: AtomicUsize = AtomicUsize::new(0);

/// Whether files are being renamed.
static IS_RENAMING: AtomicBool = AtomicBool::new(false);

/// A file that is being written in place of what its path has.
///
/// A file that is there stays as it is until [`finish`](NewFile::finish).  What is written goes to
/// one beside it, `path.~PID.N`, which then takes its place as by
/// [`path_replace`](crate::path_replace).  So a write that fails, or a loss of power, leaves the old
/// one or the new one whole.  The new one has the old one's permissions and group, and is another file: a
/// program that has the old one open goes on with that.  There must be room for both.
///
/// The new one has the mark for temporary files, [`DMTMP`], until it has its name, if the server
/// knows that: so `diskfs -r` can remove one that a loss of power left.  The old one's mark, if it
/// has one, is not kept.
///
/// Where there is no file yet, one is made and written under its name.  So is one written in place
/// that can't be replaced, such as one of a group that the user isn't in, a device, a file that something is bound to, or one in a
/// directory that takes no new files.  So is one whose group must change, where the server has no files for
/// exclusive use or somebody else gets hold of the new one.  A loss of power can cut such a file short.
///
/// One that is dropped before it is finished is removed, unless it is written in place.  A program
/// that is to do so when a note ends it has [`remove_unfinished`] handle notes, and then has one
/// `NewFile` at a time, made and dropped by the thread that takes the notes.  In a program with more
/// threads the others handle notes by a function of their own.
pub struct NewFile {
    path: String,
    /// The path of the file beside that at `path`, if it is not written in place.
    beside: Option<String>,
    file: Option<File>,
    is_made: bool,
    /// Whether the file beside has [`DMTMP`], and the mode it gets then with its name.
    is_marked: bool,
    mode: u32,
}

impl NewFile {
    /// Start the file at `path`, with the permissions `perm` if there is none.
    pub fn create(path: &str, perm: u32) -> Result<NewFile, Error> {
        match NewFile::beside(path) {
            Err(err) if err.is_not_found() => NewFile::in_place(path, perm, true),
            Err(err) if REFUSALS.iter().any(|refusal| err == *refusal) => {
                NewFile::in_place(path, perm, false)
            }
            started => started,
        }
    }

    fn in_place(path: &str, perm: u32, is_made: bool) -> Result<NewFile, Error> {
        let file = File::create(path, OWRITE, perm)?;
        Ok(NewFile {
            path: path.into(),
            beside: None,
            file: Some(file),
            is_made,
            is_marked: false,
            mode: perm,
        })
    }

    /// Start a file that takes the place of the one at `path`, or fail and change nothing if there
    /// is none or it can't be replaced.
    pub fn beside(path: &str) -> Result<NewFile, Error> {
        let path = path.trim_end_matches('/');
        let old = path_stat(path).or_else(|err| {
            if !err.is_not_found() {
                return Err(err);
            }
            finish_replace(path)?;
            path_stat(path)
        })?;
        if old.is_dir() {
            return Err("is a directory".into());
        }
        if old.ty != u16::from(b'M') || old.qid.ty != 0 {
            return Err(ERR_NOT_PLAIN.into());
        }
        let (_, name) = split(path);
        check_place(path, &old)?;
        let new = free_path(path)?;
        UNFINISHED_LEN.store(new.len(), Ordering::SeqCst);
        UNFINISHED.store(new.as_ptr().cast_mut(), Ordering::SeqCst);
        let mode = old.mode & !DMTMP;
        let mark = if may_unmark() { DMTMP } else { 0 };
        let first = first_mode(mode);
        let file = File::create(&new, OWRITE, mark | first)
            .or_else(|_| File::create(&new, OWRITE, first))
            .inspect_err(|_| forget())?;
        let mut started = NewFile {
            path: path.into(),
            beside: Some(new),
            file: Some(file),
            is_made: false,
            is_marked: false,
            mode,
        };
        started.check(name, &old.gid)?;
        Ok(started)
    }

    /// Find out whether the new file can take the place of the old one, whose name is `name`, and may,
    /// and whether it has the mark.  Give it the group `group` and its mode.
    fn check(&mut self, name: &str, group: &str) -> Result<(), Error> {
        if let Some(new) = &self.beside {
            check_beside(new, name)?;
        }
        File::open(&self.path, OWRITE)?.close()?;
        let made = self.file().stat()?;
        self.is_marked = made.mode & DMTMP != 0;
        if made.gid != group {
            let change = Stat { gid: group, ..Stat::unchanged() };
            self.file().wstat(&change).map_err(|_| ERR_GROUP)?;
            self.reopen().map_err(|_| ERR_GROUP)?;
        }
        if made.mode & !DMTMP != self.mode { self.set_mode(self.mode) } else { Ok(()) }
    }

    /// Open the new file again as the only one who has it.  Who leads the group that it had at first could
    /// have given it another mode and opened it, and this fails while they have it open.  It also fails if
    /// somebody has put another file in its place meanwhile, before anything is written to that.
    fn reopen(&mut self) -> Result<(), Error> {
        let Some(new) = &self.beside else { return Ok(()) };
        let mark = if self.is_marked { DMTMP } else { 0 };
        let with_mode = |mode| Stat { mode, ..Stat::unchanged() };
        let file = self.file();
        file.wstat(&with_mode(self.mode | mark | DMEXCL))?;
        let made = file.stat()?;
        let new = new.clone();
        self.file = None;
        let file = File::open(&new, OWRITE)?;
        if !file.stat()?.is_same_file(&made) {
            return Err(ERR_NOT_PLAIN.into());
        }
        file.wstat(&with_mode(self.mode | mark))?;
        self.file = Some(file);
        Ok(())
    }

    /// Whether there was no file at the path.
    pub fn is_made(&self) -> bool {
        self.is_made
    }

    /// The file, to be written to.
    pub fn file(&self) -> &File {
        self.file.as_ref().expect("the file is open until it is finished")
    }

    pub fn write(&self, bytes: &[u8]) -> Result<(), Error> {
        self.file().write(bytes)
    }

    /// Give the file the permissions `mode`, without the mark for temporary files.
    pub fn set_mode(&mut self, mode: u32) -> Result<(), Error> {
        let mode = mode & !DMTMP;
        self.mode = mode;
        let mode = if self.is_marked { mode | DMTMP } else { mode };
        self.file().wstat(&Stat { mode, ..Stat::unchanged() })
    }

    /// Take the mark off the file at `new`, so that nothing removes it.
    fn unmark(&self, new: &str) -> Result<(), Error> {
        let marked = Stat { mode: self.mode, ..Stat::unchanged() };
        if self.is_marked { path_wstat(new, &marked) } else { Ok(()) }
    }

    /// Put the file, which is whole now, in its place.  When that fails the old one has its name,
    /// or both are there under other names, until `diskfs -r` gives the old one its name back, as
    /// [`path_replace`] says.  Where it is refused with [`ERR_ELSEWHERE`] the old one is written in
    /// place, and the new one goes only once that is done.
    pub fn finish(mut self) -> Result<(), Error> {
        self.file.take().map_or(Ok(()), File::close)?;
        let Some(new) = &self.beside else { return Ok(()) };
        let mode = if self.is_marked { self.mode } else { Stat::unchanged().mode };
        let mut replaced = replace_with(&self.path, new, mode);
        if replaced.is_err_and(|err| err == ERR_ELSEWHERE) {
            forget();
            self.unmark(new)?;
            replaced = copy_over(new, &self.path);
            if replaced.is_err() {
                self.beside = None;
            }
        } else if replaced.is_ok() || path_stat(&self.path).is_err() {
            forget();
            if replaced.is_err() {
                let _ = self.unmark(new);
            }
            self.beside = None;
        }
        replaced
    }
}

/// Do as [`path_replace`](crate::path_replace) does, in a program that has [`remove_unfinished`] handle notes: an
/// `interrupt` waits until one of the files has the name.  `new` may be what a replacement that was
/// cut short left of the old file.
pub fn replace_file(path: &str, new: &str) -> Result<(), Error> {
    replace_with(path, new, Stat::unchanged().mode)
}

/// Do [`replace_file`], and give the file `mode` with its name.
fn replace_with(path: &str, new: &str, mode: u32) -> Result<(), Error> {
    IS_RENAMING.store(true, Ordering::SeqCst);
    let replaced = if new.strip_suffix(ASIDE) == Some(path) && path_stat(path).is_ok() {
        free_path(path).and_then(|other| {
            let had = path_stat(new)?.mode;
            let unmarked = if had & DMTMP == 0 { Stat::unchanged().mode } else { had & !DMTMP };
            let wanted = Stat { name: split(&other).1, mode: unmarked, ..Stat::unchanged() };
            path_wstat(new, &wanted)?;
            path_replace_with(path, &other, mode).inspect_err(|_| {
                let _ = path_wstat(&other, &Stat { name: split(new).1, ..Stat::unchanged() });
            })
        })
    } else {
        let replaced = path_replace_with(path, new, mode);
        let _ = finish_replace(path);
        replaced
    };
    IS_RENAMING.store(false, Ordering::SeqCst);
    replaced
}

/// Write what the file `new` holds to the one at `path`, in place.
fn copy_over(new: &str, path: &str) -> Result<(), Error> {
    let (input, output) = (File::open(new, OREAD)?, File::create(path, OWRITE, 0o666)?);
    let mut block = [0; 8192];
    loop {
        match input.read(&mut block)? {
            0 => return output.close(),
            len => output.write(&block[..len])?,
        }
    }
}

impl Drop for NewFile {
    fn drop(&mut self) {
        self.file = None;
        if let Some(new) = &self.beside {
            let _ = path_remove(new);
            forget();
        }
    }
}

/// Whether this program may take the mark off a file that it has made.  The user `none` owns nothing,
/// so they can't change a mode.
pub fn may_unmark() -> bool {
    own_user().is_ok_and(|user| user != "none")
}

/// Have [`remove_unfinished`] do nothing.
fn forget() {
    UNFINISHED.store(ptr::null_mut(), Ordering::SeqCst);
}

/// A path beside `path` that no file has.
fn free_path(path: &str) -> Result<String, Error> {
    let pid = own_pid()?;
    for number in 0..1000 {
        let new = format!("{path}.~{pid}.{number}");
        match path_stat(&new) {
            Err(err) if err.is_not_found() => return Ok(new),
            Err(err) => return Err(err),
            Ok(_) => {}
        }
    }
    Err("too many files are left beside it".into())
}

/// Handle a note that ends the program: remove the unfinished file of a [`NewFile`].  An
/// `interrupt` that comes while files are renamed does not end it.  For [`on_note`](crate::on_note),
/// or a handler that ends the program to call.
pub fn remove_unfinished(note: &str) -> bool {
    if IS_RENAMING.load(Ordering::SeqCst) {
        return note == "interrupt";
    }
    let path = UNFINISHED.load(Ordering::SeqCst);
    if !path.is_null() {
        // SAFETY: this is the text of a path that a `NewFile` has and doesn't change.  The handler
        // runs in the thread that has the `NewFile`, as that says, and the path is freed only after
        // the pointer is null.
        let path = unsafe { slice::from_raw_parts(path, UNFINISHED_LEN.load(Ordering::SeqCst)) };
        let _ = crate::remove(str::from_utf8(path).unwrap_or(""));
    }
    false
}

/// The permissions that a new file with the mode `mode` in the end is made with.  It has the group of
/// its directory at first, which gets no more than everybody does.
fn first_mode(mode: u32) -> u32 {
    let is_groups_own = mode >> 3 & !mode & 7 != 0;
    mode & if is_groups_own { 0o707 } else { 0o777 }
}
