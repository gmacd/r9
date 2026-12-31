//! What `cp` and `mv` share: the operands `file ... target`, and the copy of a
//! file.

use alloc::vec::Vec;

use crate::{DMTMP, Error, File, NewFile, OREAD, OwnedStat, path, path_stat, report};

/// The path of the file at fault, and what went wrong with it.
pub type Fault<'a> = (&'a str, Error);

/// The bytes a copy reads and writes at once.
const BLOCK: usize = 8192;

/// Do `work` on each file of the operands `file ... target` and the path it goes
/// to: `target`, or the file's own name in `target` when that is a directory.  A
/// fault is [`report`]ed and the next file gets its turn.  Returns whether the
/// operands were right: at least two, and only two when `target` is no directory.
pub fn each_target<'a>(
    operands: impl Iterator<Item = &'a str>,
    mut work: impl for<'b> FnMut(&'b str, &'b str) -> Result<(), Fault<'b>>,
) -> bool {
    let operands: Vec<&str> = operands.collect();
    let Some((target, files @ [_, more @ ..])) = operands.split_last() else { return false };
    let is_dir = path_stat(target).is_ok_and(|stat| stat.is_dir());
    if !is_dir && !more.is_empty() {
        return false;
    }
    for file in files {
        let mut buf = [0; path::PATH_MAX];
        let dest = if is_dir { path_in(target, file, &mut buf) } else { Ok(*target) };
        let done = dest.map_err(|err| (*file, err)).and_then(|dest| work(file, dest));
        if let Err((path, err)) = done {
            report(path, err)
        }
    }
    true
}

/// The path of `file` in the directory `dir`, written into `buf`.  The name is that
/// of its stat, for the last element of `file` may be `..`.
fn path_in<'a>(dir: &str, file: &str, buf: &'a mut [u8]) -> Result<&'a str, Error> {
    path::join(dir, &path_stat(file)?.name, buf)
}

/// Whether `source` and `dest`, which had the stats `stat` and then `old`, may be one file: a
/// copy would empty it.  Nothing tells one that is reached by two mounts of its server from two
/// that have the same number, name and stat, so those are taken for one when they hold the same.
/// While the source is changed by another program nothing can be told, and they are too.
pub fn may_be_one(source: &str, stat: &OwnedStat, dest: &str, old: &OwnedStat) -> bool {
    if !old.is_twin(stat) || stat.is_dir() {
        return old.is_same_file(stat);
    }
    let is_alike = || holds_same(source, dest, stat.length).unwrap_or(true);
    old.is_unchanged(stat) && is_alike()
        || !path_stat(source).is_ok_and(|now| now.is_unchanged(stat))
}

/// Whether the first `len` bytes of two files are the same.
fn holds_same(one: &str, other: &str, len: u64) -> Result<bool, Error> {
    let (one, other) = (File::open(one, OREAD)?, File::open(other, OREAD)?);
    let mut blocks = [[0; BLOCK]; 2];
    let mut left = len;
    while left > 0 {
        let want = left.min(BLOCK as u64) as usize;
        let [a, b] = &mut blocks;
        let (a, b) = (fill(&one, &mut a[..want])?, fill(&other, &mut b[..want])?);
        if a != b {
            return Ok(false);
        }
        if a.len() < want {
            break;
        }
        left -= want as u64;
    }
    Ok(true)
}

/// Read into `block` until it is full or the file ends, and return what was read.
fn fill<'a>(file: &File, block: &'a mut [u8]) -> Result<&'a [u8], Error> {
    let mut len = 0;
    while len < block.len() {
        match file.read(&mut block[len..])? {
            0 => break,
            count => len += count,
        }
    }
    Ok(&block[..len])
}

/// A copy of a plain file that has been started, as a [`NewFile`].
pub struct Copying<'a> {
    source: &'a str,
    dest: &'a str,
    input: File,
    output: NewFile,
    mode: u32,
}

impl<'a> Copying<'a> {
    /// Open `source`, and start a file for `dest` with its mode, but for the mark of a temporary
    /// one, or with that of a file that is there.
    /// A directory as either is refused, and so are two paths of one file, as far as
    /// [`may_be_one`] can tell.
    pub fn start(source: &'a str, dest: &'a str) -> Result<Copying<'a>, Fault<'a>> {
        let stat = path_stat(source).map_err(|err| (source, err))?;
        if stat.is_dir() {
            return Err((source, "is a directory".into()));
        }
        if let Ok(old) = path_stat(dest) {
            if may_be_one(source, &stat, dest, &old) {
                return Err((source, "cannot copy a file onto itself".into()));
            }
            if old.is_dir() {
                return Err((dest, "is a directory".into()));
            }
        }
        let input = File::open(source, OREAD).map_err(|err| (source, err))?;
        let mode = stat.mode & !DMTMP;
        let output = NewFile::create(dest, mode).map_err(|err| (dest, err))?;
        Ok(Copying { source, dest, input, output, mode })
    }

    /// Whether there was no file at the target.
    pub fn is_made(&self) -> bool {
        self.output.is_made()
    }

    /// Copy the bytes, give a target that was there the source's mode too with
    /// `preserve`, and put it in its place.  After a fault a target that was there is as it was,
    /// unless it can only be written in place, and a new one has what was written before it.
    pub fn finish(mut self, preserve: bool) -> Result<(), Fault<'a>> {
        let mut block = [0; BLOCK];
        loop {
            match self.input.read(&mut block).map_err(|err| (self.source, err))? {
                0 => break,
                len => self.output.write(&block[..len]).map_err(|err| (self.dest, err))?,
            }
        }
        let is_set = preserve && !self.output.is_made();
        let set = if is_set { self.output.set_mode(self.mode) } else { Ok(()) };
        set.and_then(|()| self.output.finish()).map_err(|err| (self.dest, err))
    }
}
