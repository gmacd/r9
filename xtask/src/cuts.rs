//! What a disk may hold when the machine stops.  QEMU's `blklogwrites` keeps a log of each
//! write and flush, in the format of Linux's `dm-log-writes`: numbers are little-endian, and
//! each part begins at a sector of the log.
//!
//! | the log's first sector | |
//! |---|---|
//! | 0, 8 | [`MAGIC`] and the version, 1 |
//! | 16, 24 | the number of entries, and the bytes of a sector in four |
//!
//! | entry, a sector, and then its data | |
//! |---|---|
//! | 0, 8 | the first sector written, and how many |
//! | 16 | flags, 1 for a flush |
//!
//! A write that was not flushed may be lost, and the disk may do later ones first.  A file
//! system can't go by its order then, so a second write before a flush is an error.  With
//! none, what a cut may leave is the disk as of each write.
//!
//! An SD card without a cache has nothing to flush: what was written lasts once the card is no
//! longer busy, which its driver waits for.  So its writes are in order without flushes.  QEMU
//! has one in the log only as it ends.  Each write is of a sector, and a cut may leave a block of
//! the file system written in part.

use std::{collections::HashMap, fs, ops::Range, path::Path, result::Result as StdResult};

use diskfs::{BLOCK, Block, Device, Fs, Id, ROOT};
use ninep::{DMDIR, Stat};

use crate::{Result, disk};

const MAGIC: u64 = 0x006a_7366_7773_6872;
const FLUSH: u64 = 1;

/// The most that is read of a file or a directory at once.
const READ: usize = 8 * BLOCK;

/// An entry of the log.
#[derive(Debug, PartialEq)]
enum Entry<'a> {
    /// A write of `data` at the byte `offset`.
    Write {
        offset: usize,
        data: &'a [u8],
    },
    Flush,
}

/// The entries of `log`, and the bytes after them: what was written since the last flush, when
/// QEMU counts the entries.
fn entries(log: &[u8]) -> Result<(Vec<Entry<'_>>, &[u8])> {
    let number = |at: usize| -> Result<u64> {
        let bytes = log.get(at..at + 8).ok_or("the log is cut short")?;
        Ok(u64::from_le_bytes(bytes.try_into()?))
    };
    if number(0)? != MAGIC || number(8)? != 1 {
        return Err("not a log of writes".into());
    }
    let sector = usize::try_from(number(24)? & u64::from(u32::MAX))?;
    if !sector.is_power_of_two() || sector < 512 {
        return Err("the log has a bad sector size".into());
    }
    let mut at = sector;
    let mut entries = Vec::new();
    for _ in 0..number(16)? {
        let (first, count) = (usize::try_from(number(at)?)?, usize::try_from(number(at + 8)?)?);
        let flags = number(at + 16)?;
        let len = count.checked_mul(sector).ok_or("the log has a bad length")?;
        at += sector;
        match (flags, len) {
            (FLUSH, 0) => entries.push(Entry::Flush),
            (0, 1..) => {
                let data = log.get(at..).and_then(|rest| rest.get(..len));
                let data = data.ok_or("the log is cut short")?;
                entries.push(Entry::Write { offset: first * sector, data });
                at += len;
            }
            _ => return Err(format!("the log has an entry with flags {flags}").into()),
        }
    }
    Ok((entries, log.get(at..).unwrap_or(&[])))
}

/// Fail unless all in `log` is flushed.
fn check_idle(log: &[u8]) -> Result<()> {
    match entries(log)? {
        (entries, []) if entries.last() == Some(&Entry::Flush) => Ok(()),
        _ => Err("a write that a program had the reply of was not flushed".into()),
    }
}

/// A disk in memory that keeps what is written to it apart from what it had.  As a device it is
/// the blocks of its file system.
#[derive(Clone)]
struct Disk<'a> {
    before: &'a [u8],
    blocks: Range<u32>,
    written: HashMap<u32, Box<Block>>,
}

impl<'a> Disk<'a> {
    fn new(before: &'a [u8]) -> Result<Disk<'a>> {
        let blocks = disk::blocks(before, before.len() as u64)?;
        let blocks = u32::try_from(blocks.start)?..u32::try_from(blocks.end)?;
        Ok(Disk { before, blocks, written: HashMap::new() })
    }

    /// The block `number` of the whole disk.
    fn block(&self, number: usize) -> StdResult<Block, &'static str> {
        if let Some(written) = self.written.get(&(number as u32)) {
            return Ok(**written);
        }
        self.before.as_chunks().0.get(number).copied().ok_or("past the end")
    }

    /// Write `data` at the byte `offset`, which must be on the disk.
    fn put(&mut self, offset: usize, data: &[u8]) -> Result<()> {
        if offset + data.len() > self.before.len() {
            return Err("a write is past the end of the image".into());
        }
        let mut done = 0;
        while done < data.len() {
            let (number, skip) = ((offset + done) / BLOCK, (offset + done) % BLOCK);
            let len = (BLOCK - skip).min(data.len() - done);
            let mut block = self.block(number)?;
            block[skip..skip + len].copy_from_slice(&data[done..done + len]);
            self.written.insert(number as u32, Box::new(block));
            done += len;
        }
        Ok(())
    }

    /// All that the disk holds.
    fn bytes(&self) -> Vec<u8> {
        let mut bytes = self.before.to_vec();
        for (&number, block) in &self.written {
            let at = number as usize * BLOCK;
            bytes[at..at + BLOCK].copy_from_slice(&block[..]);
        }
        bytes
    }
}

impl Device for Disk<'_> {
    fn count(&self) -> u32 {
        self.blocks.end - self.blocks.start
    }

    fn read(&mut self, block: u32, data: &mut Block) -> StdResult<(), &'static str> {
        *data = self.block((self.blocks.start + block) as usize)?;
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> StdResult<(), &'static str> {
        self.written.insert(self.blocks.start + block, Box::new(*data));
        Ok(())
    }

    fn flush(&mut self) -> StdResult<(), &'static str> {
        Ok(())
    }
}

/// The file at `path`, whose elements a `/` separates.
fn find(fs: &mut Fs<Disk>, path: &str) -> StdResult<Id, &'static str> {
    path.split('/').filter(|name| !name.is_empty()).try_fold(ROOT, |dir, name| fs.walk(dir, name))
}

fn contents(fs: &mut Fs<Disk>, file: Id) -> Result<Vec<u8>> {
    let mut contents = Vec::new();
    let mut part = vec![0; READ];
    loop {
        match fs.read(file, contents.len() as u64, &mut part)? {
            0 => return Ok(contents),
            len => contents.extend_from_slice(&part[..len]),
        }
    }
}

/// The names in the directory `dir`, and whether each is a directory's.
fn names(fs: &mut Fs<Disk>, dir: Id) -> Result<Vec<(String, bool)>> {
    let (mut names, mut offset) = (Vec::new(), 0);
    let mut part = vec![0; READ];
    loop {
        let (len, next) = fs.read_dir(dir, offset, &mut part)?;
        if len == 0 {
            return Ok(names);
        }
        let mut rest = &part[..len];
        while !rest.is_empty() {
            let (record, after) =
                rest.split_at(2 + usize::from(u16::from_le_bytes([rest[0], rest[1]])));
            let stat = Stat::decode(record).map_err(|_| "a bad stat record")?;
            names.push((stat.name.into(), stat.mode & DMDIR != 0));
            rest = after;
        }
        offset = next;
    }
}

/// Fail unless `dir` has what the host's directory `from` has, and maybe more.
fn compare(fs: &mut Fs<Disk>, dir: Id, from: &Path) -> Result<()> {
    for entry in fs::read_dir(from)? {
        let path = entry?.path();
        let name = path.file_name().and_then(|name| name.to_str()).ok_or("bad file name")?;
        let id = fs.walk(dir, name).map_err(|err| format!("{}: {err}", path.display()))?;
        if path.is_dir() {
            compare(fs, id, &path)?;
        } else if contents(fs, id)? != fs::read(&path)? {
            return Err(format!("{}: changed", path.display()).into());
        }
    }
    Ok(())
}

/// What a run of copies on the disk is made from and where it goes.
pub struct Copies<'a> {
    /// The host's directory whose files the disk had before.
    pub from: &'a Path,

    /// The file in it that is copied.
    pub source: &'a str,

    /// The directory on the disk with the copies, whose names are numbers, made in order.
    pub dir: &'a str,
}

/// Look at `disk` as a machine that starts does.  Fail unless it can be repaired, and has all
/// the files of before and every copy whole but the last, which is as much of one as there
/// was time for.  Gives the number of repairs, and of copies.
fn look(mut disk: Disk, copies: &Copies) -> Result<(usize, usize)> {
    let mut scratch = vec![0; diskfs::scratch_len(&mut disk)?];
    let mut found = Vec::new();
    let summary =
        diskfs::repair(&mut disk, &mut scratch, |finding| found.push(finding.to_string()));
    let summary = summary.map_err(|err| format!("{err}: {}", found.join("; ")))?;
    let after = diskfs::check(&mut disk, &mut scratch, |_| ())?;
    if after.repairable + after.damage != 0 {
        return Err("a repair left something wrong".into());
    }
    let mut fs = Fs::mount(disk)?;
    compare(&mut fs, ROOT, copies.from)?;
    let Ok(dir) = find(&mut fs, copies.dir) else { return Ok((summary.repairable as usize, 0)) };
    let whole = fs::read(copies.from.join(copies.source))?;
    let mut numbers = Vec::new();
    for (name, _) in names(&mut fs, dir)? {
        numbers.push(name.parse::<u32>().map_err(|_| format!("{name}: is not a copy"))?);
    }
    numbers.sort();
    for (n, number) in numbers.iter().enumerate() {
        let copy = fs.walk(dir, &number.to_string())?;
        let copy = contents(&mut fs, copy)?;
        let is_last = n + 1 == numbers.len();
        if copy != whole && !(is_last && whole.starts_with(&copy)) {
            return Err(format!("the copy {number} is not whole").into());
        }
    }
    Ok((summary.repairable as usize, numbers.len()))
}

/// Look at everything that the disk with the image `before` may have held as `log` was written,
/// and say how much that was.  One that needs a repair, late in the log, is written to `keep`.
/// `idle` is the log as it was once when nothing was being written.  The disk is an SD card if
/// `is_card`, and else one with a cache.
pub fn cuts(
    before: &Path,
    idle: &Path,
    log: &Path,
    copies: &Copies,
    keep: &Path,
    is_card: bool,
) -> Result<String> {
    if !is_card {
        check_idle(&fs::read(idle)?)?;
    }
    let (before, log) = (fs::read(before)?, fs::read(log)?);
    let (said, kept) = replay(&before, &entries(&log)?.0, copies, is_card)?;
    fs::write(keep, kept)?;
    Ok(said)
}

/// Do as [`cuts`] says, and give the image to keep.
fn replay(
    before: &[u8],
    entries: &[Entry],
    copies: &Copies,
    is_card: bool,
) -> Result<(String, Vec<u8>)> {
    let mut disk = Disk::new(before)?;
    let (mut looks, mut repairs, mut made) = (0, 0, 0);
    let mut is_flushed = true;
    let mut keep = None;
    for (n, entry) in entries.iter().enumerate() {
        let Entry::Write { offset, data } = entry else {
            is_flushed = true;
            continue;
        };
        if !is_flushed && !is_card {
            return Err(format!("entry {n}: a write before the last was flushed").into());
        }
        is_flushed = false;
        disk.put(*offset, data)?;
        looks += 1;
        let (repaired, found) =
            look(disk.clone(), copies).map_err(|err| format!("after entry {n}: {err}"))?;
        if found < made {
            return Err(format!("after entry {n}: {found} copies of {made}").into());
        }
        made = found;
        if repaired > 0 {
            repairs += 1;
            keep = Some(disk.clone());
        }
    }
    let keep = keep.ok_or("nothing ever needed a repair")?;
    if made < 2 {
        return Err("there are too few copies".into());
    }
    let said = format!("{looks} cuts, {repairs} repaired, {made} copies");
    Ok((said, keep.bytes()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;
    use diskfs::By;
    use std::{cell::RefCell, rc::Rc};

    const BY: By = By { uid: "none", time: 1 };

    /// A write, with the number of the block and what it holds then, or a flush.
    type Request = (u64, Option<Block>);

    /// A device that logs its writes, and flushes after each unless `is_lazy`.
    struct Logged {
        blocks: Vec<Block>,
        log: Rc<RefCell<Vec<Request>>>,
        is_lazy: bool,
    }

    impl Device for Logged {
        fn count(&self) -> u32 {
            self.blocks.len() as u32
        }

        fn read(&mut self, block: u32, data: &mut Block) -> StdResult<(), &'static str> {
            *data = self.blocks[block as usize];
            Ok(())
        }

        fn write(&mut self, block: u32, data: &Block) -> StdResult<(), &'static str> {
            self.blocks[block as usize] = *data;
            self.log.borrow_mut().push((block as u64, Some(*data)));
            if !self.is_lazy {
                self.log.borrow_mut().push((0, None));
            }
            Ok(())
        }

        fn flush(&mut self) -> StdResult<(), &'static str> {
            Ok(())
        }
    }

    /// The bytes of a log with `entries`: blocks written, and flushes.
    fn encode(entries: &[(u64, Option<Block>)]) -> Vec<u8> {
        let part = |numbers: &[u64]| {
            let mut part: Vec<u8> = numbers.iter().flat_map(|n| n.to_le_bytes()).collect();
            part.resize(512, 0);
            part
        };
        let mut log = part(&[MAGIC, 1, entries.len() as u64, 512]);
        for (block, data) in entries {
            match data {
                Some(data) => {
                    log.extend(part(&[block * 8, 8, 0, 0]));
                    log.extend(data);
                }
                None => log.extend(part(&[0, 0, FLUSH, 0])),
            }
        }
        log
    }

    /// Copy a file three times on a disk that has it, do `then` with the directory of the
    /// copies, and look at every cut of that.
    fn run(
        name: &str,
        is_lazy: bool,
        then: impl FnOnce(&mut Fs<Logged>, Id),
    ) -> StdResult<String, String> {
        let dir = TestDir::new(name);
        let source: Vec<u8> = (0..20_000u32).map(|n| (n / 7) as u8).collect();
        fs::write(dir.path().join("source"), &source).unwrap();
        let log = Rc::new(RefCell::new(Vec::new()));
        let blocks = vec![[0; BLOCK]; 200];
        let mut disk = Logged { blocks, log: Rc::clone(&log), is_lazy };
        diskfs::format(&mut disk, BY).unwrap();
        let mut fs = Fs::mount(disk).unwrap();
        let file = fs.create(ROOT, "source", 0o644, BY).unwrap();
        fs.write(file, 0, &source, BY).unwrap();
        let disk = fs.into_device();
        let before = disk.blocks.concat();
        log.borrow_mut().clear();
        let mut fs = Fs::mount(disk).unwrap();
        let copies = fs.create(ROOT, "copies", DMDIR | 0o755, BY).unwrap();
        for n in 1..=3 {
            let copy = fs.create(copies, &n.to_string(), 0o644, BY).unwrap();
            for (n, part) in source.chunks(8192).enumerate() {
                fs.write(copy, n as u64 * 8192, part, BY).unwrap();
            }
        }
        then(&mut fs, copies);
        let log = encode(&log.borrow());
        let copies = Copies { from: dir.path(), source: "source", dir: "copies" };
        let done = replay(&before, &entries(&log).unwrap().0, &copies, false);
        done.map(|(said, _)| said).map_err(|err| err.to_string())
    }

    #[test]
    fn a_disk_that_is_flushed_can_be_cut_anywhere() {
        let said = run("cuts", false, |_, _| ()).unwrap();
        assert!(said.ends_with(" 3 copies"), "{said}");
    }

    #[test]
    fn a_disk_that_is_not_flushed_is_an_error() {
        let err = run("lazy", true, |_, _| ()).unwrap_err();
        assert_eq!(err, "entry 1: a write before the last was flushed");
    }

    #[test]
    fn copies_that_are_gone_are_missed() {
        let remove = |fs: &mut Fs<Logged>, copies| {
            for name in ["1", "2", "3"] {
                let copy = fs.walk(copies, name).unwrap();
                fs.remove(copy, BY).unwrap();
            }
            fs.remove(copies, BY).unwrap();
        };
        let err = run("gone", false, remove).unwrap_err();
        assert!(err.ends_with(": 2 copies of 3"), "{err}");
    }

    #[test]
    fn an_idle_disk_has_all_flushed() {
        let (write, flush) = ((3, Some([7; BLOCK])), (0, None));
        assert!(check_idle(&encode(&[write, flush])).is_ok());
        assert!(check_idle(&encode(&[write, flush, write])).is_err());
        let mut uncounted = encode(&[write, flush]);
        uncounted.extend(&encode(&[write])[512..]);
        assert!(check_idle(&uncounted).is_err());
        assert!(check_idle(&encode(&[])).is_err());
    }

    #[test]
    fn a_bad_log_is_refused() {
        let good = encode(&[(3, Some([7; BLOCK])), (0, None)]);
        let want = [Entry::Write { offset: 3 * BLOCK, data: &[7; BLOCK] }, Entry::Flush];
        assert_eq!(entries(&good).unwrap().0, want);
        assert!(entries(&good[..good.len() - 512]).is_err());
        assert!(entries(&good[1..]).is_err());
        assert!(entries(&[]).is_err());
        let mut discard = good.clone();
        discard[512 + 16] = 4;
        assert!(entries(&discard).is_err());
    }
}
