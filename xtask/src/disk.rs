//! Images of `diskfs` file systems: `mkfs` makes one, and `fsck` looks one over.  The file system
//! is in the partition `fs` of an image that has a table, or in the first if none is called that,
//! and else it is all of the image.  [`card`] makes an image that a machine starts from.  An
//! image has sectors of 512 bytes: the table of a disk with larger ones is not found.

use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Seek, SeekFrom, Write},
    ops::Range,
    os::unix::fs::{FileExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

use diskfs::{BLOCK, Block, By, Device, Finding, Fs, Id, ROOT, Summary};
use disktable::{Partition, Table};
use ninep::{DMDIR, Stat};

use crate::{Result, device, fat};

/// The user and group of the files `mkfs` makes.
const OWNER: &str = "r9";

/// The partitions of a disk that a machine starts from: the firmware's, and r9's.
const BOOT: &str = "boot";
const FS: &str = "fs";

/// The sectors of [`BOOT`], from a mebibyte into the disk on, where other systems put a first
/// partition too.
const BOOT_SECTORS: std::ops::Range<u32> = 2048..2048 + (64 << 11);

/// The blocks of the file system in an image file, the first of which is the image's `first`.
/// A write is on the host's disk only after a sync, which each has if they are ordered.
struct Image {
    is_ordered: bool,
    file: File,
    first: u64,
    count: u32,
}

impl Image {
    fn new(file: File) -> Result<Image> {
        let mut table = [0; 2 * disktable::SECTOR_LEN];
        let len = (&file).seek(SeekFrom::End(0))?;
        if len >= table.len() as u64 {
            file.read_exact_at(&mut table, 0)?;
        }
        let blocks = blocks(&table, len)?;
        let count = u32::try_from(blocks.end - blocks.start)?;
        Ok(Image { file, first: blocks.start, count, is_ordered: false })
    }

    fn offset(&self, block: u32) -> u64 {
        (self.first + u64::from(block)) * BLOCK as u64
    }
}

/// The blocks that the file system has of an image of `len` bytes that starts with `start`.
pub fn blocks(start: &[u8], len: u64) -> Result<Range<u64>> {
    const PER_BLOCK: u64 = (BLOCK / disktable::SECTOR_LEN) as u64;
    let sector = start.get(disktable::SECTOR_LEN..2 * disktable::SECTOR_LEN).unwrap_or(&[]);
    let table = Table::decode(sector, len / disktable::SECTOR_LEN as u64)?;
    let partitions = table.partitions();
    match partitions.iter().find(|part| part.name == FS).or(partitions.first()) {
        None => Ok(0..len / BLOCK as u64),
        Some(part) if part.start.is_multiple_of(PER_BLOCK) => {
            Ok(part.start / PER_BLOCK..part.end / PER_BLOCK)
        }
        Some(part) => Err(format!("the partition {} does not start at a block", part.name).into()),
    }
}

impl Device for Image {
    fn count(&self) -> u32 {
        self.count
    }

    fn read(&mut self, block: u32, data: &mut Block) -> std::result::Result<(), &'static str> {
        self.file.read_exact_at(data, self.offset(block)).map_err(|_| "cannot read image")
    }

    fn write(&mut self, block: u32, data: &Block) -> std::result::Result<(), &'static str> {
        self.file.write_all_at(data, self.offset(block)).map_err(|_| "cannot write image")?;
        if self.is_ordered { self.flush() } else { Ok(()) }
    }

    fn flush(&mut self) -> std::result::Result<(), &'static str> {
        if self.is_ordered {
            self.file.sync_data().map_err(|_| "cannot write image")?;
        }
        Ok(())
    }
}

/// The bytes that `text` says, which must be blocks that a file system can have.
fn parse_size(text: &str) -> Result<u64> {
    let size = disktable::parse_size(text).ok_or_else(|| format!("bad size: {text}"))?;
    if !size.is_multiple_of(BLOCK as u64) {
        return Err(format!("size is not a multiple of {BLOCK}: {text}").into());
    }
    if size / BLOCK as u64 > u32::MAX as u64 {
        return Err(format!("size is over {} blocks: {text}", u32::MAX).into());
    }
    Ok(size)
}

/// Make the file `image` a file system of `size` bytes, with a copy of what is in `dir` if
/// that is given, and say what was made.  With `part` it is in a partition of that name, which
/// is all of the image but its first block.  When it fails after it has begun to write there is no
/// `image`.
pub fn mkfs(image: &Path, size: &str, dir: Option<&Path>, part: Option<&str>) -> Result<String> {
    let size = parse_size(size)?;
    if image.exists() && !image.is_file() {
        return Err(format!("{}: not a file", image.display()).into());
    }
    if let Some(dir) = dir
        && !dir.is_dir()
    {
        return Err(format!("{}: not a directory", dir.display()).into());
    }
    if let Some(dir) = dir
        && is_in(image, dir)?
    {
        return Err(format!("{}: is in {}", image.display(), dir.display()).into());
    }
    let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).open(image)?;
    let made = fill_image(file, size, dir, part);
    if made.is_err() {
        let _ = fs::remove_file(image);
    }
    Ok(format!("{}: {}", image.display(), made?))
}

/// Whether the file `image`, which need not be there, is in the directory `dir`.
fn is_in(image: &Path, dir: &Path) -> Result<bool> {
    let place = if image.exists() {
        fs::canonicalize(image)?
    } else {
        let above = image.parent().filter(|above| !above.as_os_str().is_empty());
        fs::canonicalize(above.unwrap_or(Path::new(".")))?
    };
    Ok(place.starts_with(fs::canonicalize(dir)?))
}

fn fill_image(file: File, size: u64, dir: Option<&Path>, part: Option<&str>) -> Result<String> {
    file.set_len(size)?;
    if let Some(part) = part {
        let mut table = Table::new(size / disktable::SECTOR_LEN as u64);
        table.append(part, None)?;
        file.write_all_at(&table.encode()?, disktable::SECTOR * disktable::SECTOR_LEN as u64)?;
    }
    fill(file, dir)
}

/// The sectors of a [`card`] of `size` bytes, unless it can't be made in the file `image` from
/// `dir`.
pub fn card_sectors(image: &Path, size: &str, dir: &Path) -> Result<u32> {
    const LEAST: u32 = BOOT_SECTORS.end + (1 << 11);
    let sectors = parse_size(size)? / disktable::SECTOR_LEN as u64;
    let sectors = u32::try_from(sectors).map_err(|_| format!("size is over 2 TiB: {size}"))?;
    if sectors < LEAST {
        return Err(format!("size is less than {} MiB: {size}", LEAST >> 11).into());
    }
    if image.exists() && !image.is_file() {
        return Err(format!("{}: not a file", image.display()).into());
    }
    if dir.is_dir() && is_in(image, dir)? {
        return Err(format!("{}: is in {}", image.display(), dir.display()).into());
    }
    Ok(sectors)
}

/// Make the file `image` a disk of `size` bytes that a machine starts from: `boot` are the files
/// of its firmware, and the file system has a copy of what is in `dir`.  When it fails after it
/// has begun to write there is no `image`.
pub fn card(image: &Path, size: &str, boot: &[(&str, &[u8])], dir: &Path) -> Result<String> {
    let sectors = card_sectors(image, size, dir)?;
    let start = u64::from(BOOT_SECTORS.start);
    let mut table = Table::new(u64::from(sectors));
    table.add(Partition { name: BOOT, start, end: u64::from(BOOT_SECTORS.end) })?;
    table.append(FS, None)?;
    let firmware = fat::format(BOOT_SECTORS.len() as u32, BOOT_SECTORS.start, boot)?;
    let file = OpenOptions::new().read(true).write(true).create(true).truncate(true).open(image)?;
    let write = |file: File| {
        file.set_len(u64::from(sectors) * disktable::SECTOR_LEN as u64)?;
        file.write_all_at(&boot_record(sectors), 0)?;
        file.write_all_at(&table.encode()?, disktable::SECTOR * disktable::SECTOR_LEN as u64)?;
        file.write_all_at(&firmware, start * disktable::SECTOR_LEN as u64)?;
        fill(file, Some(dir))
    };
    let made = write(file);
    if made.is_err() {
        let _ = fs::remove_file(image);
    }
    Ok(format!("{}: {}", image.display(), made?))
}

/// The first sector of a disk of `sectors`, whose partitions are [`BOOT`] and one with all that is
/// after it, so that other systems see that it is taken.
fn boot_record(sectors: u32) -> [u8; disktable::SECTOR_LEN] {
    const FAT32: u8 = 0x0c;
    const NO_FS: u8 = 0xda;
    let mut out = [0; disktable::SECTOR_LEN];
    let parts = [(FAT32, BOOT_SECTORS), (NO_FS, BOOT_SECTORS.end..sectors)];
    for (entry, (kind, range)) in out[446..].chunks_mut(16).zip(parts) {
        // The places by cylinder say that they can't say it.
        entry[1..8].copy_from_slice(&[0xfe, 0xff, 0xff, kind, 0xfe, 0xff, 0xff]);
        entry[8..12].copy_from_slice(&range.start.to_le_bytes());
        entry[12..16].copy_from_slice(&(range.end - range.start).to_le_bytes());
    }
    out[510..].copy_from_slice(&[0x55, 0xaa]);
    out
}

/// Make the file system of the image `file`, with a copy of what is in `dir`.
fn fill(file: File, dir: Option<&Path>) -> Result<String> {
    let mut disk = Image::new(file)?;
    let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
    let layout = diskfs::format(&mut disk, By { uid: OWNER, time: seconds(now as i64) })?;
    let mut fs = Fs::mount(disk)?;
    if let Some(dir) = dir {
        copy_dir(&mut fs, ROOT, dir)?;
    }
    let free = fs.free_blocks();
    fs.into_device().file.sync_all()?;
    Ok(format!("{} blocks, {} inodes, {free} blocks free", layout.blocks, layout.inodes))
}

/// A time of the host's as a stat has it.
fn seconds(time: i64) -> u32 {
    time.clamp(0, u32::MAX as i64 - 1) as u32
}

/// Copy the files in the host's directory `from` to `dir`, in the order of their names.
fn copy_dir(fs: &mut Fs<Image>, dir: Id, from: &Path) -> Result<()> {
    let mut paths =
        fs::read_dir(from)?.map(|entry| Ok(entry?.path())).collect::<Result<Vec<_>>>()?;
    paths.sort();
    for path in paths {
        copy_file(fs, dir, &path).map_err(|err| {
            let text = err.to_string();
            let is_named = text.starts_with(&*from.to_string_lossy());
            if is_named { err } else { format!("{}: {text}", path.display()).into() }
        })?;
    }
    Ok(())
}

/// Copy the host's file or directory `path` to `dir`, with its mtime, and its permissions but that only the
/// owner may write.
fn copy_file(fs: &mut Fs<Image>, dir: Id, path: &Path) -> Result<()> {
    let metadata = fs::symlink_metadata(path)?;
    let name = path.file_name().and_then(|name| name.to_str()).ok_or("bad file name")?;
    let by = By { uid: OWNER, time: seconds(metadata.mtime()) };
    let mode = metadata.permissions().mode() & 0o755;
    let id = if metadata.is_dir() {
        let id = fs.create(dir, name, DMDIR | mode, by)?;
        copy_dir(fs, id, path)?;
        id
    } else if metadata.is_file() {
        let id = fs.create(dir, name, mode, by)?;
        let mut file = File::open(path)?;
        let mut data = vec![0; 16 * BLOCK];
        let mut offset = 0;
        loop {
            let len = file.read(&mut data)?;
            if len == 0 {
                break;
            }
            fs.write(id, offset, &data[..len], by)?;
            offset += len as u64;
        }
        id
    } else {
        return Err("neither a file nor a directory".into());
    };
    fs.wstat(id, &Stat { mtime: by.time, ..Stat::unchanged() }, by)?;
    Ok(())
}

/// Look over the file system in the file `image`, and repair it when `is_repair`.  Each
/// thing that is wrong is a line to `out`.  Gives the summary, which is the error when
/// something is still wrong.
pub fn fsck(image: &Path, is_repair: bool, out: &mut impl Write) -> Result<String> {
    let named = |err: &str| format!("{}: {err}", image.display());
    let file = OpenOptions::new()
        .read(true)
        .write(is_repair)
        .open(image)
        .map_err(|err| named(&err.to_string()))?;
    let mut disk = Image::new(file)?;
    let mut scratch = vec![0; diskfs::scratch_len(&mut disk).map_err(named)?];
    let mut written = Ok(());
    let report = |finding: Finding| {
        let note = if finding.is_repairable() { "" } else { ": cannot be repaired" };
        if written.is_ok() {
            written = writeln!(out, "{finding}{note}");
        }
    };
    let summary = diskfs::check(&mut disk, &mut scratch, report).map_err(named)?;
    written?;
    let Summary { files, dirs, free_blocks, repairable, damage, .. } = summary;
    let holds = format!("{files} files, {dirs} directories, {free_blocks} blocks free");
    if repairable + damage == 0 {
        return Ok(named(&format!("{holds}, nothing wrong")));
    }
    if !is_repair || damage > 0 {
        let left = named(&format!("{holds}, {repairable} to repair, {damage} beyond repair"));
        return Err(left.into());
    }
    diskfs::repair(&mut disk, &mut scratch, |_| ()).map_err(named)?;
    disk.file.sync_all()?;
    Ok(named(&format!("{holds}, {repairable} repaired")))
}

/// The flag with which Linux opens a block device only if nothing has mounted or claimed it or a part of
/// it.
const O_EXCL: i32 = 0o200;

/// Fail unless `file`, which starts a disk of `bytes`, has the partitions that [`card`] makes.
fn check_is_card(file: &File, bytes: u64) -> Result<()> {
    let mut table = [0; disktable::SECTOR_LEN];
    file.read_exact_at(&mut table, disktable::SECTOR * disktable::SECTOR_LEN as u64)?;
    let table = Table::decode(&table, bytes / disktable::SECTOR_LEN as u64)?;
    let names: Vec<_> = table.partitions().iter().map(|part| part.name).collect();
    if names == [BOOT, FS] { Ok(()) } else { Err("not a card of r9's".into()) }
}

/// Give all of the file system in `image`, which nothing may serve, to `user`, as `diskfs -O` does, or
/// only say to `out` what that would do unless `is_done`.  It is repaired first.
///
/// A device must be a card of r9's that can be taken out, as [`device::check`] says, and to change it
/// `size` must be its bytes.  An image that another program has open isn't noticed.
pub fn give(
    image: &Path,
    user: &str,
    is_done: bool,
    size: Option<u64>,
    out: &mut impl Write,
) -> Result<()> {
    let start = format!("{}: ", image.display());
    give_to(image, user, is_done, size, &start, out).map_err(|err| format!("{start}{err}").into())
}

fn give_to(
    image: &Path,
    user: &str,
    is_done: bool,
    size: Option<u64>,
    start: &str,
    out: &mut impl Write,
) -> Result<()> {
    let named = |err: &str| err.to_string();
    let data = fs::metadata(image)?;
    let is_device = !data.is_file();
    if is_device {
        if !data.file_type().is_block_device() || !cfg!(target_os = "linux") {
            return Err("neither a file nor a disk that this can judge".into());
        }
        let mounts = fs::read_to_string(device::MOUNTS)?;
        let name = device::check(Path::new(device::SYS), &mounts, &device::number(data.rdev()))?;
        writeln!(out, "{start}{name}")?;
    }
    let flags = if is_device { O_EXCL } else { 0 };
    let file = OpenOptions::new().read(true).write(is_done).custom_flags(flags).open(image)?;
    let opened = file.metadata()?;
    if (opened.rdev(), opened.ino(), opened.dev()) != (data.rdev(), data.ino(), data.dev()) {
        return Err("another file has the name now".into());
    }
    let bytes = (&file).seek(SeekFrom::End(0))?;
    if is_device {
        check_is_card(&file, bytes)?;
    }
    match size {
        Some(size) if size != bytes => {
            return Err(
                format!("it has {bytes} bytes, and not {size}: is it the right one?").into()
            );
        }
        None if is_device && is_done => {
            return Err(format!("say that it is the right one, by its size: --size {bytes}").into());
        }
        _ => {}
    }
    let mut disk = Image::new(file)?;
    let mib = (u64::from(disk.count) * BLOCK as u64) >> 20;
    writeln!(out, "{start}{bytes} bytes in all, and {mib} MiB of them for the files of r9")?;
    disk.is_ordered = is_done;
    let mut scratch = vec![0; diskfs::scratch_len(&mut disk).map_err(named)?];
    let mut written = Ok(());
    let report = |finding: Finding| {
        if written.is_ok() {
            written = writeln!(out, "{start}{finding}");
        }
    };
    let look = if is_done { diskfs::repair } else { diskfs::check };
    let found = look(&mut disk, &mut scratch, report).map_err(named)?;
    written?;
    if found.damage > 0 {
        return Err(named(diskfs::ERR_DAMAGED).into());
    }
    if found.repairable > 0 {
        let what = match is_done {
            true => "repaired",
            false => "to repair first, which may change the numbers",
        };
        writeln!(out, "{start}{} {what}", found.repairable)?;
    }
    let mut fs = Fs::mount(disk).map_err(named)?;
    let time = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs() as u32;
    let does = if is_done { fs.hand_over(user, time) } else { fs.plan_hand_over(user) };
    let mut does = does.map_err(named)?;
    does.is_complete &= found.repairable == 0;
    write!(out, "{}", does.describe(start, user, is_done))?;
    if !is_done && !does.is_complete {
        writeln!(out, "{start}nothing is changed: copy the disk, then --write does it")?;
    }
    Ok(())
}

/// The client that the server's own tests use.
#[cfg(test)]
#[allow(dead_code)]
#[path = "../../lib/fileserver/tests/common/client.rs"]
mod client;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;
    use client::{Client, walk};
    use ninep::msg::{OREAD, OWRITE, T};
    use std::os::unix::fs::symlink;

    fn check(image: &Path, is_repair: bool) -> (std::result::Result<String, String>, String) {
        let mut out = Vec::new();
        let result = fsck(image, is_repair, &mut out).map_err(|err| err.to_string());
        (result, String::from_utf8(out).unwrap())
    }

    #[test]
    fn a_size_has_a_unit() {
        assert_eq!(parse_size("32768").unwrap(), 32768);
        assert_eq!(parse_size("32K").unwrap(), 32768);
        assert_eq!(parse_size("3m").unwrap(), 3 << 20);
        assert_eq!(parse_size("2G").unwrap(), 2 << 30);
        for bad in ["", "K", "1T", "-1", "1.5M", "1é", "100", "5000", "17179869183G", "16384G"] {
            assert!(parse_size(bad).is_err(), "{bad}");
        }
    }

    /// The file system in a partition is as good as one in all of an image, and what is before
    /// the partition stays.
    #[test]
    fn an_image_has_a_partition() {
        let dir = TestDir::new("part");
        let image = &dir.path().join("image");
        let from = &dir.path().join("from");
        fs::create_dir(from).unwrap();
        fs::write(from.join("hello"), "hello").unwrap();
        mkfs(image, "1M", Some(from), Some("fs")).unwrap();
        let bytes = fs::read(image).unwrap();
        assert_eq!(bytes.len(), 1 << 20);
        assert!(bytes[512..].starts_with(b"part fs 8 2048\n\0"));
        assert_eq!(blocks(&bytes, 1 << 20).unwrap(), 1..256);
        let (result, out) = check(image, false);
        assert!(result.unwrap().ends_with("nothing wrong"), "{out}");
        let mut fs = Fs::mount(Image::new(File::open(image).unwrap()).unwrap()).unwrap();
        assert!(fs.walk(ROOT, "hello").is_ok());
        assert!(mkfs(image, "1M", None, Some("a/b")).is_err());

        let two = [&[0; 512][..], b"part a 8 80\npart b 80 2048\n", &[0; 485]].concat();
        assert_eq!(blocks(&two, 1 << 20).unwrap(), 1..10);
        let odd = [&[0; 512][..], b"part fs 9 20\n", &[0; 499]].concat();
        assert!(blocks(&odd, 1 << 20).is_err());
    }

    #[test]
    fn an_image_has_the_files_of_a_directory() {
        let dir = TestDir::new("mkfs");
        let image = &dir.path().join("image");
        let from = &dir.path().join("from");
        fs::create_dir_all(from.join("sub/empty")).unwrap();
        fs::write(from.join("small"), "small").unwrap();
        let large: Vec<u8> = (0..300_000).map(|at| (at / 9) as u8).collect();
        fs::write(from.join("sub/large"), &large).unwrap();
        fs::set_permissions(from.join("small"), fs::Permissions::from_mode(0o662)).unwrap();
        let time = UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        File::open(from.join("small")).unwrap().set_modified(time).unwrap();
        File::open(from.join("sub")).unwrap().set_modified(time).unwrap();

        let said = mkfs(image, "1M", Some(from), None).unwrap();
        assert!(said.ends_with("image: 256 blocks, 64 inodes, 170 blocks free"), "{said}");
        assert_eq!(image.metadata().unwrap().len(), 1 << 20);
        let (result, out) = check(image, false);
        let want = "2 files, 3 directories, 170 blocks free, nothing wrong";
        assert!(result.unwrap().ends_with(want));
        assert_eq!(out, "");

        let mut fs = Fs::mount(Image::new(File::open(image).unwrap()).unwrap()).unwrap();
        let sub = fs.walk(ROOT, "sub").unwrap();
        let id = fs.walk(sub, "large").unwrap();
        let mut data = vec![0; large.len() + 1];
        assert_eq!(fs.read(id, 0, &mut data), Ok(large.len()));
        assert!(data[..large.len()] == large);
        let empty = fs.walk(sub, "empty").unwrap();
        assert!(fs.is_dir(empty).unwrap());
        let small = fs.walk(ROOT, "small").unwrap();
        let mut buf = [0; 512];
        let len = fs.stat(small, &mut buf).unwrap();
        let stat = Stat::decode(&buf[..len]).unwrap();
        assert_eq!((stat.mode, stat.mtime, stat.length), (0o640, 1_000_000, 5));
        assert_eq!((stat.uid, stat.gid), (OWNER, OWNER));
        let len = fs.stat(sub, &mut buf).unwrap();
        assert_eq!(Stat::decode(&buf[..len]).unwrap().mtime, 1_000_000);
    }

    /// Fail unless the directory `fid` of the server has what is in the host's directory
    /// `from`, and give how many files that is.
    fn compare(client: &mut Client<Fs<Image>>, fid: u32, from: &Path) -> usize {
        let mut paths: Vec<_> =
            fs::read_dir(from).unwrap().map(|entry| entry.unwrap().path()).collect();
        paths.sort();
        let name = |path: &Path| path.file_name().unwrap().to_str().unwrap().to_string();
        let names: Vec<_> = paths.iter().map(|path| name(path)).collect();
        client.walk(fid, 1000, &[]);
        client.ok(T::Open { fid: 1000, mode: OREAD });
        assert_eq!(client.list(1000, 8192), names);
        client.ok(T::Clunk { fid: 1000 });
        let mut count = 0;
        for path in &paths {
            let new = fid + 1;
            client.walk(fid, new, &[&name(path)]);
            let metadata = path.metadata().unwrap();
            assert_eq!(client.mtime(new), metadata.mtime() as u32);
            assert_eq!(client.stat(new).1 & 0o777, metadata.mode() & 0o755);
            if path.is_dir() {
                count += compare(client, new, path);
            } else {
                client.ok(T::Open { fid: new, mode: OREAD });
                let mut data = Vec::new();
                loop {
                    let part = client.read(new, data.len() as u64, 8000);
                    if part.is_empty() {
                        break;
                    }
                    data.extend(part);
                }
                assert!(data == fs::read(path).unwrap(), "{}", path.display());
                count += 1;
            }
            client.ok(T::Clunk { fid: new });
        }
        count
    }

    #[test]
    fn an_image_is_served() {
        let dir = TestDir::new("serve");
        let image = &dir.path().join("image");
        let from = &dir.path().join("from");
        fs::create_dir_all(from.join("lib/deep/empty")).unwrap();
        for (name, len) in [("motd", 20), ("none", 0), ("lib/large", 300_000), ("lib/deep/f", 4096)]
        {
            let data: Vec<u8> = (0..len).map(|at| (at / 7) as u8).collect();
            fs::write(from.join(name), data).unwrap();
        }
        fs::set_permissions(from.join("motd"), fs::Permissions::from_mode(0o440)).unwrap();
        mkfs(image, "1M", Some(from), None).unwrap();
        let open = || {
            let file = OpenOptions::new().read(true).write(true).open(image).unwrap();
            Client::new(Fs::mount(Image::new(file).unwrap()).unwrap())
        };

        let mut client = open();
        assert_eq!(compare(&mut client, 0, from), 4);
        client.create(1, "new", 0o644, OWRITE);
        client.write(1, 0, b"new data");
        client.ok(walk(0, 2, &["none"]));
        client.ok(T::Remove { fid: 2 });
        client.server.clunk_all().unwrap();
        let (result, out) = check(image, false);
        assert!(result.unwrap().ends_with("nothing wrong"));
        assert_eq!(out, "");
        let mut client = open();
        client.walk(0, 1, &["new"]);
        client.ok(T::Open { fid: 1, mode: OREAD });
        assert_eq!(client.read(1, 0, 100), b"new data");
    }

    #[test]
    fn a_directory_that_does_not_fit_makes_no_image() {
        let dir = TestDir::new("mkfs-bad");
        let image = &dir.path().join("image");
        let from = &dir.path().join("from");
        fs::create_dir_all(from.join("sub")).unwrap();
        let fails = |size: &str, from: &Path, want: &str| {
            let err = mkfs(image, size, Some(from), None).unwrap_err().to_string();
            assert!(err.contains(want), "{err}");
            assert!(!image.exists());
        };
        fs::write(from.join("sub/large"), vec![1; 100_000]).unwrap();
        fails("64K", from, "from/sub/large: file system full");
        fails("16K", from, "disk too small");
        fs::remove_file(from.join("sub/large")).unwrap();
        fs::write(from.join("sub/a\nb"), "").unwrap();
        fails("1M", from, "a\nb: bad file name");
        fs::remove_file(from.join("sub/a\nb")).unwrap();
        symlink("large", from.join("sub/link")).unwrap();
        fails("1M", from, "from/sub/link: neither a file nor a directory");
        fails("1M", &from.join("none"), "from/none: not a directory");
        fails("1M", dir.path(), "image: is in");
        let inside = &from.join("sub/kept");
        fs::write(inside, "kept").unwrap();
        assert!(mkfs(inside, "1M", Some(from), None).unwrap_err().to_string().contains("is in"));
        assert_eq!(fs::read(inside).unwrap(), b"kept");
        assert!(
            mkfs(from, "1M", None, None).unwrap_err().to_string().ends_with("from: not a file")
        );
        mkfs(image, "1M", None, None).unwrap();
    }

    /// Without the word for it an image stays as it is, and what is said is what is then done.
    #[test]
    fn an_image_is_given_only_when_that_is_asked_for() {
        let dir = TestDir::new("give");
        let image = &dir.path().join("image");
        mkfs(image, "1M", None, Some("fs")).unwrap();
        let say = |is_done| {
            let mut out = Vec::new();
            give(image, "ann", is_done, None, &mut out).map_err(|err| err.to_string()).map(|()| {
                String::from_utf8(out).unwrap().replace(&format!("{}: ", image.display()), "")
            })
        };
        let before = fs::read(image).unwrap();
        let wrong = give(image, "ann", true, Some(1 << 21), &mut Vec::new()).unwrap_err();
        assert!(wrong.to_string().ends_with("and not 2097152: is it the right one?"), "{wrong}");
        assert!(give(Path::new("/dev/null"), "ann", false, None, &mut Vec::new()).is_err());
        let file = File::open(image).unwrap();
        assert!(check_is_card(&file, 1 << 20).is_err(), "it has no part to start from");
        let plan = say(false).unwrap();
        let (size, plan) = plan.split_once('\n').unwrap();
        assert!(size.starts_with("1048576 bytes in all"), "{size}");
        assert!(plan.starts_with("would give 1 of 1 files and directories to ann\n"), "{plan}");
        assert!(plan.ends_with("nothing is changed: copy the disk, then --write does it\n"));
        assert!(fs::read(image).unwrap() == before);
        let done = say(true).unwrap();
        assert_eq!(done.lines().count(), 4);
        for (done, plan) in done.lines().skip(1).zip(plan.lines()) {
            assert_eq!(done.split_once(' ').unwrap().1, plan.splitn(3, ' ').nth(2).unwrap());
        }
        assert!(check(image, false).0.unwrap().ends_with("nothing wrong"));
        assert!(
            say(false)
                .unwrap()
                .ends_with("all is done: 1 files and directories are ann's, and /adm is right\n")
        );
        let mut fs = Fs::mount(Image::new(File::open(image).unwrap()).unwrap()).unwrap();
        let adm = fs.walk(ROOT, "adm").unwrap();
        let owner = fs.walk(adm, "owner").unwrap();
        let mut text = [0; 32];
        let len = fs.read(owner, 0, &mut text).unwrap();
        assert_eq!(&text[..len], b"ann nologin\n");
        assert!(give(image, "none", true, None, &mut Vec::new()).is_err());
        assert!(give(&dir.path().join("none"), "ann", true, None, &mut Vec::new()).is_err());
    }

    #[test]
    fn a_repair_mends_an_image_and_a_check_does_not() {
        let dir = TestDir::new("fsck");
        let image = &dir.path().join("image");
        mkfs(image, "1M", None, None).unwrap();
        let file = OpenOptions::new().read(true).write(true).open(image).unwrap();
        file.write_all_at(&[3], 2 * BLOCK as u64 + 20).unwrap();
        for _ in 0..2 {
            let (result, out) = check(image, false);
            assert!(result.unwrap_err().ends_with("2 to repair, 0 beyond repair"));
            assert_eq!(out, "block 160: in use by nothing\nblock 161: in use by nothing\n");
        }
        let (result, out) = check(image, true);
        assert!(result.unwrap().ends_with("2 repaired"));
        assert_eq!(out.lines().count(), 2);
        assert!(check(image, false).0.unwrap().ends_with("nothing wrong"));

        file.write_all_at(&[9], 3 * BLOCK as u64 + 256 + 12).unwrap();
        for is_repair in [false, true] {
            let (result, out) = check(image, is_repair);
            assert!(result.unwrap_err().ends_with("0 to repair, 1 beyond repair"));
            assert_eq!(out, "file 1: bad inode: cannot be repaired\n");
        }
        file.set_len(0).unwrap();
        let (result, _) = check(image, false);
        assert!(result.unwrap_err().ends_with("image: not a file system"));
        assert!(check(&dir.path().join("none"), true).0.is_err());
    }
}
