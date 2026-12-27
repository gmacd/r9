//! The root of the tree: the fixed read-only `/` and the walk that
//! finds the Chan a path names.  The root holds nine directories —
//! `/dev`, `/boot`, `/bin`, `/tmp`, `/env`, `/proc`, `/fd`, `/srv` and
//! `/mnt` — and only `/dev` is populated.  Binding `/dev` to a device of
//! its own comes in T5, so for now the root delegates the `dev`
//! directory to the console device, which serves its files.  `/boot`
//! serves the boot archive: the image [`set_boot`] sets, read-only,
//! with the directories implied by the entry paths, the files carrying
//! their length in their stat, and nothing that writes.
//!
//! The walk asks the device that serves the directory it is in, and the
//! root's walk is the one truth for the qids of the top level: `/dev`
//! carries the qid the root gives it, whichever route reaches it.  The
//! root delegates the `dev` directory to the console, so the Chan of
//! `/dev` and of everything under it is served by the console, while the
//! qid of `/dev` itself stays the root's.  A `..` resolves lexically:
//! the walk climbs back out of the element it finds, to the Chan that
//! directory's parent was walked to, so `/dev/../bin` walks to `/bin`
//! on the root.  Every step names its Chan with the whole path walked so
//! far, so the Chan of `/dev/cons` is named `/dev/cons` and the full
//! path can be recovered from it.

use alloc::sync::Arc;

use crate::bootfs::{self, BOOTFS_PATH_MAX};
use crate::chan::{Chan, NAME_LEN, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADPATH, ERR_NOENT, ERR_NOTDIR, ERR_UNSUPPORTED, PATH_MAX};
use crate::mcslock::IrqLock;
use crate::syscall::{OEXEC, OREAD};

/// The root device: the fixed tree of directories, with nothing to open
/// and no file to read or write.
pub struct Devroot;

/// The nine directories of the root, by the qid the root gives them and
/// their names: the one list the walk, the stat and the directory read
/// share.
const ROOT_CHILDREN: [(Qid, &str); 9] = [
    (dir(1), "dev"),
    (dir(2), "boot"),
    (dir(3), "bin"),
    (dir(4), "tmp"),
    (dir(5), "env"),
    (dir(6), "proc"),
    (dir(7), "fd"),
    (dir(8), "srv"),
    (dir(9), "mnt"),
];

/// The lowest qid path number the boot archive gives: the root's own
/// qids run from 0 to 9, so the boot qids start above them and the two
/// never collide on the one device.
const BOOT_QID_BASE: u64 = 16;

/// The lowest path number a boot directory's qid carries: far above any
/// path number a file can hold — the reader bounds the entry count by
/// the image's size, and the embedded image is only megabytes — so a
/// directory's qid never meets a file's on the one device.
const BOOT_DIR_QID_BASE: u64 = 0x8000_0000;

/// The number of path numbers a boot directory's qid spreads over: the
/// hash of the directory's own path picks one, and an archive implies
/// far fewer directories than this, so each implied directory gets its
/// own qid.
const BOOT_DIR_QID_SPAN: u64 = 1 << 32;

/// The most children one boot directory read lists: the listing is
/// built on the kernel stack, so a directory holding more children than
/// this lists the first this many and no more.
const BOOT_LIST_MAX: usize = 32;

/// The boot archive image the root serves under `/boot`, set once at
/// boot from the image the kernel embeds: `None` until it is set, and
/// every `/boot` path serves nothing until then.
static BOOT: IrqLock<Option<&'static [u8]>> = IrqLock::new("boot", None);

/// Set the boot archive image the root serves under `/boot`.  The
/// kernel calls it once, at boot, with the image it embeds.
pub fn set_boot(image: &'static [u8]) {
    BOOT.with(|slot| *slot = Some(image));
}

/// The boot archive image, or `None` when none is set.
fn boot_image() -> Option<&'static [u8]> {
    BOOT.with(|slot| *slot)
}

impl Dev for Devroot {
    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
        if let Some(rel) = boot_rel(dir.name()) {
            return boot_walk(rel, elem);
        }
        ROOT_CHILDREN
            .iter()
            .find(|(_, name)| name.as_bytes() == elem)
            .map(|(qid, _)| *qid)
            .ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        if let Some(rel) = boot_rel(chan.name())
            && !rel.is_empty()
        {
            return boot_stat(chan, rel, buf);
        }
        let qid = chan.qid();
        let (_, name) =
            ROOT_CHILDREN.iter().find(|(child, _)| child.path == qid.path).ok_or(ERR_NOENT)?;
        dev::record_of(dev::ROOT, qid, name).encode(buf)
    }

    fn open(&self, chan: &Chan, mode: u64) -> crate::Result<()> {
        if let Some(rel) = boot_rel(chan.name())
            && !rel.is_empty()
        {
            return boot_open(chan, mode);
        }
        if chan.qid().is_dir() { dev::open_directory(mode) } else { Err(ERR_UNSUPPORTED) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if let Some(rel) = boot_rel(chan.name()) {
            return if chan.qid().is_dir() {
                boot_list(rel, offset, buf)
            } else {
                boot_file_read(rel, offset, buf)
            };
        }
        if !chan.qid().is_dir() {
            return Err(ERR_NOTDIR);
        }
        dev::read_records(dev::ROOT, offset, buf, &ROOT_CHILDREN)
    }
}

/// The qid of a directory of the root: the path number `path`, no
/// version, and the directory bit.
const fn dir(path: u64) -> Qid {
    Qid { path, version: 0, ty: QTDIR }
}

/// The qid of the root itself.
pub fn root_qid() -> Qid {
    dir(0)
}

/// The Chan a path names, walked from the root: the path must be
/// absolute and hold at most [`PATH_MAX`] bytes.  Empty elements and `.`
/// are skipped, so `//`, `/./` and a trailing `/` walk as one would
/// expect, and a `..` climbs back out of the element before it, to the
/// Chan the walk made for the parent directory, never rising above `/`.
/// Each step asks the device that serves the directory it is in, so the
/// qid of `/dev` is the one the root's walk gives it.  The root delegates
/// the `dev` directory to the console, which serves the files under it,
/// while the qid of `/dev` itself stays the root's.  Every Chan the walk
/// makes is named with the whole path walked so far.
pub fn lookup(path: &[u8]) -> crate::Result<Arc<Chan>> {
    if path.is_empty() || path.len() > PATH_MAX || path[0] != b'/' {
        return Err(ERR_BADPATH);
    }
    let mut walked = [0u8; NAME_LEN];
    let mut walked_len = 0;
    let mut chan = Chan::new(dev::ROOT, root_qid(), b"/", 0);
    let mut parents: [Option<Arc<Chan>>; MAX_DEPTH] = [const { None }; MAX_DEPTH];
    let mut depth = 0;
    let mut rest = &path[1..];
    loop {
        let (elem, after) = split_first(rest);
        rest = after;
        if elem.is_empty() {
            if rest.is_empty() {
                return Ok(chan);
            }
            continue;
        }
        if elem == b"." {
            continue;
        }
        if elem == b".." {
            if depth > 0 {
                depth -= 1;
                chan = parents[depth].take().expect("the stack holds the parent Chan");
                walked_len = pop_elem(&walked, walked_len);
            }
            continue;
        }
        let qid = dev::walk(chan.dev(), &chan, elem)?;
        let served_by =
            if chan.dev() == dev::ROOT && elem == b"dev" { dev::CONSOLE } else { chan.dev() };
        if depth == parents.len() {
            return Err(ERR_BADPATH);
        }
        parents[depth] = Some(Arc::clone(&chan));
        depth += 1;
        walked_len = push_elem(&mut walked, walked_len, elem);
        chan = Chan::new(served_by, qid, &walked[..walked_len], 0);
    }
}

/// The most Chans a walk holds on its stack of parents: a path holds at
/// most [`PATH_MAX`] bytes, and every descent into a directory costs a
/// `/` and an element byte at least, so a walk never descends deeper.
const MAX_DEPTH: usize = PATH_MAX / 2;

/// Append `elem` to the walked path in `walked`, returning the new
/// length: a `/` then the element's bytes.  The walked path is always a
/// prefix of the path being walked, which holds at most [`PATH_MAX`]
/// bytes and so fits [`NAME_LEN`], but the append is bounded anyway, so
/// an over-long walk keeps the prefix it has rather than running past the
/// buffer.
fn push_elem(walked: &mut [u8; NAME_LEN], walked_len: usize, elem: &[u8]) -> usize {
    let total = walked_len + 1 + elem.len();
    if total > NAME_LEN {
        return walked_len;
    }
    walked[walked_len] = b'/';
    walked[walked_len + 1..total].copy_from_slice(elem);
    total
}

/// Remove the last element of the walked path in `walked`, returning the
/// new length: the element's `/` goes with it, and a path with no element
/// — the root — stays as it is, so a `..` never climbs above `/`.
fn pop_elem(walked: &[u8; NAME_LEN], walked_len: usize) -> usize {
    if walked_len == 0 {
        return 0;
    }
    let mut i = walked_len - 1;
    while i > 0 && walked[i] != b'/' {
        i -= 1;
    }
    i
}

/// Split off the first element of `path`, returning it and the rest
/// after the separator that followed it.
fn split_first(path: &[u8]) -> (&[u8], &[u8]) {
    match path.iter().position(|&b| b == b'/') {
        Some(i) => (&path[..i], &path[i + 1..]),
        None => (path, &[]),
    }
}

/// The path relative to `/boot` that `name` names — `Some(b"")` for
/// `/boot` itself and `Some(rest)` for `/boot/rest` — or `None` when
/// `name` is not under `/boot`.
fn boot_rel(name: &[u8]) -> Option<&[u8]> {
    let rest = name.strip_prefix(b"/boot")?;
    match rest.first() {
        None => Some(rest),
        Some(&b'/') => Some(&rest[1..]),
        Some(_) => None,
    }
}

/// The qid of the boot file at entry `index`: the path number above the
/// root's, no version, and no directory bit.
fn file_qid(index: usize) -> Qid {
    Qid { path: BOOT_QID_BASE + index as u64, version: 0, ty: 0 }
}

/// The qid of the boot directory at the relative path `rel`: a stable
/// FNV-1a hash of the directory's own path picks a path number in the
/// range above the files', and the directory bit tells the directory
/// from a file.  Every walk and listing of the directory derives the
/// qid from the same path, so they agree, and two directories no
/// longer share a qid by sharing a first entry's index.
fn dir_qid(rel: &[u8]) -> Qid {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &b in rel {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    Qid { path: BOOT_DIR_QID_BASE + hash % BOOT_DIR_QID_SPAN, version: 0, ty: QTDIR }
}

/// The entry of `image` whose path is `path`, as its index and its
/// bytes, or `None` when the image holds no such entry: a record that
/// does not fit ends the search, so a corrupted image reads as a missing
/// entry.
fn boot_entry<'a>(image: &'a [u8], path: &[u8]) -> Option<(usize, &'a [u8])> {
    let count = bootfs::count(image)?;
    for index in 0..count {
        let (entry_path, data) = bootfs::entry(image, index)?;
        if entry_path == path {
            return Some((index, data));
        }
    }
    None
}

/// The index of the first entry under the directory `rel`, or `None`
/// when the image holds none: an entry whose path starts with `rel` and
/// a `/`.
fn boot_first_child(image: &[u8], rel: &[u8]) -> Option<usize> {
    let count = bootfs::count(image).unwrap_or(0);
    for index in 0..count {
        let (path, _) = match bootfs::entry(image, index) {
            Some(entry) => entry,
            None => break,
        };
        if path.len() > rel.len() && path[..rel.len()] == *rel && path[rel.len()] == b'/' {
            return Some(index);
        }
    }
    None
}

/// Whether the image holds an entry under the directory `rel`: an entry
/// whose path starts with `rel` and a `/`.
fn boot_child(image: &[u8], rel: &[u8]) -> bool {
    boot_first_child(image, rel).is_some()
}

/// The path of the child `elem` of the boot directory `rel` — `rel`, a
/// `/` and `elem`, or `elem` alone for `/boot` itself — written into
/// `out`, returning its length, or `None` when the result would not fit
/// in the buffer an entry path holds.
fn boot_child_path(rel: &[u8], elem: &[u8], out: &mut [u8; BOOTFS_PATH_MAX]) -> Option<usize> {
    let total = rel.len() + if rel.is_empty() { 0 } else { 1 } + elem.len();
    if total > out.len() {
        return None;
    }
    let mut at = 0;
    out[at..at + rel.len()].copy_from_slice(rel);
    at += rel.len();
    if !rel.is_empty() {
        out[at] = b'/';
        at += 1;
    }
    out[at..at + elem.len()].copy_from_slice(elem);
    Some(total)
}

/// The qid the walk gives the child `elem` of the boot directory `rel`:
/// the file entry's own qid, or the qid of the first entry under it when
/// the child is a directory the entries imply.  A walk into a file is
/// not a directory, and a child the image holds neither as a file nor as
/// a directory does not exist.
fn boot_walk(rel: &[u8], elem: &[u8]) -> crate::Result<Qid> {
    let Some(image) = boot_image() else {
        return Err(ERR_NOENT);
    };
    if !rel.is_empty() && boot_entry(image, rel).is_some() {
        return Err(ERR_NOTDIR);
    }
    let mut child = [0u8; BOOTFS_PATH_MAX];
    let len = boot_child_path(rel, elem, &mut child).ok_or(ERR_NOENT)?;
    let child = &child[..len];
    if let Some((index, _)) = boot_entry(image, child) {
        return Ok(file_qid(index));
    }
    match boot_first_child(image, child) {
        Some(_) => Ok(dir_qid(child)),
        None => Err(ERR_NOENT),
    }
}

/// The stat record of the boot file or directory `rel`: the record the
/// Chan's qid makes, with the entry's length for a file and the last
/// component of the path as the name.
fn boot_stat(chan: &Chan, rel: &[u8], buf: &mut [u8]) -> crate::Result<usize> {
    let Some(image) = boot_image() else {
        return Err(ERR_NOENT);
    };
    let length = match boot_entry(image, rel) {
        Some((_, data)) => Some(data.len() as u64),
        None if boot_child(image, rel) => None,
        None => return Err(ERR_NOENT),
    };
    let name = core::str::from_utf8(last_component(rel)).map_err(|_| ERR_NOENT)?;
    match length {
        Some(length) => dev::record_with_len(dev::ROOT, chan.qid(), name, length).encode(buf),
        None => dev::record_of(dev::ROOT, chan.qid(), name).encode(buf),
    }
}

/// The open the boot file or directory `chan` takes: a file reads and
/// executes — the `exec` call opens with [`OEXEC`] — and nothing that
/// writes, while a directory takes what [`dev::open_directory`] takes.
fn boot_open(chan: &Chan, mode: u64) -> crate::Result<()> {
    if chan.qid().is_dir() {
        dev::open_directory(mode)
    } else if mode == OREAD || mode == OEXEC {
        Ok(())
    } else {
        Err(dev::ERR_BADARG)
    }
}

/// The bytes of the boot file `rel`: the entry's data from the read's
/// offset, as many bytes as the buffer and the file hold, and zero at
/// the file's end and past it.
fn boot_file_read(rel: &[u8], offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let Some(image) = boot_image() else {
        return Err(ERR_NOENT);
    };
    let Some((_, data)) = boot_entry(image, rel) else {
        return Err(ERR_NOENT);
    };
    let start = usize::try_from(offset).unwrap_or(data.len()).min(data.len());
    let n = data.len().saturating_sub(start).min(buf.len());
    buf[..n].copy_from_slice(&data[start..start + n]);
    Ok(n)
}

/// The listing of the boot directory `rel`: the files it holds directly
/// and the directories its entry paths imply, each listed once — a
/// directory under the first entry that holds it — with the file's
/// length in its record.  The listing holds at most [`BOOT_LIST_MAX`]
/// children, and an entry whose name is not text is not listed.
fn boot_list(rel: &[u8], offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
    let Some(image) = boot_image() else {
        return Err(ERR_NOENT);
    };
    let count = bootfs::count(image).unwrap_or(0);
    let mut kids: [(Qid, &str, u64); BOOT_LIST_MAX] =
        [(Qid { path: 0, version: 0, ty: 0 }, "", 0); BOOT_LIST_MAX];
    let mut dirs: [&[u8]; BOOT_LIST_MAX] = [NO_PATH; BOOT_LIST_MAX];
    let mut dirs_len = 0;
    let mut n = 0;
    for index in 0..count {
        let Some((path, data)) = bootfs::entry(image, index) else {
            break;
        };
        let rest = if rel.is_empty() {
            path
        } else if path.len() > rel.len() && path[..rel.len()] == *rel && path[rel.len()] == b'/' {
            &path[rel.len() + 1..]
        } else {
            continue;
        };
        match rest.iter().position(|&b| b == b'/') {
            Some(i) => {
                let head = &rest[..i];
                if dirs[..dirs_len].contains(&head) {
                    continue;
                }
                let text = match core::str::from_utf8(head) {
                    Ok(text) => text,
                    Err(_) => continue,
                };
                if n == BOOT_LIST_MAX {
                    break;
                }
                let child_at = rel.len() + if rel.is_empty() { 0 } else { 1 } + i;
                dirs[dirs_len] = head;
                dirs_len += 1;
                kids[n] = (dir_qid(&path[..child_at]), text, 0);
                n += 1;
            }
            None => {
                let text = match core::str::from_utf8(rest) {
                    Ok(text) => text,
                    Err(_) => continue,
                };
                if n == BOOT_LIST_MAX {
                    break;
                }
                kids[n] = (file_qid(index), text, data.len() as u64);
                n += 1;
            }
        }
    }
    dev::read_records_with_len(dev::ROOT, offset, buf, &kids[..n])
}

/// The empty path, for the slots a directory listing has not filled.
const NO_PATH: &[u8] = &[];

/// The last component of the path `rel`: the bytes after its last `/`,
/// or the whole path when it holds none.
pub(crate) fn last_component(rel: &[u8]) -> &[u8] {
    match rel.iter().rposition(|&b| b == b'/') {
        Some(i) => &rel[i + 1..],
        None => rel,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The root holds the nine directories and nothing else, and a walk
    /// into any of them gives a directory qid on the device that serves
    /// it: the console for `dev`, the root for the rest.
    #[test]
    fn the_root_holds_nine_directories() {
        let root = lookup(b"/").expect("the root walks");
        for (name, path) in [
            ("dev", 1u64),
            ("boot", 2),
            ("bin", 3),
            ("tmp", 4),
            ("env", 5),
            ("proc", 6),
            ("fd", 7),
            ("srv", 8),
            ("mnt", 9),
        ] {
            let qid = Devroot.walk(&root, name.as_bytes()).expect("the root holds it");
            assert_eq!(qid, dir(path));
            assert!(qid.is_dir());
        }
        assert!(Devroot.walk(&root, b"nope").is_err());
    }

    /// The walk finds the Chan a path names: the root itself, the dev
    /// directory on the console device under the one qid the root gives
    /// it, the console's files, and the empty directories on the root.
    /// Every Chan is named with the whole path walked so far.
    #[test]
    fn the_walk_finds_the_chan_a_path_names() {
        let root = lookup(b"/").expect("the root walks");
        assert_eq!(root.dev(), dev::ROOT);
        assert_eq!(root.qid(), root_qid());
        assert_eq!(root.name(), b"/");

        let dev = lookup(b"/dev").expect("dev walks");
        assert_eq!(dev.dev(), dev::CONSOLE);
        assert_eq!(dev.qid(), dir(1));
        assert_eq!(dev.qid(), Devroot.walk(&root, b"dev").expect("the root holds dev"));
        assert!(dev.qid().is_dir());
        assert_eq!(dev.name(), b"/dev");

        let cons = lookup(b"/dev/cons").expect("cons walks");
        assert_eq!(cons.dev(), dev::CONSOLE);
        assert_eq!(cons.qid().path, 1);
        assert_eq!(cons.name(), b"/dev/cons");

        for (name, walked) in [(b"/dev/null", "/dev/null"), (b"/dev/zero", "/dev/zero")] {
            let chan = lookup(name).expect("the console holds it");
            assert_eq!(chan.dev(), dev::CONSOLE);
            assert_eq!(chan.name(), walked.as_bytes());
        }

        let bin = lookup(b"/bin").expect("bin walks");
        assert_eq!(bin.dev(), dev::ROOT);
        assert!(bin.qid().is_dir());
        assert_eq!(bin.name(), b"/bin");
    }

    /// A `..` climbs back out of the element before it, lexically: the
    /// Chan the parent directory was walked to comes back, with its own
    /// device and qid, and the walked name loses the element.  A `..`
    /// above the root stays at the root.
    #[test]
    fn the_walk_climbs_back_out_of_dotdot() {
        let bin = lookup(b"/dev/../bin").expect("the climb walks");
        assert_eq!(bin.dev(), dev::ROOT);
        assert_eq!(bin.qid(), dir(3));
        assert_eq!(bin.name(), b"/bin");

        let dev = lookup(b"/dev/..").expect("the climb walks");
        assert_eq!(dev.dev(), dev::ROOT);
        assert_eq!(dev.qid(), root_qid());
        assert_eq!(dev.name(), b"/");

        let root = lookup(b"/dev/../../..").expect("the climb walks");
        assert_eq!(root.qid(), root_qid());
        assert_eq!(root.name(), b"/");

        let cons = lookup(b"/dev/../dev/cons").expect("the way back in walks");
        assert_eq!(cons.dev(), dev::CONSOLE);
        assert_eq!(cons.qid().path, 1);
        assert_eq!(cons.name(), b"/dev/cons");

        assert!(lookup(b"/dev/../cons").is_err());
    }

    /// Empty elements and `.` are skipped and a trailing slash walks the
    /// same Chan, while a relative path, an empty path and a path over
    /// the limit are refused.
    #[test]
    fn the_walk_skips_what_says_nothing_and_refuses_the_rest() {
        assert_eq!(lookup(b"/dev//cons").expect("walks").qid().path, 1);
        assert_eq!(lookup(b"/./dev/./cons").expect("walks").qid().path, 1);
        assert_eq!(lookup(b"/dev/cons/").expect("walks").qid().path, 1);

        assert!(lookup(b"dev/cons").is_err());
        assert!(lookup(b"").is_err());
        let long = [b'/'; PATH_MAX + 1];
        assert!(lookup(&long).is_err());
    }

    /// A name the device does not hold is refused, and so is a walk into
    /// one of the empty directories.
    #[test]
    fn the_walk_refuses_what_is_not_there() {
        assert!(lookup(b"/nope").is_err());
        assert!(lookup(b"/dev/nope").is_err());
        assert!(lookup(b"/bin/nope").is_err());
    }

    /// Pack `entries` into a boot image and hand it to [`set_boot`],
    /// returning the image: the tests leak it, as the image outlives the
    /// test that sets it.
    fn set_test_boot(entries: &[(&str, &[u8])]) -> &'static [u8] {
        let mut out = [0u8; 4096];
        let size = crate::bootfs::Writer::new(&mut out, entries).build().expect("the image packs");
        let image: &'static [u8] = alloc::boxed::Box::leak(out[..size].to_vec().into_boxed_slice());
        set_boot(image);
        image
    }

    /// The size a stat record of `name` encodes to: the header, the name
    /// and the three owner strings, each with its terminator.
    fn record_len(name: &str) -> usize {
        ninep::HEADER_LEN + name.len() + 1 + 3 * (dev::OWNER.len() + 1)
    }

    /// The boot archive serves under `/boot`: the walk finds the files
    /// and the directories the entries imply, the stat carries the
    /// file's length, the reads return the bytes and the listings, and
    /// the writes fail — while a corrupted image serves nothing and a
    /// missing one serves the paths as missing.
    #[test]
    fn the_boot_archive_serves_under_boot() {
        assert!(lookup(b"/boot/bin/echo").is_err());
        assert!(lookup(b"/boot/lib").is_err());

        let image = set_test_boot(&[
            ("bin/echo", b"echo bytes"),
            ("bin/init", b"init bytes"),
            ("lib/motd", b"message of the day\n"),
        ]);

        let boot = lookup(b"/boot").expect("boot walks");
        assert_eq!(boot.qid(), dir(2));
        assert!(boot.qid().is_dir());
        assert_eq!(boot.dev(), dev::ROOT);

        let bin = lookup(b"/boot/bin").expect("bin walks");
        assert!(bin.qid().is_dir());
        assert_eq!(bin.qid(), dir_qid(b"bin"));
        assert_eq!(bin.name(), b"/boot/bin");

        let echo = lookup(b"/boot/bin/echo").expect("echo walks");
        assert!(!echo.qid().is_dir());
        assert_eq!(echo.qid().path, BOOT_QID_BASE);
        assert_eq!(echo.name(), b"/boot/bin/echo");

        let motd = lookup(b"/boot/lib/motd").expect("motd walks");
        assert_eq!(motd.qid().path, BOOT_QID_BASE + 2);

        assert!(lookup(b"/boot/bin/echo/x").is_err());
        assert!(lookup(b"/boot/bin/nope").is_err());
        assert!(lookup(b"/boot/nope").is_err());

        let mut buf = [0u8; dev::RECORD_MAX];
        let n = dev::stat(&echo, &mut buf).expect("the file stats");
        let rec = ninep::Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(rec.name, "echo");
        assert_eq!(rec.length, b"echo bytes".len() as u64);
        assert_eq!(rec.qid, echo.qid());

        let n = dev::stat(&bin, &mut buf).expect("the directory stats");
        let rec = ninep::Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(rec.name, "bin");
        assert_eq!(rec.length, 0);
        assert!(rec.qid.is_dir());
        assert_eq!(rec.qid, bin.qid());

        assert_eq!(Devroot.open(&echo, OREAD), Ok(()));
        assert_eq!(Devroot.open(&echo, OEXEC), Ok(()));
        assert!(Devroot.open(&echo, crate::syscall::OWRITE).is_err());
        assert!(Devroot.open(&echo, crate::syscall::ORDWR).is_err());
        assert_eq!(Devroot.open(&bin, OREAD), Ok(()));
        assert!(Devroot.open(&bin, crate::syscall::OWRITE).is_err());
        assert_eq!(Devroot.open(&boot, OREAD), Ok(()));

        let mut buf = [0u8; 64];
        let n = Devroot.read(&echo, 0, &mut buf).expect("the file reads");
        assert_eq!(&buf[..n], &b"echo bytes"[..]);
        let n = Devroot.read(&echo, 5, &mut buf).expect("the file reads");
        assert_eq!(&buf[..n], &b"bytes"[..]);
        let n = Devroot.read(&echo, 100, &mut buf).expect("the file reads");
        assert_eq!(n, 0);

        let mut buf = [0u8; 256];
        let n = Devroot.read(&boot, 0, &mut buf).expect("the listing reads");
        assert_eq!(n, record_len("bin") + record_len("lib"));
        let first = ninep::Stat::decode(&buf).expect("the first record decodes");
        assert_eq!(first.name, "bin");
        assert_eq!(first.qid, dir_qid(b"bin"));
        let second =
            ninep::Stat::decode(&buf[record_len("bin")..]).expect("the second record decodes");
        assert_eq!(second.name, "lib");
        assert_eq!(second.qid, dir_qid(b"lib"));

        let n = Devroot.read(&bin, 0, &mut buf).expect("the listing reads");
        assert_eq!(n, record_len("echo") + record_len("init"));
        let first = ninep::Stat::decode(&buf).expect("the first record decodes");
        assert_eq!(first.name, "echo");
        assert_eq!(first.length, b"echo bytes".len() as u64);
        let second =
            ninep::Stat::decode(&buf[record_len("echo")..]).expect("the second record decodes");
        assert_eq!(second.name, "init");
        assert_eq!(second.length, b"init bytes".len() as u64);

        assert!(Devroot.write(&echo, 0, b"x").is_err());
        assert!(Devroot.write(&bin, 0, b"x").is_err());

        let mut broken = image.to_vec();
        broken[crate::bootfs::BOOTFS_HEADER] = 0;
        set_boot(alloc::boxed::Box::leak(broken.into_boxed_slice()));
        assert!(lookup(b"/boot/bin/echo").is_err());
        assert!(lookup(b"/boot/lib/motd").is_err());
        let boot = lookup(b"/boot").expect("boot walks");
        assert_eq!(Devroot.read(&boot, 0, &mut buf).expect("the listing reads"), 0);
    }
}
