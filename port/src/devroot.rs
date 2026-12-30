//! The root of the tree: the fixed read-only `/`.  The root holds twelve
//! directories — `/dev`, `/boot`, `/bin`, `/tmp`, `/env`, `/proc`, `/fd`,
//! `/srv`, `/mnt`, `/rc`, `/n` and `/lib` — all empty but `/boot`, which serves the boot archive
//! [`set_boot`] sets, and `/n`, which has the empty directory `disk` for `init` to mount
//! a disk on; the name space binds the other devices onto them.
//! The archive's files are read-only, and its directories are the ones the
//! entry paths imply.
//!
//! A file is served by its qid alone, never by the name of its Chan, so it
//! is the same file wherever a bind puts it: [`place`] turns the qid back
//! into what it stands for.

use alloc::sync::Arc;

use crate::bootfs;
use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_NOENT, ERR_NOTDIR, Owner};
use crate::mcslock::IrqLock;
use crate::syscall::{OEXEC, OREAD};

/// The root device.
pub struct Devroot;

/// The twelve directories of the root, by the qid the root gives them and
/// their names: the one list the walk, the stat and the directory read
/// share.
const ROOT_CHILDREN: [(Qid, &str); 12] = [
    (dir(1), "dev"),
    (dir(2), "boot"),
    (dir(3), "bin"),
    (dir(4), "tmp"),
    (dir(5), "env"),
    (dir(6), "proc"),
    (dir(7), "fd"),
    (dir(8), "srv"),
    (dir(9), "mnt"),
    (dir(10), "rc"),
    (dir(11), "n"),
    (dir(13), "lib"),
];

/// The qid path number of `/n` in [`ROOT_CHILDREN`].
const MOUNTS_PATH: u64 = 11;

/// What `/n` holds.
const MOUNTS: [(Qid, &str); 1] = [(dir(12), "disk")];

/// The qid path number of `/boot` in [`ROOT_CHILDREN`].
const BOOT_PATH: u64 = 2;

/// The qid path number of the archive's first file: the files are numbered
/// by entry from here, above the root's own directories.
const BOOT_FILE_BASE: u64 = 16;

/// The lowest qid path number of the archive's directories, above any
/// file's.
const BOOT_DIR_BASE: u64 = 0x8000_0000;

/// The path numbers each entry has for the directories it implies: one for
/// every length its path may be cut at.
const BOOT_DIR_SPAN: u64 = bootfs::BOOTFS_PATH_MAX as u64 + 1;

/// The boot archive image the root serves under `/boot`, empty until the
/// kernel sets it at boot.
static BOOT: IrqLock<&'static [u8]> = IrqLock::new("boot", &[]);

/// Set the boot archive image the root serves under `/boot`.  The
/// kernel calls it once, at boot, with the image it embeds.
pub fn set_boot(image: &'static [u8]) {
    BOOT.with(|slot| *slot = image);
}

/// What a qid of the root device stands for.
enum Place {
    /// `/` itself.
    Root,
    /// `/n`.
    Mounts,
    /// One of the empty directories, by name.
    Empty(&'static str),
    /// The boot archive's directory at this path in the archive.
    BootDir(&'static [u8]),
    /// The boot archive's file with this path in the archive and these
    /// bytes.
    BootFile(&'static [u8], &'static [u8]),
}

/// What `qid` stands for, or an error when it is not one the device gave.
fn place(qid: Qid) -> crate::Result<Place> {
    let entry = |index: u64| bootfs::entry(BOOT.with(|image| *image), usize::try_from(index).ok()?);
    let found = if !qid.is_dir() {
        qid.path
            .checked_sub(BOOT_FILE_BASE)
            .and_then(entry)
            .map(|(path, data)| Place::BootFile(path, data))
    } else if let Some(n) = qid.path.checked_sub(BOOT_DIR_BASE) {
        entry(n / BOOT_DIR_SPAN)
            .and_then(|(path, _)| path.get(..(n % BOOT_DIR_SPAN) as usize))
            .map(Place::BootDir)
    } else if qid == root_qid() {
        Some(Place::Root)
    } else if qid.path == BOOT_PATH {
        Some(Place::BootDir(b""))
    } else if qid.path == MOUNTS_PATH {
        Some(Place::Mounts)
    } else {
        let mut empty = ROOT_CHILDREN.iter().chain(&MOUNTS);
        empty.find(|(child, _)| *child == qid).map(|(_, name)| Place::Empty(name))
    };
    found.ok_or(ERR_NOENT)
}

impl Dev for Devroot {
    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let find = |children: &[(Qid, &str)]| {
            children.iter().find(|(_, name)| name.as_bytes() == elem).map(|(qid, _)| *qid)
        };
        let child = match place(dir.qid())? {
            Place::Root => find(&ROOT_CHILDREN),
            Place::Mounts => find(&MOUNTS),
            Place::Empty(_) => None,
            Place::BootDir(path) => boot_children(path)
                .find(|(_, name, _)| name.as_bytes() == elem)
                .map(|(qid, _, _)| qid),
            Place::BootFile(..) => return Err(ERR_NOTDIR),
        };
        child.map(Node::from).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let (name, length) = match place(chan.qid())? {
            Place::Root => ("/", 0),
            Place::Mounts => ("n", 0),
            Place::Empty(name) => (name, 0),
            Place::BootDir(b"") => ("boot", 0),
            Place::BootDir(path) => (text(last_component(path))?, 0),
            Place::BootFile(path, data) => (text(last_component(path))?, data.len() as u64),
        };
        dev::record_with_len(dev::ROOT, chan.qid(), name, length).encode(buf)
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    /// The archive's files are read or run.
    fn perm(&self, _qid: Qid) -> crate::Result<u32> {
        Ok(0o555)
    }

    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        dev::length_in_stat(self, chan)
    }

    /// The archive never changes, so the one version its files have stands for their bytes.
    fn version(&self, chan: &Chan) -> Option<u32> {
        Some(chan.qid().version)
    }

    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        match place(chan.qid())? {
            Place::BootFile(..) if mode == OREAD || mode == OEXEC => {}
            Place::BootFile(..) => return Err(dev::ERR_BADARG),
            _ => dev::open_directory(mode)?,
        }
        Ok(chan)
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match place(chan.qid())? {
            Place::Root => dev::read_records(dev::ROOT, offset, buf, &ROOT_CHILDREN),
            Place::Mounts => dev::read_records(dev::ROOT, offset, buf, &MOUNTS),
            Place::Empty(_) => Ok(0),
            Place::BootDir(path) => {
                dev::read_records_with_len(dev::ROOT, offset, buf, boot_children(path))
            }
            Place::BootFile(_, data) => {
                let start = usize::try_from(offset).unwrap_or(data.len()).min(data.len());
                let n = (data.len() - start).min(buf.len());
                buf[..n].copy_from_slice(&data[start..start + n]);
                Ok(n)
            }
        }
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

/// A new Chan for `/`, where every walk that is not of a `#` name starts.  The
/// device has no `#` name of its own, so this is how it is attached.
pub fn root() -> crate::Result<Arc<Chan>> {
    Chan::root(dev::ROOT, 0, Node::from(root_qid()), b"/")
}

/// The qid of the root's `dev` directory: the place the boot name space
/// binds `#c` onto.
#[cfg(test)]
pub(crate) fn dev_qid() -> Qid {
    dir(1)
}

/// The children of the boot archive's directory at `path`, each a qid, a
/// name and a length: the files in it, and the directories in it, each
/// given once, by the first entry below it.  The list ends at an entry the
/// reader refuses, and leaves out a name that is not text.
fn boot_children(path: &'static [u8]) -> impl Iterator<Item = (Qid, &'static str, u64)> {
    let image = BOOT.with(|image| *image);
    let entries = move || (0..).map_while(move |index| bootfs::entry(image, index));
    entries().enumerate().filter_map(move |(index, (entry, data))| {
        let rest = below(path, entry)?;
        let Some(len) = rest.iter().position(|&b| b == b'/') else {
            let qid = Qid { path: BOOT_FILE_BASE + index as u64, version: 0, ty: 0 };
            return Some((qid, text(rest).ok()?, data.len() as u64));
        };
        let cut = entry.len() - rest.len() + len;
        if entries().position(|(other, _)| below(&entry[..cut], other).is_some()) != Some(index) {
            return None;
        }
        let qid = dir(BOOT_DIR_BASE + index as u64 * BOOT_DIR_SPAN + cut as u64);
        Some((qid, text(&rest[..len]).ok()?, 0))
    })
}

/// The path of `entry` relative to the archive's directory at `path`, or
/// `None` when it is not below it.
fn below<'a>(path: &[u8], entry: &'a [u8]) -> Option<&'a [u8]> {
    if path.is_empty() { Some(entry) } else { entry.strip_prefix(path)?.strip_prefix(b"/") }
}

/// The name `bytes` as text.
fn text(bytes: &[u8]) -> crate::Result<&str> {
    core::str::from_utf8(bytes).map_err(|_| ERR_NOENT)
}

/// The last component of `path`: the bytes after its last `/`, or the whole
/// path when it holds none or is `/` itself.
pub(crate) fn last_component(path: &[u8]) -> &[u8] {
    match path.iter().rposition(|&b| b == b'/') {
        Some(i) if path.len() > 1 => &path[i + 1..],
        _ => path,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::namespace::{Nspace, lookup};
    use std::sync::OnceLock;
    use std::vec::Vec;

    /// The root holds the twelve directories and nothing else, and a walk
    /// into any of them gives its directory qid: the console serves the
    /// `dev` directory's files through the name space, and the root
    /// serves the rest, all of them empty.
    #[test]
    fn the_root_holds_twelve_directories() {
        let root = Chan::new(dev::ROOT, root_qid(), b"/").expect("there is memory");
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
            ("rc", 10),
            ("n", 11),
            ("lib", 13),
        ] {
            let Node { qid, .. } = Devroot.walk(&root, name.as_bytes()).expect("the root holds it");
            assert_eq!(qid, dir(path));
            assert!(qid.is_dir());
        }
        assert!(Devroot.walk(&root, b"nope").is_err());
    }

    /// A name the device does not hold is refused, and so is a walk into
    /// one of the empty directories.
    #[test]
    fn the_root_refuses_what_is_not_there() {
        let root = Chan::new(dev::ROOT, root_qid(), b"/").expect("there is memory");
        let bin = Chan::new(dev::ROOT, dir(3), b"/bin").expect("there is memory");
        assert!(Devroot.walk(&root, b"dev").is_ok());
        assert!(Devroot.walk(&root, b"nope").is_err());
        assert!(Devroot.walk(&bin, b"nope").is_err());
    }

    /// The Chan the path names in a group with no mounts: the boot
    /// archive serves under the root's own tree, where the name space
    /// mounts nothing, so the walk is the root's walk.
    fn boot_lookup(path: &[u8]) -> crate::Result<alloc::sync::Arc<Chan>> {
        lookup(&Nspace::new(), path, true)
    }

    /// Pack `entries` into a boot image, kept in `image` because it outlives the
    /// test that sets it, and hand it to [`set_boot`].
    fn set_test_boot(image: &'static OnceLock<Vec<u8>>, entries: &[(&str, &[u8])]) {
        let mut out = [0u8; 4096];
        let size = crate::bootfs::Writer::new(&mut out, entries).build().expect("the image packs");
        set_boot(image.get_or_init(|| out[..size].to_vec()));
    }

    /// The files of the archive have a version, since they never change, and those of the
    /// devices whose files do without counting it, or count it for one group, have none.
    #[test]
    fn only_a_file_that_is_known_by_its_version_has_one() {
        let chan = |dev, path| Chan::new(dev, Qid { path, version: 0, ty: 0 }, b"file").unwrap();
        for dev in 0..dev::DEVICES.len() {
            let want = (dev == dev::ROOT).then_some(0);
            if dev != dev::MOUNT {
                assert_eq!(dev::version(&chan(dev, BOOT_FILE_BASE)), want, "device {dev}");
            }
        }
    }

    /// The size a stat record of `name` encodes to: the header, the name
    /// and the three owner strings, each with its length.
    fn record_len(name: &str) -> usize {
        ninep::HEADER_LEN + 2 + name.len() + 3 * (2 + "r9".len())
    }

    /// The names a read of the directory at `path` lists.
    fn names(ns: &Nspace, path: &[u8]) -> alloc::vec::Vec<alloc::string::String> {
        let chan = lookup(ns, path, true).and_then(|chan| dev::open(chan, OREAD));
        let chan = chan.expect("the directory opens");
        let mut buf = [0u8; 1024];
        let n = dev::read(&chan, 0, &mut buf).expect("the directory reads");
        let mut names = alloc::vec::Vec::new();
        let mut at = 0;
        while at < n {
            let rec = ninep::Stat::decode(&buf[at..n]).expect("the record decodes");
            names.push(rec.name.into());
            at += record_len(rec.name);
        }
        names
    }

    /// The bytes of the file at `path`.
    fn contents(ns: &Nspace, path: &[u8]) -> alloc::vec::Vec<u8> {
        let chan = lookup(ns, path, true).expect("the file walks");
        let chan = dev::open(chan, OREAD).expect("the file opens");
        let mut buf = [0u8; 64];
        let n = dev::read(&chan, 0, &mut buf).expect("the file reads");
        buf[..n].to_vec()
    }

    /// The root's directories are empty until something is bound onto them,
    /// and `/` has a stat of its own.
    #[test]
    fn the_empty_directories_hold_nothing() {
        let ns = Nspace::new();
        assert_eq!(names(&ns, b"/n"), ["disk"]);
        let is_empty = |qid: Qid| ![BOOT_PATH, MOUNTS_PATH].contains(&qid.path);
        let empty = ROOT_CHILDREN.iter().filter(|(qid, _)| is_empty(*qid));
        for name in empty.map(|(_, name)| *name).chain(["n/disk"]) {
            let path = [b"/", name.as_bytes()].concat();
            assert!(names(&ns, &path).is_empty());
            for child in [&b"/dev"[..], b"/bin", b"/nope"] {
                let path = [&path, child].concat();
                assert_eq!(lookup(&ns, &path, true).err(), Some(ERR_NOENT));
            }
        }
        assert_eq!(names(&ns, b"/").len(), ROOT_CHILDREN.len());
        let mut buf = [0u8; dev::RECORD_MAX];
        let n =
            dev::stat(&Chan::new(dev::ROOT, root_qid(), b"/").expect("there is memory"), &mut buf)
                .expect("it stats");
        assert_eq!(ninep::Stat::decode(&buf[..n]).expect("the record decodes").name, "/");
    }

    /// A boot file is served by its qid, whatever name reached it: below a
    /// bind of a boot directory at any depth, and below a bind onto a boot
    /// directory.
    #[test]
    fn a_bind_moves_the_boot_files() {
        let _lock = crate::proc::lock_for_test();
        static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
        let entries: [(&str, &[u8]); 4] = [
            ("bin/echo", b"echo"),
            ("bin/aux/deep/halt", b"halt"),
            ("bin/aux/init", b"init"),
            ("lib/motd", b"motd"),
        ];
        set_test_boot(&IMAGE, &entries);
        let ns = Nspace::new();
        let bind = |new: &[u8], old: &[u8]| {
            let new = lookup(&ns, new, true).expect("new walks");
            let old = lookup(&ns, old, false).expect("old walks");
            ns.bind(&new, &old, crate::syscall::MREPL).expect("the bind takes");
        };

        bind(b"/boot", b"/mnt");
        assert_eq!(names(&ns, b"/mnt"), ["bin", "lib"]);
        assert_eq!(names(&ns, b"/mnt/bin"), ["echo", "aux"]);
        assert_eq!(names(&ns, b"/mnt/bin/aux"), ["deep", "init"]);
        assert_eq!(contents(&ns, b"/mnt/bin/aux/deep/halt"), b"halt");
        assert_eq!(contents(&ns, b"/mnt/lib/motd"), b"motd");

        bind(b"/boot/lib", b"/boot/bin/aux");
        assert_eq!(names(&ns, b"/boot/bin/aux"), ["motd"]);
        assert_eq!(contents(&ns, b"/boot/bin/aux/motd"), b"motd");
        assert!(lookup(&ns, b"/boot/bin/aux/init", true).is_err());

        bind(b"/tmp", b"/boot/bin");
        assert!(names(&ns, b"/boot/bin").is_empty());
        assert!(lookup(&ns, b"/boot/bin/echo", true).is_err());
        set_boot(&[]);
    }

    /// A directory of the archive may have the name of one above it or beside it, and each
    /// has its own files.
    #[test]
    fn boot_directories_of_one_name_are_apart() {
        let _lock = crate::proc::lock_for_test();
        static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
        let entries: [(&str, &[u8]); 5] = [
            ("bin/rc", b"program"),
            ("rc/bin/lc", b"script"),
            ("rc/lib/profile", b"profile"),
            ("lib/motd", b"motd"),
            ("rc/bin/rc/bin", b"deep"),
        ];
        set_test_boot(&IMAGE, &entries);
        let ns = Nspace::new();
        assert_eq!(names(&ns, b"/boot"), ["bin", "rc", "lib"]);
        assert_eq!(names(&ns, b"/boot/bin"), ["rc"]);
        assert_eq!(names(&ns, b"/boot/rc"), ["bin", "lib"]);
        assert_eq!(names(&ns, b"/boot/rc/bin"), ["lc", "rc"]);
        assert_eq!(names(&ns, b"/boot/rc/lib"), ["profile"]);
        assert_eq!(names(&ns, b"/boot/lib"), ["motd"]);
        assert_eq!(contents(&ns, b"/boot/bin/rc"), b"program");
        assert_eq!(contents(&ns, b"/boot/rc/bin/rc/bin"), b"deep");
        set_boot(&[]);
    }

    /// The boot archive serves under `/boot`: the walk finds the files
    /// and the directories the entries imply, the stat carries the
    /// file's length, the reads return the bytes and the listings, and
    /// the writes fail — a boot file is served by its qid under the name
    /// a bind gave it too, and a corrupted image serves nothing while a
    /// missing one serves the paths as missing.
    #[test]
    fn the_boot_archive_serves_under_boot() {
        let _lock = crate::proc::lock_for_test();
        set_boot(&[]);
        assert!(boot_lookup(b"/boot/bin/echo").is_err());
        assert!(boot_lookup(b"/boot/lib").is_err());

        static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
        static BROKEN: OnceLock<Vec<u8>> = OnceLock::new();
        let entries: [(&str, &[u8]); 3] = [
            ("bin/echo", b"echo bytes"),
            ("bin/init", b"init bytes"),
            ("lib/motd", b"message of the day\n"),
        ];
        set_test_boot(&IMAGE, &entries);

        let boot = boot_lookup(b"/boot").expect("boot walks");
        assert_eq!(boot.qid(), dir(2));
        assert!(boot.qid().is_dir());
        assert_eq!(boot.dev(), dev::ROOT);

        let bin = boot_lookup(b"/boot/bin").expect("bin walks");
        assert!(bin.qid().is_dir());
        assert_eq!(bin.name(), b"/boot/bin");

        let echo = boot_lookup(b"/boot/bin/echo").expect("echo walks");
        assert!(!echo.qid().is_dir());
        assert_eq!(echo.qid().path, BOOT_FILE_BASE);
        assert_eq!(echo.name(), b"/boot/bin/echo");

        let motd = boot_lookup(b"/boot/lib/motd").expect("motd walks");
        assert_eq!(motd.qid().path, BOOT_FILE_BASE + 2);

        assert!(boot_lookup(b"/boot/bin/echo/x").is_err());
        assert!(boot_lookup(b"/boot/bin/nope").is_err());
        assert!(boot_lookup(b"/boot/nope").is_err());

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

        assert!(Devroot.open(echo.clone(), OREAD).is_ok());
        assert!(Devroot.open(echo.clone(), OEXEC).is_ok());
        assert!(Devroot.open(echo.clone(), crate::syscall::OWRITE).is_err());
        assert!(Devroot.open(echo.clone(), crate::syscall::ORDWR).is_err());
        assert!(Devroot.open(bin.clone(), OREAD).is_ok());
        assert!(Devroot.open(bin.clone(), crate::syscall::OWRITE).is_err());
        assert!(Devroot.open(boot.clone(), OREAD).is_ok());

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
        assert_eq!(first.qid, bin.qid());
        let second =
            ninep::Stat::decode(&buf[record_len("bin")..]).expect("the second record decodes");
        assert_eq!(second.name, "lib");
        assert_eq!(second.qid, boot_lookup(b"/boot/lib").expect("lib walks").qid());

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

        let bound = Chan::new(dev::ROOT, echo.qid(), b"/bin/echo").expect("there is memory");
        let mut buf = [0u8; dev::RECORD_MAX];
        let n = dev::stat(&bound, &mut buf).expect("the bound file stats");
        let rec = ninep::Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(rec.name, "echo");
        assert_eq!(rec.length, b"echo bytes".len() as u64);
        assert_eq!(rec.qid, echo.qid());
        assert!(Devroot.open(bound.clone(), OREAD).is_ok());
        assert!(Devroot.open(bound.clone(), OEXEC).is_ok());
        assert!(Devroot.open(bound.clone(), crate::syscall::OWRITE).is_err());
        let n = Devroot.read(&bound, 0, &mut buf).expect("the bound file reads");
        assert_eq!(&buf[..n], &b"echo bytes"[..]);

        let mut broken = IMAGE.get().expect("it is set").clone();
        broken[crate::bootfs::BOOTFS_HEADER] = 0;
        set_boot(BROKEN.get_or_init(|| broken));
        assert!(boot_lookup(b"/boot/bin/echo").is_err());
        assert!(boot_lookup(b"/boot/lib/motd").is_err());
        let boot = boot_lookup(b"/boot").expect("boot walks");
        assert_eq!(Devroot.read(&boot, 0, &mut buf).expect("the listing reads"), 0);
        assert!(Devroot.open(bound.clone(), OREAD).is_err());
    }
}
