//! The root of the tree: the fixed read-only `/` and the walk that
//! finds the Chan a path names.  The root holds nine directories —
//! `/dev`, `/boot`, `/bin`, `/tmp`, `/env`, `/proc`, `/fd`, `/srv` and
//! `/mnt` — and only `/dev` is populated.  Binding `/dev` to a device of
//! its own comes in T5, so for now the root delegates the `dev`
//! directory to the console device, which serves its files.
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

use crate::chan::{Chan, NAME_LEN, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADPATH, ERR_NOENT, ERR_NOTDIR, ERR_UNSUPPORTED, PATH_MAX};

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

impl Dev for Devroot {
    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
        ROOT_CHILDREN
            .iter()
            .find(|(_, name)| name.as_bytes() == elem)
            .map(|(qid, _)| *qid)
            .ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let qid = chan.qid();
        let (_, name) =
            ROOT_CHILDREN.iter().find(|(child, _)| child.path == qid.path).ok_or(ERR_NOENT)?;
        dev::record_of(dev::ROOT, qid, name).encode(buf)
    }

    fn open(&self, chan: &Chan, mode: u64) -> crate::Result<()> {
        if chan.qid().is_dir() { dev::open_directory(mode) } else { Err(ERR_UNSUPPORTED) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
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
}
