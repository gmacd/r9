//! Disks with a number of them set to what it should not be, and what the file system
//! promises of 9P.

extern crate std;

use std::boxed::Box;
use std::collections::{BTreeMap, BTreeSet};
use std::format;
use std::string::{String, ToString};
use std::vec;
use std::vec::Vec;

use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, QTAPPEND, QTDIR, Stat, record_len};

use super::cuts::{BY, Tape, find, scan, word};
use crate::*;

type Image = Vec<Box<Block>>;

const COUNT: u32 = 96;

/// A disk with files of each depth of pointers, and the inode of each path.
fn sample() -> (Image, BTreeMap<String, u32>) {
    let mut tape = Tape::blank(COUNT);
    format(&mut tape, BY).unwrap();
    let mut fs = Fs::mount(tape.clone()).unwrap();
    for path in ["p/", "p/q/", "e/", "a", "big", "huge", "log", "p/c", "p/q/x"] {
        let is_dir = path.ends_with('/');
        let path = path.trim_end_matches('/');
        let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
        let dir = find(&mut fs, dir).unwrap();
        let mode = match name {
            _ if is_dir => DMDIR | 0o755,
            "log" => DMAPPEND | 0o644,
            _ => 0o644,
        };
        let id = fs.create(dir, name, mode, BY).unwrap();
        let (at, len) = match name {
            "big" => (0, 14 * BLOCK),
            "huge" => (1040 * BLOCK as u64, 10),
            _ => (3, BLOCK),
        };
        if !is_dir {
            fs.write(id, at, &vec![b'x'; len], BY).unwrap();
        }
    }
    let image = tape.image();
    let tree = scan(&image).unwrap().tree;
    let inos = tree.into_iter().map(|(path, (ino, _))| (path, ino));
    (image, inos.collect())
}

/// What became of a disk.
#[derive(Debug, PartialEq, Clone, Copy)]
enum Verdict {
    NotOne,
    Clean,
    Repairable,
    Damaged,
}

/// Do all there is to do on a disk: nothing may panic, go on without end, or write
/// where no file has its blocks.
fn exercise(what: &str, image: &Image) -> Verdict {
    let few = 12 * image.len();
    let mut tape = Tape::new(image.clone());
    let mut memory = vec![0x5A; scratch_len(&mut tape).unwrap_or(4096)];
    let mut found = Vec::new();
    let result = check(&mut tape, &mut memory, |finding| found.push(finding));
    assert!(tape.reel().reads < few, "{what}: check: {}", tape.reel().reads);
    assert!(tape.reel().log.is_empty(), "{what}: a check wrote");
    assert!(found.len() < 40 * image.len(), "{what}: {} findings", found.len());
    let verdict = match &result {
        Err(_) => Verdict::NotOne,
        Ok(_) if found.is_empty() => Verdict::Clean,
        Ok(_) if found.iter().all(Finding::is_repairable) => Verdict::Repairable,
        Ok(_) => Verdict::Damaged,
    };
    if verdict == Verdict::Clean {
        readable(what, image);
        let raw = scan(image).unwrap_or_else(|err| panic!("{what}: called clean, but {err}"));
        assert_eq!(raw.lost + raw.leaked + raw.past, 0, "{what}: called clean");
        bounded(what, image);
    }
    use_all(what, image);
    let mut tape = Tape::new(image.clone());
    let result = repair(&mut tape, &mut memory, |_| {});
    assert!(tape.reel().reads < 2 * few, "{what}: repair");
    match verdict {
        Verdict::Clean | Verdict::Repairable => {
            result.unwrap_or_else(|err| panic!("{what}: repair: {err}"));
            let summary = check(&mut tape, &mut memory, |_| {}).unwrap();
            assert_eq!(summary.repairable + summary.damage, 0, "{what}: repaired");
            scan(&tape.image()).unwrap_or_else(|err| panic!("{what}: repaired, but {err}"));
            if *image != sample().0 {
                use_all(what, &tape.image());
            }
        }
        _ => {
            assert!(result.is_err(), "{what}: repaired {found:?}");
            assert!(tape.reel().log.is_empty(), "{what}: half a repair");
        }
    }
    verdict
}

/// On a disk the checker found nothing wrong with, each file must have its record and
/// its bytes.
fn readable(what: &str, image: &Image) {
    let mut fs = Fs::mount(Tape::new(image.clone())).unwrap();
    let mut buf = vec![0; 3 * BLOCK];
    for (path, (_, bytes)) in &scan(image).unwrap().tree {
        let fail = |err: &str| -> ! { panic!("{what}: called clean, but {path}: {err}") };
        let id = find(&mut fs, path).unwrap_or_else(|err| fail(err));
        let len = fs.stat(id, &mut buf).unwrap_or_else(|err| fail(err));
        Stat::decode(&buf[..len]).unwrap_or_else(|err| fail(err));
        match bytes {
            Some(bytes) => {
                let n = fs.read(id, 0, &mut buf).unwrap_or_else(|err| fail(err));
                assert_eq!(buf[..n], bytes[..bytes.len().min(buf.len())]);
            }
            None => {
                fs.read_dir(id, 0, &mut buf).unwrap_or_else(|err| fail(err));
            }
        }
    }
}

/// Try each operation on each file that can be reached, whatever it answers.
fn use_all(what: &str, image: &Image) {
    let tape = Tape::new(image.clone());
    let Ok(mut fs) = Fs::mount(tape.clone()) else {
        return;
    };
    let few = 40 * image.len() + 4000;
    let calm = |what: &str, op: &str| {
        let mut reel = tape.reel();
        assert!(reel.reads < few, "{what}: {op}: {} reads", reel.reads);
        reel.reads = 0;
        for (block, _) in core::mem::take(&mut reel.log) {
            assert!((2..COUNT - 1).contains(&block), "{what}: {op} wrote {block}");
        }
    };
    calm(what, "mount");
    let mut buf = vec![0; 5000];
    let mut todo = vec![ROOT];
    let mut seen = BTreeSet::from([ROOT]);
    while let Some(id) = todo.pop() {
        let mut from = 0;
        for _ in 0..100 {
            let Ok((n, next)) = fs.read_dir(id, from, &mut buf) else {
                break;
            };
            calm(what, "read_dir");
            if n == 0 {
                break;
            }
            assert!(next > from, "{what}: read_dir stays at {from}");
            from = next;
            let mut at = 0;
            while at < n {
                let len = record_len(&buf[at..n]).unwrap();
                let stat = Stat::decode(&buf[at..at + len]).unwrap();
                if seen.insert(stat.qid.path) && seen.len() < 60 {
                    todo.push(stat.qid.path);
                }
                at += len;
            }
        }
        calm(what, "read_dir");
        for name in ["..", ".", "a", "c", "nothing", ""] {
            if let Ok(to) = fs.walk(id, name)
                && seen.insert(to)
                && seen.len() < 60
            {
                todo.push(to);
            }
            calm(what, "walk");
        }
        let _ = (fs.stat(id, &mut buf), fs.qid(id), fs.is_dir(id), fs.parent(id));
        calm(what, "stat");
        for at in [0, 4095, 12 * 4096, 1036 * 4096 + 5, FILE_MAX - 1, FILE_MAX, u64::MAX] {
            let _ = fs.read(id, at, &mut buf);
            calm(what, "read");
        }
    }
    let ids: Vec<Id> = seen.into_iter().chain([0, 5 << 32, u64::MAX, 31, 32, 999]).collect();
    for &id in &ids {
        for at in [0, 11 * 4096, 1036 * 4096 + 5, FILE_MAX - 5, u64::MAX - 2] {
            let _ = fs.write(id, at, &buf[..4097], BY);
            calm(what, "write");
        }
        let _ = fs.open(id);
        for len in [u64::MAX - 1, FILE_MAX, 1030 * 4096 + 1, 5, 0] {
            let _ = fs.set_len(id, len, BY);
            calm(what, "set_len");
        }
        let _ = (fs.create(id, "new", 0o644, BY), fs.create(id, "newdir", DMDIR, BY));
        calm(what, "create");
        let wanted = Stat { name: "other", ..Stat::unchanged() };
        let _ = fs.wstat(id, &wanted, BY);
        calm(what, "wstat");
    }
    for &id in ids.iter().rev() {
        let _ = fs.remove(id, BY);
        calm(what, "remove");
        let _ = fs.close(id);
        calm(what, "close");
    }
}

/// Change one file at a time on a disk the checker found nothing wrong with, and look
/// at each block written: it must be the file's, or nobody's, and in a block that
/// inodes share only the inodes concerned may change.
fn bounded(what: &str, image: &Image) {
    let raw = scan(image).unwrap();
    let layout = Layout::new(image.len() as u32).unwrap();
    for (path, (ino, _)) in &raw.tree {
        for op in 0..6 {
            let tape = Tape::new(image.clone());
            let mut fs = Fs::mount(tape.clone()).unwrap();
            let id = find(&mut fs, path).unwrap();
            let dir = fs.parent(id).unwrap() as u32;
            let data = vec![b'y'; 3 * BLOCK];
            let _ = match op {
                0 => fs.write(id, 5, &data, BY),
                1 => fs.write(id, 1034 * BLOCK as u64, &data, BY),
                2 => fs.set_len(id, 100, BY),
                3 => fs.remove(id, BY),
                4 => fs.create(id, "new", 0o600, BY).map(|_| ()),
                _ => fs.wstat(id, &Stat { name: "renamed", ..Stat::unchanged() }, BY),
            };
            let mut now = image.clone();
            for (block, data) in core::mem::take(&mut tape.reel().log) {
                if (layout.table..layout.data).contains(&block) {
                    for i in 0..16 {
                        let at = i * 256..(i + 1) * 256;
                        let which = (block - layout.table) * 16 + i as u32;
                        let same = now[block as usize][at.clone()] == data[at.clone()];
                        let fresh = word(&now[block as usize][at], 12) == 0;
                        assert!(
                            same || fresh || which == *ino || which == dir,
                            "{what}: {op} on {path} changed inode {which}"
                        );
                    }
                } else if block >= layout.data {
                    let owner = raw.owner.get(&block);
                    assert!(
                        owner.is_none_or(|owner| owner == ino || *owner == dir),
                        "{what}: {op} on {path} wrote {block} of {owner:?}"
                    );
                    assert!(block < layout.blocks - 1);
                } else {
                    assert!(block >= 2, "{what}: {op} on {path} wrote {block}");
                }
                now[block as usize] = data;
            }
            let after = scan(&now).unwrap_or_else(|err| panic!("{what}: {op} on {path}: {err}"));
            for (other, (_, old)) in &raw.tree {
                if other != path && !other.starts_with(&format!("{path}/")) {
                    assert_eq!(&after.tree[other].1, old, "{what}: {op} on {path}: {other}");
                }
            }
        }
    }
}

fn poke(image: &Image, block: u32, at: usize, bytes: &[u8]) -> Image {
    let mut image = image.clone();
    image[block as usize][at..at + bytes.len()].copy_from_slice(bytes);
    image
}

/// Give the superblock in `block` the sum its bytes have.
fn seal(image: &mut Image, block: usize) {
    let sum = image[block][..36]
        .iter()
        .fold(0x811C_9DC5u32, |sum, &byte| (sum ^ byte as u32).wrapping_mul(0x0100_0193));
    image[block][36..40].copy_from_slice(&sum.to_le_bytes());
}

const WORDS: [u32; 14] =
    [0, 1, 2, 3, 4, 7, 8, 63, 64, COUNT - 1, COUNT, COUNT + 1, i32::MAX as u32, u32::MAX];

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn superblocks() {
    let (image, _) = sample();
    assert_eq!(exercise("as made", &image), Verdict::Clean);
    let last = COUNT as usize - 1;
    let mut seen = 0;
    for at in (0..40).step_by(if cfg!(miri) { 16 } else { 4 }) {
        for value in WORDS {
            if cfg!(miri) && value != 64 {
                continue;
            }
            let same = word(&image[1][..], at) == value;
            for sealed in [false, true] {
                let what = format!("superblock: {at} is {value:#x}, sealed {sealed}");
                let mut one = poke(&image, 1, at, &value.to_le_bytes());
                let mut copy = poke(&image, last as u32, at, &value.to_le_bytes());
                if sealed && at != 36 {
                    seal(&mut one, 1);
                    seal(&mut copy, last);
                }
                let mut both = one.clone();
                both[last] = copy[last].clone();
                let mended = if same { Verdict::Clean } else { Verdict::Repairable };
                assert_eq!(exercise(&(what.clone() + ", first"), &one), mended);
                assert_eq!(exercise(&(what.clone() + ", copy"), &copy), mended);
                let is_smaller = sealed && at == 16 && value == COUNT - 1;
                let neither = match (same, is_smaller) {
                    (true, _) => Verdict::Clean,
                    (_, true) => Verdict::Repairable,
                    _ => Verdict::NotOne,
                };
                assert_eq!(exercise(&(what + ", both"), &both), neither);
                seen += 3;
            }
        }
    }
    std::println!("{seen} superblocks");
    for count in [0, 1, 2, 7, 8, COUNT - 9, COUNT - 1, COUNT + 1, COUNT + 40] {
        let is_whole = count > COUNT;
        let count = count as usize;
        let mut cut = image.clone();
        cut.resize(count, Box::new([0; BLOCK]));
        let mut tape = Tape::new(cut);
        let mut memory = [0; 4096];
        assert!(check(&mut tape, &mut memory, |_| {}).is_err() || is_whole, "{count}");
        assert_eq!(Fs::mount(tape.clone()).is_ok(), is_whole, "{count}");
        assert!(repair(&mut tape, &mut memory, |_| {}).is_err() || is_whole, "{count}");
    }
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn inodes() {
    let (image, inos) = sample();
    let layout = Layout::new(COUNT).unwrap();
    let place = |ino: u32| (layout.table + ino / 16, (ino % 16) as usize * 256);
    let raw = scan(&image).unwrap();
    let block_of = |ino: u32| *raw.owner.iter().find(|(_, owner)| **owner == ino).unwrap().0;
    let mut tally = BTreeMap::new();
    let mut try_one = |what: String, image: &Image| {
        let verdict = exercise(&what, image);
        *tally.entry(format!("{verdict:?}")).or_insert(0) += 1;
        verdict
    };
    let mut values: Vec<u32> = WORDS.to_vec();
    values.extend([layout.data - 1, layout.data, layout.data + 1, COUNT - 2]);
    values.extend([block_of(inos["a"]), block_of(inos["p"]), block_of(inos["big"])]);
    values.extend([DMDIR | 0o755, DMDIR | DMAPPEND | 0o755, DMAPPEND, inos["p"], inos["p/q"]]);
    if cfg!(miri) {
        values = vec![64];
    }
    let mut paths: Vec<(&str, u32)> = inos.iter().map(|(p, &ino)| (p.as_str(), ino)).collect();
    paths.push(("/", 1));
    if std::env::var("HOSTILE").is_err() {
        paths.retain(|(path, _)| ["/", "p", "huge"].contains(path));
        values.retain(|value| ![2, 3, 4, 7, 8, 63, COUNT + 1].contains(value));
    }
    for (path, ino) in paths {
        let (block, at) = place(ino);
        for field in [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 64, 92, 120, 124, 164, 168, 172, 176]
            .into_iter()
            .step_by(if cfg!(miri) { 9 } else { 1 })
        {
            for &value in &values {
                let poked = poke(&image, block, at + field, &value.to_le_bytes());
                try_one(format!("inode of {path}: {field} is {value:#x}"), &poked);
            }
        }
        for len in [u64::MAX, u64::MAX - 4095, FILE_MAX, FILE_MAX + 1, FILE_MAX + 4096, 1 << 32] {
            let poked = poke(&image, block, at + 24, &len.to_le_bytes());
            let verdict = try_one(format!("inode of {path}: length {len:#x}"), &poked);
            assert!(len <= FILE_MAX || verdict == Verdict::Damaged, "{path} {len:#x}");
        }
    }
    let (block, at) = place(inos["huge"]);
    let outer = word(&image[block as usize][..], at + 172);
    let inner = word(&image[outer as usize][..], 0);
    let (block, at) = place(inos["big"]);
    let single = word(&image[block as usize][..], at + 168);
    for (what, block) in [("double", outer), ("inner", inner), ("single", single)] {
        for index in [0, 1, 3, 4, 1023].into_iter().take(if cfg!(miri) { 1 } else { 5 }) {
            for &value in values.iter().chain(&[outer, inner, single]) {
                let poked = poke(&image, block, 4 * index, &value.to_le_bytes());
                try_one(format!("{what} pointers: {index} is {value:#x}"), &poked);
            }
        }
    }
    std::println!("inodes and pointers: {tally:?}");
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn slots() {
    let (image, inos) = sample();
    let raw = scan(&image).unwrap();
    let mut tally = BTreeMap::new();
    for dir in if cfg!(miri) { &["p"][..] } else { &["p", ""] } {
        let ino = inos.get(*dir).copied().unwrap_or(1);
        let block = *raw.owner.iter().find(|(_, owner)| **owner == ino).unwrap().0;
        let mut try_one = |what: String, image: &Image| {
            let verdict = exercise(&format!("slot of {dir:?}: {what}"), image);
            *tally.entry(format!("{verdict:?}")).or_insert(0) += 1;
            verdict
        };
        let targets = [0, 1, ino, inos["a"], inos["e"], inos["p/q"], 14, 31, 32, u32::MAX];
        for slot in [0, 1, 2, 7] {
            for target in targets.into_iter().step_by(if cfg!(miri) { 5 } else { 1 }) {
                let poked = poke(&image, block, slot * 512, &target.to_le_bytes());
                let verdict = try_one(format!("{slot} has inode {target}"), &poked);
                let was = word(&image[block as usize][..], slot * 512);
                assert_eq!(verdict == Verdict::Clean, was == target, "{slot}: {target}");
            }
            if word(&image[block as usize][..], slot * 512) == 0 {
                continue;
            }
            let names: [&[u8]; 14] = [
                b"\x00",
                b"\x01/",
                b"\x01.",
                b"\x02..",
                b"\x01\x00",
                b"\x03a\x00b",
                b"\x03a/b",
                b"\x02\xff\xfe",
                b"\x02\xc3",
                b"\x01\n",
                b"\x01\x7f",
                b"\x01\x1b",
                b"\x02a\x00",
                b"\x01 ",
            ];
            for name in names.into_iter().step_by(if cfg!(miri) { 7 } else { 1 }) {
                let poked = poke(&image, block, slot * 512 + 4, name);
                let verdict = try_one(format!("{slot} is called {name:?}"), &poked);
                let is_good = &name[1..] == b" ";
                assert_eq!(verdict == Verdict::Clean, is_good, "{name:?}");
            }
            let mut long = vec![255];
            long.extend([b'n'; 255]);
            let poked = poke(&image, block, slot * 512 + 4, &long);
            assert_eq!(try_one(format!("{slot} is 255 long"), &poked), Verdict::Clean);
        }
        if ino != 1 {
            let tail = poke(&image, block, 7 * 512 + 264, &[0xFF; 248]);
            try_one("the rest of a slot".to_string(), &tail);
        }
    }
    std::println!("slots: {tally:?}");
}

fn fresh() -> Fs<Tape> {
    let mut tape = Tape::blank(256);
    format(&mut tape, BY).unwrap();
    Fs::mount(tape).unwrap()
}

/// The stat record of a file, as text and numbers.
fn stat(fs: &mut Fs<Tape>, id: Id) -> (String, u32, u32, u32, u64, [String; 3], ninep::Qid) {
    let mut buf = [0; 1000];
    let len = fs.stat(id, &mut buf).unwrap();
    let stat = Stat::decode(&buf[..len]).unwrap();
    (
        stat.name.to_string(),
        stat.mode,
        stat.atime,
        stat.mtime,
        stat.length,
        [stat.uid, stat.gid, stat.muid].map(str::to_string),
        stat.qid,
    )
}

#[test]
fn wstat_fields() {
    let mut fs = fresh();
    let id = fs.create(ROOT, "a", 0o640, BY).unwrap();
    fs.write(id, 0, b"some text", BY).unwrap();
    let later = By { uid: "rob", time: 99 };
    let was = stat(&mut fs, id);
    let none = Stat::unchanged;
    fs.wstat(id, &none(), later).unwrap();
    let still = stat(&mut fs, id);
    assert_eq!((&was.0, was.1, was.3, was.4), (&still.0, still.1, still.3, still.4));
    assert_eq!(was.5[..2], still.5[..2]);
    type Row = (&'static str, Stat<'static>, Result<(), &'static str>);
    let rows: [Row; 23] = [
        ("mode", Stat { mode: 0o600, ..none() }, Ok(())),
        ("append", Stat { mode: DMAPPEND | 0o600, ..none() }, Ok(())),
        ("back", Stat { mode: 0o600, ..none() }, Ok(())),
        ("to a directory", Stat { mode: DMDIR | 0o600, ..none() }, Err(ERR_BADMODE)),
        ("mtime", Stat { mtime: 5, ..none() }, Ok(())),
        ("mtime 0", Stat { mtime: 0, ..none() }, Ok(())),
        ("atime", Stat { atime: 5, ..none() }, Err(ERR_FIXED)),
        ("type", Stat { ty: 0, ..none() }, Err(ERR_FIXED)),
        ("dev", Stat { dev: 0, ..none() }, Err(ERR_FIXED)),
        ("length", Stat { length: 4, ..none() }, Ok(())),
        ("too long", Stat { length: FILE_MAX + 1, ..none() }, Err(ERR_FILEMAX)),
        ("longest", Stat { length: FILE_MAX, ..none() }, Ok(())),
        ("length 0", Stat { length: 0, ..none() }, Ok(())),
        ("uid", Stat { uid: "sys", ..none() }, Ok(())),
        ("gid", Stat { gid: "adm", ..none() }, Ok(())),
        ("muid", Stat { muid: "bwk", ..none() }, Ok(())),
        ("long uid", Stat { uid: "1234567890123456789012345678", ..none() }, Err(ERR_BADOWNER)),
        ("name", Stat { name: "b", ..none() }, Ok(())),
        ("same name", Stat { name: "b", ..none() }, Ok(())),
        ("dot", Stat { name: ".", ..none() }, Err(ERR_BADNAME)),
        ("dots", Stat { name: "..", ..none() }, Err(ERR_BADNAME)),
        ("slash", Stat { name: "x/y", ..none() }, Err(ERR_BADNAME)),
        ("nul", Stat { name: "x\0y", ..none() }, Err(ERR_BADNAME)),
    ];
    for (what, wanted, answer) in rows {
        let was = stat(&mut fs, id);
        assert_eq!(fs.wstat(id, &wanted, later), answer, "{what}");
        let now = stat(&mut fs, id);
        if answer.is_err() {
            assert_eq!(was, now, "{what}: refused, and yet");
            continue;
        }
        let or = |value: &str, old: &String| match value {
            "" => old.clone(),
            _ => value.to_string(),
        };
        assert_eq!(now.0, or(wanted.name, &was.0), "{what}");
        let mode = if wanted.mode == u32::MAX { was.1 } else { wanted.mode };
        assert_eq!(now.1, mode, "{what}");
        assert_eq!(now.6.ty, (mode >> 24) as u8, "{what}");
        assert_eq!(now.2, was.2, "{what}: atime");
        if wanted.mtime != u32::MAX {
            assert_eq!(now.3, wanted.mtime, "{what}");
        }
        let length = if wanted.length == u64::MAX { was.4 } else { wanted.length };
        assert_eq!(now.4, length, "{what}");
        assert_eq!(now.5[0], or(wanted.uid, &was.5[0]), "{what}");
        assert_eq!(now.5[1], or(wanted.gid, &was.5[1]), "{what}");
        let changed = now.6.version != was.6.version;
        assert!(changed || length == was.4, "{what}: qid version");
        assert_eq!(now.6.path, id, "{what}");
    }
}

#[test]
fn wstat_is_whole() {
    let mut fs = fresh();
    let a = fs.create(ROOT, "a", 0o644, BY).unwrap();
    let d = fs.create(ROOT, "d", DMDIR | 0o755, BY).unwrap();
    fs.write(a, 0, &[7; 5000], BY).unwrap();
    let both = Stat { length: 1, mode: 0, uid: "x", ..Stat::unchanged() };
    for (id, wanted, answer) in [
        (a, Stat { name: "d", ..both }, ERR_EXISTS),
        (a, Stat { name: "x/", ..both }, ERR_BADNAME),
        (a, Stat { name: "ok", muid: "a\nb", ..both }, ERR_BADOWNER),
        (d, Stat { name: "ok", length: 1, ..Stat::unchanged() }, ERR_ISDIR),
        (d, Stat { mode: 0o755, ..Stat::unchanged() }, ERR_BADMODE),
        (ROOT, Stat { name: "slash", ..Stat::unchanged() }, ERR_ROOT),
    ] {
        let was = stat(&mut fs, id);
        assert_eq!(fs.wstat(id, &wanted, BY), Err(answer), "{wanted:?}");
        assert_eq!(stat(&mut fs, id), was, "{wanted:?}");
    }
}

#[test]
fn names_refused() {
    let mut fs = fresh();
    let long = "n".repeat(255);
    let over = "n".repeat(256);
    for (name, answer) in [
        (".", Some(ERR_BADNAME)),
        ("..", Some(ERR_BADNAME)),
        ("", Some(ERR_BADNAME)),
        ("a/b", Some(ERR_BADNAME)),
        ("/", Some(ERR_BADNAME)),
        ("a\0", Some(ERR_BADNAME)),
        (&over, Some(ERR_BADNAME)),
        (&long, None),
        ("...", None),
        ("é ü", None),
        ("...", Some(ERR_EXISTS)),
    ] {
        assert_eq!(fs.create(ROOT, name, 0, BY).err(), answer, "{name:?}");
    }
    assert!(fs.walk(ROOT, &long).is_ok());
    assert_eq!(fs.walk(ROOT, &over), Err(ERR_NOENT));
    assert_eq!(fs.walk(ROOT, ".."), Ok(ROOT));
    assert_eq!(fs.remove(ROOT, BY), Err(ERR_ROOT));
    let d = fs.create(ROOT, "d", DMDIR | 0o700, BY).unwrap();
    let e = fs.create(d, "e", DMEXCL | DMTMP | 0o600, BY).unwrap();
    assert_eq!(fs.walk(d, ".."), Ok(ROOT));
    assert_eq!(fs.remove(d, BY), Err(ERR_NOTEMPTY));
    assert_eq!(fs.create(e, "x", 0, BY), Err(ERR_NOTDIR));
    assert_eq!((fs.walk(e, ".."), fs.walk(e, "x")), (Err(ERR_NOTDIR), Err(ERR_NOTDIR)));
    assert_eq!(fs.write(d, 0, b"x", BY), Err(ERR_ISDIR));
    fs.remove(e, BY).unwrap();
    assert_eq!(fs.walk(d, "e"), Err(ERR_NOENT));
    assert_eq!(fs.stat(e, &mut [0; 500]), Err(ERR_GONE));
    fs.open(d).unwrap();
    fs.remove(d, BY).unwrap();
    assert!(fs.create(d, "x", 0, BY).is_err());
    assert_eq!(fs.walk(d, ".."), Err(ERR_GONE));
    fs.close(d).unwrap();
}

#[test]
fn directory_reads() {
    let mut fs = fresh();
    let d = fs.create(ROOT, "d", DMDIR | 0o755, BY).unwrap();
    let mut ids = Vec::new();
    for i in 0..40 {
        ids.push(fs.create(d, &format!("{i:0>width$}", width = i + 2), 0, BY).unwrap());
    }
    assert_eq!(stat(&mut fs, d).4, 0);
    let one = fs.stat(ids[39], &mut [0; 1000]).unwrap();
    for size in [one, one + 1, 2 * one - 1, 1000, 8192] {
        let (mut from, mut seen) = (0, Vec::new());
        loop {
            let mut buf = vec![0; size];
            let (n, next) = fs.read_dir(d, from, &mut buf).unwrap();
            if n == 0 {
                break;
            }
            let mut at = 0;
            while at < n {
                let len = record_len(&buf[at..]).unwrap();
                assert!(at + len <= n, "a record is split");
                seen.push(Stat::decode(&buf[at..at + len]).unwrap().qid.path);
                at += len;
            }
            from = next;
        }
        assert_eq!(seen, ids, "{size}");
    }
    for size in [0, 1, 49] {
        assert_eq!(fs.read_dir(d, 0, &mut vec![0; size]), Err(ERR_COUNT), "{size}");
    }
    for from in [u32::MAX, u32::MAX - 1, 46, 1000] {
        assert_eq!(fs.read_dir(d, from, &mut [0; 1000]).unwrap().0, 0, "{from}");
    }
    assert_eq!(fs.read(d, 0, &mut [0; 10]), Err(ERR_ISDIR));
    assert!(fs.read_dir(ids[0], 0, &mut [0; 1000]).is_err());
}

#[test]
fn versions() {
    let mut fs = fresh();
    let d = fs.create(ROOT, "d", DMDIR | 0o755, BY).unwrap();
    let mut last = BTreeMap::new();
    let mut moved = |fs: &mut Fs<Tape>, id: Id| {
        let now = fs.qid(id).unwrap().version;
        last.insert(id, now) != Some(now)
    };
    moved(&mut fs, d);
    let a = fs.create(d, "a", 0o644, BY).unwrap();
    assert!(moved(&mut fs, d), "create");
    moved(&mut fs, a);
    fs.write(a, 0, b"text", BY).unwrap();
    assert!(moved(&mut fs, a), "write");
    assert!(!moved(&mut fs, d), "a write in a file of it");
    fs.write(a, 0, b"text", BY).unwrap();
    assert!(moved(&mut fs, a), "write again");
    fs.set_len(a, 1, BY).unwrap();
    assert!(moved(&mut fs, a), "truncate");
    let _ = fs.read(a, 0, &mut [0; 4]).unwrap();
    assert!(!moved(&mut fs, a), "read");
    let name = Stat { name: "b", ..Stat::unchanged() };
    fs.wstat(a, &name, BY).unwrap();
    assert!(moved(&mut fs, a) && moved(&mut fs, d), "rename");
    fs.remove(a, BY).unwrap();
    assert!(moved(&mut fs, d), "remove");
    assert_eq!(fs.qid(d).unwrap().ty, QTDIR);
    let log = fs.create(d, "log", DMAPPEND | 0o600, BY).unwrap();
    assert_eq!(fs.qid(log).unwrap().ty, QTAPPEND);
    for text in [b"one ", b"two "] {
        fs.write(log, 0, text, BY).unwrap();
    }
    fs.write(log, u64::MAX, b"end", BY).unwrap();
    let mut buf = [0; 20];
    let n = fs.read(log, 0, &mut buf).unwrap();
    assert_eq!(&buf[..n], b"one two end");
}

#[test]
fn removed_and_open() {
    let mut fs = fresh();
    let _keep = fs.create(ROOT, "keep", 0, BY).unwrap();
    let free = fs.free_blocks();
    let a = fs.create(ROOT, "a", 0o644, BY).unwrap();
    fs.write(a, 0, &[9; 14 * BLOCK], BY).unwrap();
    fs.open(a).unwrap();
    fs.open(a).unwrap();
    fs.remove(a, BY).unwrap();
    assert_eq!(fs.walk(ROOT, "a"), Err(ERR_NOENT));
    assert!(fs.remove(a, BY).is_err());
    let b = fs.create(ROOT, "a", 0o644, BY).unwrap();
    assert_ne!(a as u32, b as u32);
    fs.write(b, 0, &[8; 3 * BLOCK], BY).unwrap();
    fs.close(a).unwrap();
    let mut buf = [0; BLOCK];
    assert_eq!(fs.read(a, 13 * BLOCK as u64, &mut buf), Ok(BLOCK));
    assert_eq!(buf, [9; BLOCK]);
    assert_eq!(stat(&mut fs, a).0, "");
    fs.write(a, 0, &[7; 10], BY).unwrap();
    fs.close(a).unwrap();
    assert_eq!(fs.free_blocks(), free - 3);
    assert_eq!(fs.read(a, 0, &mut buf), Err(ERR_GONE));
    assert_eq!(fs.close(a), Ok(()));
    assert_eq!(fs.open(a), Err(ERR_GONE));
    fs.remove(b, BY).unwrap();
    let ids: Vec<Id> = (0..60).map(|i| fs.create(ROOT, &format!("f{i}"), 0, BY).unwrap()).collect();
    for turn in 0..10 {
        for &id in &ids {
            fs.open(id).unwrap();
            fs.open(id).unwrap();
            if turn % 2 == 0 {
                fs.close(id).unwrap();
                fs.close(id).unwrap();
            }
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn many_open() {
    let mut tape = Tape::blank(4 * 400);
    format(&mut tape, BY).unwrap();
    let mut fs = Fs::mount(tape).unwrap();
    let ids: Vec<Id> =
        (0..NOPEN + 1).map(|i| fs.create(ROOT, &format!("f{i}"), 0, BY).unwrap()).collect();
    let turns = if cfg!(miri) { 1 } else { 5 };
    for turn in 0..turns {
        for &id in &ids[..NOPEN] {
            fs.open(id).unwrap();
        }
        assert_eq!(fs.open(ids[NOPEN]), Err(ERR_TOOMANY));
        fs.open(ids[3]).unwrap();
        fs.close(ids[3]).unwrap();
        fs.close(ids[turn]).unwrap();
        fs.open(ids[NOPEN]).unwrap();
        fs.close(ids[NOPEN]).unwrap();
        fs.open(ids[turn]).unwrap();
        for &id in &ids[..NOPEN] {
            fs.close(id).unwrap();
        }
    }
}
