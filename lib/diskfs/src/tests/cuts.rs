//! A second look at the crash rules, from the crate's documentation alone: the disk is
//! read here by code of its own, and what must be on it is kept in a map of paths.

extern crate std;

use std::boxed::Box;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::format;
use std::rc::Rc;
use std::string::{String, ToString};
use std::vec;
use std::vec::Vec;

use ninep::{DMDIR, Stat};

use super::{Random, steps};
use crate::*;

pub(super) const BY: By<'static> = By { uid: "ken", time: 77 };

/// The most reads a device allows before it takes the caller to be in a loop.
const READS: usize = 40_000_000;

/// The most bytes of a file that are looked at, and how many of a longer one.
const MOST: u64 = 9 << 20;
const FEW: u64 = 1 << 16;

/// Every how many cuts are judged.
const CUTS: usize = if cfg!(miri) { 40 } else { 1 };

/// Blocks in memory that remember each write, and panic at a block that is not there.
#[derive(Clone)]
pub(super) struct Tape(Rc<RefCell<Reel>>);

pub(super) struct Reel {
    pub blocks: Vec<Box<Block>>,
    pub log: Vec<(u32, Box<Block>)>,
    pub reads: usize,
    pub flushes: usize,
    /// How many writes are done before all fail.
    pub left: usize,
    /// The one read that fails, counted from 1.
    pub bad_read: usize,
    /// Whether all reads after that one fail too.
    pub is_bad_after: bool,
}

impl Tape {
    pub fn new(blocks: Vec<Box<Block>>) -> Tape {
        Tape(Rc::new(RefCell::new(Reel {
            blocks,
            log: Vec::new(),
            reads: 0,
            flushes: 0,
            left: usize::MAX,
            bad_read: 0,
            is_bad_after: false,
        })))
    }

    pub fn blank(count: u32) -> Tape {
        Tape::new(vec![Box::new([0; BLOCK]); count as usize])
    }

    pub fn reel(&self) -> std::cell::RefMut<'_, Reel> {
        self.0.borrow_mut()
    }

    pub fn image(&self) -> Vec<Box<Block>> {
        self.reel().blocks.clone()
    }
}

impl Device for Tape {
    fn count(&self) -> u32 {
        self.reel().blocks.len() as u32
    }

    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        let mut reel = self.reel();
        reel.reads += 1;
        assert!(reel.reads < READS, "reads without end");
        if reel.reads == reel.bad_read || reel.is_bad_after && reel.reads > reel.bad_read {
            return Err("no such luck");
        }
        data.copy_from_slice(&reel.blocks[block as usize][..]);
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        let mut reel = self.reel();
        if reel.left == 0 {
            return Err("no more writes");
        }
        reel.left -= 1;
        reel.blocks[block as usize].copy_from_slice(data);
        reel.log.push((block, Box::new(*data)));
        Ok(())
    }

    fn flush(&mut self) -> Result<(), &'static str> {
        self.reel().flushes += 1;
        Ok(())
    }
}

pub(super) fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

/// What the raw blocks of a disk say, by the tables in the crate's documentation.
#[derive(Default)]
pub(super) struct Scan {
    pub tree: BTreeMap<String, (u32, Option<Vec<u8>>)>,
    pub owner: BTreeMap<u32, u32>,
    pub lost: usize,
    pub leaked: usize,
    pub past: usize,
}

/// Read a disk without the crate's help, or say which rule it breaks.
pub(super) fn scan(image: &[Box<Block>]) -> Result<Scan, String> {
    let sup = &image[1];
    let (blocks, inodes) = (word(&sup[..], 16), word(&sup[..], 20));
    let (bitmap, table, data) = (word(&sup[..], 24), word(&sup[..], 28), word(&sup[..], 32));
    let marked = |b: u32| {
        let (block, bit) = (bitmap + b / 32768, b % 32768);
        image[block as usize][bit as usize / 8] >> (bit % 8) & 1 == 1
    };
    let inode = |ino: u32| {
        let at = (ino % 16) as usize * 256;
        &image[(table + ino / 16) as usize][at..at + 256]
    };
    let used = |ino: u32| ino != 0 && ino < inodes && word(inode(ino), 12) == 1;
    let mut out = Scan::default();
    let mut maps: BTreeMap<u32, BTreeMap<u32, u32>> = BTreeMap::new();
    for ino in (1..inodes).filter(|&ino| used(ino)) {
        let raw = inode(ino);
        let len = u64::from_le_bytes(raw[24..32].try_into().unwrap());
        let mut todo = Vec::new();
        for i in 0..14u32 {
            let (base, depth) = match i {
                12 => (12, 1),
                13 => (12 + 1024, 2),
                _ => (i, 0),
            };
            todo.push((word(raw, 120 + 4 * i as usize), base, depth));
        }
        let map = maps.entry(ino).or_default();
        while let Some((block, base, depth)) = todo.pop() {
            if block == 0 {
                continue;
            }
            if block < data || block >= blocks - 1 {
                return Err(format!("inode {ino} has block {block}"));
            }
            if let Some(other) = out.owner.insert(block, ino) {
                return Err(format!("block {block} is in {other} and in {ino}"));
            }
            if !marked(block) {
                return Err(format!("block {block} of {ino} is marked free"));
            }
            if base as u64 * BLOCK as u64 >= len {
                out.past += 1;
            }
            if depth == 0 {
                map.insert(base, block);
                continue;
            }
            let step = if depth == 2 { 1024 } else { 1 };
            for i in 0..1024 {
                let next = word(&image[block as usize][..], 4 * i as usize);
                todo.push((next, base + i * step, depth - 1));
            }
        }
    }
    for b in 0..blocks {
        let ours = b < data || b == blocks - 1;
        if ours && !marked(b) {
            return Err(format!("block {b} is marked free"));
        }
        if !ours && marked(b) && !out.owner.contains_key(&b) {
            out.leaked += 1;
        }
    }
    let mut seen = BTreeSet::from([1]);
    let mut todo = vec![(String::new(), 1u32)];
    while let Some((path, dir)) = todo.pop() {
        let len = word(inode(dir), 24);
        for index in 0..len / BLOCK as u32 {
            let Some(&block) = maps[&dir].get(&index) else {
                continue;
            };
            for slot in 0..8 {
                let raw = &image[block as usize][slot * 512..(slot + 1) * 512];
                let ino = word(raw, 0);
                if ino == 0 {
                    continue;
                }
                let name = str::from_utf8(&raw[5..5 + raw[4] as usize]).unwrap();
                if !used(ino) || word(inode(ino), 32) != dir || !seen.insert(ino) {
                    return Err(format!("{path:?} has {name:?}, inode {ino}"));
                }
                let full =
                    if path.is_empty() { name.to_string() } else { format!("{path}/{name}") };
                let bytes = if word(inode(ino), 0) & DMDIR != 0 {
                    todo.push((full.clone(), ino));
                    None
                } else {
                    let len = u64::from_le_bytes(inode(ino)[24..32].try_into().unwrap());
                    let len = if len > MOST { FEW } else { len } as usize;
                    let mut bytes = vec![0; len];
                    for (&index, &block) in &maps[&ino] {
                        let at = index as usize * BLOCK;
                        if at < len {
                            let n = BLOCK.min(len - at);
                            bytes[at..at + n].copy_from_slice(&image[block as usize][..n]);
                        }
                    }
                    Some(bytes)
                };
                if out.tree.insert(full.clone(), (ino, bytes)).is_some() {
                    return Err(format!("two files are {full:?}"));
                }
            }
        }
    }
    out.lost = (1..inodes).filter(|&i| used(i) && !seen.contains(&i)).count();
    Ok(out)
}

/// A file that must be on the disk: a number no other file ever had, and its bytes.
#[derive(Clone, PartialEq)]
struct Node {
    id: usize,
    bytes: Option<Vec<u8>>,
}

type Tree = BTreeMap<String, Node>;

#[derive(Clone, Debug)]
pub(super) enum Op {
    Mkdir(String),
    Create(String),
    Write(String, usize, usize),
    Len(String, usize),
    Remove(String),
    Rename(String, String),
    Both(String, usize, String),
    Open(String),
    WriteOpen(usize, usize),
    Close,
}

/// The byte at `at` of the file `id`: which file at even places, which write at odd.
fn pattern(id: usize, turn: usize, at: usize) -> u8 {
    if at.is_multiple_of(2) { (id % 251 + 1) as u8 } else { (turn % 251 + 1) as u8 }
}

fn split(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap_or(("", path))
}

pub(super) fn find(fs: &mut Fs<Tape>, path: &str) -> Result<Id, &'static str> {
    path.split('/').filter(|name| !name.is_empty()).try_fold(ROOT, |dir, name| fs.walk(dir, name))
}

fn renamed(tree: &Tree, from: &str, to: &str) -> Tree {
    let inside = format!("{from}/");
    tree.iter()
        .map(|(path, node)| {
            let path = if path == from {
                to.to_string()
            } else if let Some(rest) = path.strip_prefix(&inside) {
                format!("{to}/{rest}")
            } else {
                path.clone()
            };
            (path, node.clone())
        })
        .collect()
}

/// A run of operations on a disk and on the map.
struct Run {
    fs: Fs<Tape>,
    tape: Tape,
    tree: Tree,
    ids: usize,
    turn: usize,
    given: BTreeSet<Id>,
    open: Option<(Id, usize)>,
}

impl Run {
    fn new(count: u32) -> Run {
        let mut tape = Tape::blank(count);
        format(&mut tape, BY).unwrap();
        tape.reel().log.clear();
        Run {
            fs: Fs::mount(tape.clone()).unwrap(),
            tape,
            tree: Tree::new(),
            ids: 0,
            turn: 0,
            given: BTreeSet::from([ROOT]),
            open: None,
        }
    }

    fn put(bytes: &mut Vec<u8>, id: usize, turn: usize, at: usize, len: usize) -> Vec<u8> {
        let data: Vec<u8> = (at..at + len).map(|i| pattern(id, turn, i)).collect();
        if bytes.len() < at + len {
            bytes.resize(at + len, 0);
        }
        bytes[at..at + len].copy_from_slice(&data);
        data
    }

    /// Do `op` on the disk, and on the map when the disk did it.
    fn step(&mut self, op: &Op) -> Result<(), &'static str> {
        self.turn += 1;
        let mut tree = self.tree.clone();
        let fs = &mut self.fs;
        match op {
            Op::Mkdir(path) | Op::Create(path) => {
                let is_dir = matches!(op, Op::Mkdir(_));
                let (dir, name) = split(path);
                let dir = find(fs, dir)?;
                let mode = if is_dir { DMDIR | 0o755 } else { 0o644 };
                let id = fs.create(dir, name, mode, BY)?;
                assert!(self.given.insert(id), "the path {id:x} is given again");
                self.ids += 1;
                let bytes = (!is_dir).then(Vec::new);
                tree.insert(path.clone(), Node { id: self.ids, bytes });
            }
            Op::Write(path, at, len) => {
                let id = find(fs, path)?;
                let node = tree.get_mut(path).unwrap();
                let bytes = node.bytes.as_mut().unwrap();
                let data = Run::put(bytes, node.id, self.turn, *at, *len);
                fs.write(id, *at as u64, &data, BY)?;
            }
            Op::Len(path, len) => {
                let id = find(fs, path)?;
                fs.set_len(id, *len as u64, BY)?;
                let bytes = tree.get_mut(path).unwrap().bytes.as_mut();
                bytes.unwrap().resize(*len, 0);
            }
            Op::Remove(path) => {
                let id = find(fs, path)?;
                fs.remove(id, BY)?;
                tree.remove(path);
            }
            Op::Rename(path, name) => {
                let id = find(fs, path)?;
                let wanted = Stat { name, ..Stat::unchanged() };
                fs.wstat(id, &wanted, BY)?;
                let to = path[..path.len() - split(path).1.len()].to_string() + name;
                tree = renamed(&tree, path, &to);
            }
            Op::Both(path, len, name) => {
                let id = find(fs, path)?;
                let wanted = Stat { name, length: *len as u64, ..Stat::unchanged() };
                fs.wstat(id, &wanted, BY)?;
                let bytes = tree.get_mut(path).unwrap().bytes.as_mut();
                bytes.unwrap().resize(*len, 0);
                let to = path[..path.len() - split(path).1.len()].to_string() + name;
                tree = renamed(&tree, path, &to);
            }
            Op::Open(path) => {
                let id = find(fs, path)?;
                fs.open(id)?;
                self.open = Some((id, tree[path].id));
            }
            Op::WriteOpen(at, len) => {
                let (id, tag) = self.open.unwrap();
                let data = Run::put(&mut Vec::new(), tag, self.turn, *at, *len);
                fs.write(id, *at as u64, &data, BY)?;
                if let Some(node) = tree.values_mut().find(|node| node.id == tag) {
                    Run::put(node.bytes.as_mut().unwrap(), tag, self.turn, *at, *len);
                }
            }
            Op::Close => {
                let (id, _) = self.open.take().unwrap();
                fs.close(id)?;
            }
        }
        self.tree = tree;
        Ok(())
    }
}

/// Fail unless what is on the disk is the tree `before` a change or the one `after` it,
/// or, in the file that changed, what the documentation allows of both.
fn compare(found: &Scan, before: &Tree, after: &Tree) -> Result<(), String> {
    let same = |tree: &Tree| found.tree.keys().eq(tree.keys());
    let base = match (same(before), same(after)) {
        (_, true) => after,
        (true, _) => before,
        _ => return Err(format!("the paths are {:?}", found.tree.keys())),
    };
    for (path, (_, bytes)) in &found.tree {
        let node = &base[path];
        let of = |tree: &Tree| {
            let node = tree.values().find(|other| other.id == node.id);
            node.map(|node| node.bytes.clone())
        };
        let (old, new) = (of(before), of(after));
        let (Some(old), Some(new)) = (old.clone().or(new.clone()), new.or(old)) else {
            unreachable!();
        };
        if *bytes == old || *bytes == new {
            continue;
        }
        let (Some(bytes), Some(old), Some(new)) = (bytes, old, new) else {
            return Err(format!("{path} changed its kind"));
        };
        if bytes.len() != old.len() || new.len() < old.len() {
            return Err(format!(
                "{path} has {} bytes, not whole, of {} and then {}",
                bytes.len(),
                old.len(),
                new.len()
            ));
        }
        for (i, sector) in bytes.chunks(SECTOR).enumerate() {
            let at = i * SECTOR..i * SECTOR + sector.len();
            if *sector != old[at.clone()] && *sector != new[at] {
                return Err(format!("{path}: sector {i} is neither old nor new"));
            }
        }
    }
    Ok(())
}

fn scratch(tape: &mut Tape) -> Vec<u8> {
    vec![0xA5; scratch_len(tape).unwrap()]
}

/// What the checker finds, which must be only what the documentation says of a crash.
fn crash_findings(tape: &mut Tape) -> Result<Summary, String> {
    let mut bad = None;
    let mut memory = scratch(tape);
    let summary = check(tape, &mut memory, |finding| {
        if !matches!(
            finding,
            Finding::UnusedBlock { .. } | Finding::LostFile { .. } | Finding::PastEnd { .. }
        ) {
            bad = Some(finding);
        }
    })
    .map_err(|err| format!("check: {err}"))?;
    match bad {
        Some(finding) => Err(format!("found {finding:?}")),
        None => Ok(summary),
    }
}

/// The writes `log` to `image` with the steps of each.
fn in_steps(image: &[Box<Block>], log: Vec<(u32, Box<Block>)>) -> Vec<(u32, Box<Block>)> {
    let mut now = BTreeMap::new();
    let mut all = Vec::new();
    let mut random = Random::new(log.len() as u64);
    for (at, data) in log {
        let old = now.get(&at).unwrap_or(&image[at as usize]);
        let steps = steps(old, &data, &mut random);
        all.extend(steps.into_iter().map(|step| (at, Box::new(step))));
        now.insert(at, data);
    }
    all
}

/// How much of what a crash can leave has been seen.
#[derive(Default, Debug)]
pub(super) struct Tally {
    cuts: usize,
    repair_cuts: usize,
    lost: usize,
    leaked: usize,
    past: usize,
    unrepaired_own: usize,
}

/// The rules for a disk as it was left by a cut, and for each cut of its repair.
fn judge(
    image: Vec<Box<Block>>,
    before: &Tree,
    after: &Tree,
    given: &BTreeSet<Id>,
    tally: &mut Tally,
) -> Result<(), String> {
    tally.cuts += 1;
    let raw = scan(&image)?;
    compare(&raw, before, after)?;
    tally.lost += raw.lost;
    tally.leaked += raw.leaked;
    tally.past += raw.past;
    let mut tape = Tape::new(image.clone());
    let summary = crash_findings(&mut tape)?;
    let clean = raw.lost + raw.leaked + raw.past == 0;
    if clean != (summary.repairable == 0) {
        return Err(format!(
            "{summary:?}, but {} lost, {} leaked, {} past",
            raw.lost, raw.leaked, raw.past
        ));
    }
    if !tape.reel().log.is_empty() {
        return Err("a check wrote".to_string());
    }
    let ids = before.len() + after.len();
    grown(&image, before, after, ids, false, tally).map_err(|err| format!("unrepaired: {err}"))?;
    let mut memory = scratch(&mut tape);
    repair(&mut tape, &mut memory, |_| {}).map_err(|err| format!("repair: {err}"))?;
    let writes = in_steps(&image, core::mem::take(&mut tape.reel().log));
    let mut partial = image;
    for (block, data) in &writes {
        settle(&partial, before, after)?;
        tally.repair_cuts += 1;
        partial[*block as usize] = data.clone();
    }
    let done = tape.image();
    let raw = scan(&done)?;
    if raw.lost + raw.leaked + raw.past != 0 {
        return Err("a repair left something".to_string());
    }
    compare(&raw, before, after)?;
    grown(&done, before, after, ids, true, tally)?;
    let mut fs = Fs::mount(tape)?;
    match fs.create(ROOT, "another", 0o600, BY) {
        Ok(id) if given.contains(&id) => Err(format!("the path {id:x} is given again")),
        Ok(_) | Err(ERR_FULL) => Ok(()),
        Err(err) => Err(format!("create: {err}")),
    }
}

/// Check and repair a disk whose repair was cut.
fn settle(image: &[Box<Block>], before: &Tree, after: &Tree) -> Result<(), String> {
    compare(&scan(image)?, before, after)?;
    let mut tape = Tape::new(image.to_vec());
    crash_findings(&mut tape)?;
    let mut memory = scratch(&mut tape);
    repair(&mut tape, &mut memory, |_| {}).map_err(|err| format!("repair again: {err}"))?;
    let summary = crash_findings(&mut tape)?;
    if summary.repairable + summary.damage != 0 {
        return Err(format!("after a second repair: {summary:?}"));
    }
    compare(&scan(&tape.image())?, before, after)
}

/// Make each file longer and look at every byte of it: no other file's may be there,
/// and after a repair none of its own past what it had.  Then use up the disk and look
/// again.
fn grown(
    image: &[Box<Block>],
    before: &Tree,
    after: &Tree,
    ids: usize,
    repaired: bool,
    tally: &mut Tally,
) -> Result<(), String> {
    let tape = Tape::new(image.to_vec());
    let raw = scan(image)?;
    let mut fs = Fs::mount(tape.clone())?;
    let node = |path: &String| after.get(path).or(before.get(path)).unwrap();
    let mut buf = vec![0; 2 * BLOCK + 100];
    let mut look = |fs: &mut Fs<Tape>, tally: &mut Tally| -> Result<(), String> {
        for (path, (_, bytes)) in &raw.tree {
            let Some(bytes) = bytes else {
                continue;
            };
            let id = find(fs, path)?;
            let (mut at, tag) = (0, (node(path).id % 251 + 1) as u8);
            loop {
                let n = fs.read(id, at as u64, &mut buf)?;
                if n == 0 {
                    break;
                }
                let kept = bytes.len().saturating_sub(at).min(n);
                if buf[..kept] != bytes[at.min(bytes.len())..][..kept] {
                    return Err(format!("{path} reads otherwise at {at}"));
                }
                for (i, &byte) in buf[..n].iter().enumerate().skip(kept) {
                    if byte == 0 {
                        continue;
                    }
                    if repaired {
                        return Err(format!("{path} has {byte} at {} past its end", at + i));
                    }
                    if (at + i).is_multiple_of(2) && byte != tag {
                        return Err(format!("{path} has {byte} of another at {}", at + i));
                    }
                    tally.unrepaired_own += 1;
                }
                at += n;
            }
        }
        Ok(())
    };
    look(&mut fs, tally)?;
    for (path, (_, bytes)) in &raw.tree {
        if let Some(bytes) = bytes {
            let sizes = [before.get(path), after.get(path)];
            let most = sizes.iter().flatten().filter_map(|n| n.bytes.as_ref());
            let most = most.map(Vec::len).max().unwrap_or(0).max(bytes.len());
            let id = find(&mut fs, path)?;
            fs.set_len(id, (most + BLOCK + 9) as u64, BY)
                .map_err(|err| format!("grow {path}: {err}"))?;
        }
    }
    look(&mut fs, tally)?;
    let fill = vec![253; 5 * BLOCK];
    if let Ok(id) = fs.create(ROOT, "fill", 0o600, BY) {
        for i in 0..(ids as u64 + 8) {
            if fs.write(id, i * fill.len() as u64, &fill, BY).is_err() {
                break;
            }
        }
    }
    look(&mut fs, tally)?;
    scan(&tape.image()).map(|_| ())
}

/// Do `ops`, and judge the disk at every cut of all from the one numbered `from` on.
/// Each may only fail for want of room, and `full` says how many must.
pub(super) fn enumerate(name: &str, count: u32, from: usize, full: usize, ops: &[Op]) -> Tally {
    let mut run = Run::new(count);
    let mut tally = Tally::default();
    let mut failed = 0;
    for (i, op) in ops.iter().enumerate() {
        let mut image = run.tape.image();
        let before = run.tree.clone();
        let given = run.given.clone();
        run.tape.reel().log.clear();
        match run.step(op) {
            Ok(()) => (),
            Err(ERR_FULL) => failed += 1,
            Err(err) => panic!("{name}: {i}: {op:?}: {err}"),
        }
        if i < from {
            continue;
        }
        let writes = in_steps(&image, core::mem::take(&mut run.tape.reel().log));
        for (cut, (block, data)) in writes.iter().enumerate() {
            if (i + cut).is_multiple_of(CUTS) {
                judge(image.clone(), &before, &run.tree, &given, &mut tally).unwrap_or_else(
                    |err| panic!("{name}: {i}: {op:?}: cut at {cut} of {}: {err}", writes.len()),
                );
            }
            image[*block as usize] = data.clone();
        }
        compare(&scan(&image).unwrap(), &run.tree, &run.tree)
            .unwrap_or_else(|err| panic!("{name}: {i}: {op:?}: done: {err}"));
    }
    let given = run.given.clone();
    let image = run.tape.image();
    judge(image, &run.tree, &run.tree, &given, &mut tally)
        .unwrap_or_else(|err| panic!("{name}: at the end: {err}"));
    std::println!("{name}: {tally:?}");
    assert_eq!(failed, full, "{name}: operations that found the disk full");
    tally
}

fn s(text: &str) -> String {
    text.to_string()
}

const B: usize = BLOCK;
/// The first block behind the single indirect one, and behind the double.
const ONE: usize = 12;
const TWO: usize = 12 + 1024;

#[test]
fn holes() {
    let a = || s("a");
    enumerate(
        "a write that spans a hole",
        64,
        0,
        0,
        &[
            Op::Create(a()),
            Op::Write(a(), 100, B),
            Op::Write(a(), 5 * B + 7, 10),
            Op::Write(a(), B - 3, 5 * B),
            Op::Create(s("b")),
            Op::Write(s("b"), 0, 3 * B),
            Op::Write(a(), 13 * B, 2 * B + 1),
            Op::Write(a(), 11 * B + 5, 3 * B),
        ],
    );
    if cfg!(miri) {
        return;
    }
    let mut ops = vec![
        Op::Create(a()),
        Op::Write(a(), (TWO + 1025) * B + 11, 20),
        Op::Create(s("b")),
        Op::Write(s("b"), 0, B),
    ];
    for at in [TWO + 1024, TWO + 1023, TWO, TWO - 1, ONE + 1, ONE, ONE - 1, 0] {
        ops.push(Op::Write(a(), at * B + 17, B + 5));
    }
    enumerate("holes filled backwards", 96, 0, 0, &ops);
}

/// Each block that is taken had bytes of a removed file, which are no pointers.
#[test]
fn holes_on_a_used_disk() {
    let a = || s("a");
    let mut ops = vec![
        Op::Create(s("old")),
        Op::Write(s("old"), 0, 56 * B),
        Op::Remove(s("old")),
        Op::Create(a()),
        Op::Write(a(), (TWO + 1100) * B, 9),
    ];
    for at in [TWO + 1024, TWO + 5, ONE + 7, 3, TWO + 1030, TWO + 1023] {
        ops.push(Op::Write(a(), at * B + 1, B));
    }
    if cfg!(miri) {
        return;
    }
    enumerate("holes on a used disk", 64, 0, 0, &ops);
}

#[test]
fn lengths() {
    let a = || s("a");
    enumerate(
        "cut in the middle of a block and extend",
        64,
        0,
        0,
        &[
            Op::Create(a()),
            Op::Write(a(), 0, 4 * B),
            Op::Len(a(), B + 100),
            Op::Len(a(), 3 * B),
            Op::Write(a(), 2 * B + 5, 9),
            Op::Len(a(), 2 * B + 7),
            Op::Write(a(), 2 * B + 50, B),
            Op::Len(a(), 1),
            Op::Write(a(), 4 * B, 1),
            Op::Len(a(), 0),
            Op::Len(a(), 2 * B),
        ],
    );
    if cfg!(miri) {
        return;
    }
    let ops = [
        Op::Create(a()),
        Op::Write(a(), (ONE - 1) * B, 3 * B),
        Op::Write(a(), (TWO - 2) * B, 5 * B),
        Op::Write(a(), (TWO + 1023) * B, 2 * B),
        Op::Create(s("b")),
        Op::Write(s("b"), 0, 2 * B),
        Op::Len(a(), (TWO + 1024) * B),
        Op::Len(a(), (TWO + 1) * B + 5),
        Op::Len(a(), TWO * B),
        Op::Write(a(), (TWO - 1) * B + 9, 2 * B),
        Op::Len(a(), (TWO - 1) * B + 77),
        Op::Len(a(), (TWO + 2) * B),
        Op::Len(a(), (ONE + 1) * B),
        Op::Len(a(), ONE * B),
        Op::Write(a(), ONE * B, B),
        Op::Write(a(), TWO * B, B),
        Op::Remove(a()),
    ];
    enumerate("across the indirect blocks", 96, 0, 0, &ops);
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn blocks_that_move() {
    let mut ops = Vec::new();
    for turn in 0..if cfg!(miri) { 1 } else { 3 } {
        for (i, name) in ["a", "b", "c"].iter().enumerate() {
            ops.push(Op::Create(s(name)));
            ops.push(Op::Write(s(name), 0, (14 + i) * B - 9));
        }
        ops.push(Op::Remove(s("b")));
        ops.push(Op::Create(s("d")));
        ops.push(Op::Write(s("d"), B * turn, 14 * B));
        ops.push(Op::Remove(s("a")));
        ops.push(Op::Write(s("d"), 14 * B, 9 * B));
        ops.push(Op::Remove(s("d")));
        ops.push(Op::Create(s("e")));
        ops.push(Op::Write(s("e"), 3, 17 * B));
        ops.push(Op::Remove(s("c")));
        ops.push(Op::Remove(s("e")));
    }
    enumerate("blocks of a removed file", 64, 0, 0, &ops);
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn full_disk() {
    let mut ops = vec![Op::Create(s("fat")), Op::Write(s("fat"), 0, 12 * B)];
    for i in 0..14 {
        ops.push(Op::Create(format!("f{i}")));
    }
    ops.extend([
        Op::Write(s("fat"), 12 * B, 3 * B),
        Op::Write(s("f1"), 0, 11 * B),
        Op::Create(s("over")),
        Op::Write(s("f2"), 0, 2 * B),
        Op::Len(s("f1"), 5 * B),
        Op::Create(s("over")),
        Op::Remove(s("f3")),
        Op::Create(s("hole")),
        Op::Write(s("over"), 0, 5 * B),
        Op::Write(s("f1"), 4 * B + 1, B),
        Op::Write(s("f1"), 4 * B + 1, B - 1),
        Op::Len(s("fat"), 11 * B),
        Op::Write(s("over"), 0, 5 * B),
    ]);
    let count = 4 * 20;
    let room = count as usize - Layout::new(count).unwrap().data as usize - 1;
    ops[1] = Op::Write(s("fat"), 0, (room - 14 - 3) * B);
    let tally = enumerate_any("a directory grows on a full disk", count, &ops);
    assert!(tally.cuts > 60);
}

/// As [`enumerate`], for operations of which any may find the disk full.
fn enumerate_any(name: &str, count: u32, ops: &[Op]) -> Tally {
    let mut run = Run::new(count);
    let mut full = 0;
    let mut kept = Vec::new();
    for op in ops {
        match run.step(op) {
            Ok(()) => (),
            Err(ERR_FULL) => full += 1,
            Err(ERR_NOENT | ERR_EXISTS | ERR_NOTEMPTY) => continue,
            Err(err) => panic!("{name}: {op:?}: {err}"),
        }
        kept.push(op.clone());
    }
    enumerate(name, count, 0, full, &kept)
}

#[test]
fn names() {
    let ops = [
        Op::Create(s("a")),
        Op::Write(s("a"), 0, 2 * B + 9),
        Op::Rename(s("a"), s("b")),
        Op::Both(s("b"), B + 1, s("c")),
        Op::Both(s("c"), 3 * B, s("d")),
        Op::Mkdir(s("p")),
        Op::Mkdir(s("p/q")),
        Op::Mkdir(s("p/q/r")),
        Op::Create(s("p/q/r/x")),
        Op::Write(s("p/q/r/x"), 5, B),
        Op::Rename(s("p/q"), s("q2")),
        Op::Rename(s("p"), s("a")),
        Op::Remove(s("a/q2/r/x")),
        Op::Remove(s("a/q2/r")),
        Op::Create(s("a/q2/y")),
        Op::Remove(s("a/q2/y")),
        Op::Remove(s("a/q2")),
        Op::Mkdir(s("a/q2")),
        Op::Open(s("d")),
        Op::Remove(s("d")),
        Op::WriteOpen(4 * B, 2 * B),
        Op::Create(s("d")),
        Op::Write(s("d"), 0, 3 * B),
        Op::Close,
        Op::Remove(s("a/q2")),
        Op::Remove(s("a")),
    ];
    enumerate("names and directories", 64, 0, 0, &ops);
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn deep_nesting() {
    let mut path = s("d");
    let mut ops = vec![Op::Mkdir(path.clone())];
    let depth = if cfg!(miri) { 4 } else { 30 };
    let mut paths = Vec::new();
    for _ in 1..depth {
        path += "/d";
        ops.push(Op::Mkdir(path.clone()));
        paths.push(path.clone());
    }
    ops.push(Op::Create(path.clone() + "/f"));
    ops.push(Op::Write(path.clone() + "/f", 0, B));
    ops.push(Op::Rename(s("d"), s("e")));
    ops.push(Op::Rename(s("e"), s("d")));
    ops.push(Op::Remove(path.clone() + "/f"));
    for path in paths.iter().rev() {
        ops.push(Op::Remove(path.clone()));
    }
    enumerate("directories in directories", 200, 0, 0, &ops);
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn inodes_again() {
    let count = if cfg!(miri) { 24 } else { 256 };
    let inodes = Layout::new(count).unwrap().inodes;
    let mut ops: Vec<Op> = (0..inodes - 3).map(|i| Op::Create(format!("f{i}"))).collect();
    let from = ops.len();
    ops.push(Op::Create(s("last")));
    ops.push(Op::Create(s("none")));
    ops.extend((0..inodes - 3).step_by(2).map(|i| Op::Remove(format!("f{i}"))));
    ops.extend((0..inodes - 3).step_by(2).map(|i| Op::Create(format!("g{i}"))));
    ops.push(Op::Create(s("none")));
    enumerate("every other inode", count, from, 2, &ops);
}

/// Numbers from a seed.
pub(super) struct Dice(pub u64);

impl Dice {
    pub fn roll(&mut self, sides: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((x ^ (x >> 31)) % sides as u64) as usize
    }
}

#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn by_chance() {
    let (seeds, steps) = if cfg!(miri) { (1, 12) } else { (12, 150) };
    let more = std::env::var("CUTS").map_or(1, |text| text.parse().unwrap());
    let mut total = Tally::default();
    for seed in 0..seeds * more {
        let mut dice = Dice(seed);
        let count = 24 + dice.roll(60) as u32;
        let mut ops = Vec::new();
        for _ in 0..steps {
            let dir = ["", "", "p/", "p/q/"][dice.roll(4)];
            let name = ["a", "b", "c", "e", "f"][dice.roll(5)];
            let path = format!("{dir}{name}");
            let at = [0, 1, B - 1, B, 3 * B + 5, 11 * B, 12 * B, 13 * B + 1][dice.roll(8)];
            let len = [1, 40, B, B + 1, 2 * B, 4 * B + 7][dice.roll(6)];
            ops.push(match dice.roll(20) {
                0 => Op::Mkdir(s("p")),
                1 => Op::Mkdir(s("p/q")),
                2..6 => Op::Create(path),
                6..12 => Op::Write(path, at, len),
                12..15 => Op::Len(path, at + len % 100),
                15..17 => Op::Remove(path),
                17 => Op::Rename(path, s(["a", "b", "z"][dice.roll(3)])),
                18 => Op::Both(path, at, s(["c", "e", "y"][dice.roll(3)])),
                _ => Op::Remove(s(["p/q", "p"][dice.roll(2)])),
            });
        }
        let tally = enumerate_any(&format!("seed {seed}"), count, &ops);
        total.cuts += tally.cuts;
        total.repair_cuts += tally.repair_cuts;
        total.lost += tally.lost;
        total.leaked += tally.leaked;
        total.past += tally.past;
        total.unrepaired_own += tally.unrepaired_own;
    }
    std::println!("{total:?}");
    assert!(cfg!(miri) || total.cuts > steps);
}

#[test]
fn formats() {
    let mut run = Run::new(40);
    run.step(&Op::Create(s("a"))).unwrap();
    run.step(&Op::Write(s("a"), 0, 14 * B)).unwrap();
    let mut image = run.tape.image();
    let mut tape = Tape::new(image.clone());
    format(&mut tape, BY).unwrap();
    let writes = core::mem::take(&mut tape.reel().log);
    for (i, (block, data)) in writes.iter().enumerate() {
        let mut tape = Tape::new(image.clone());
        match Fs::mount(tape.clone()) {
            Err(err) => assert_eq!(err, ERR_FORMAT, "{i}"),
            Ok(_) => {
                let mut memory = scratch(&mut tape);
                repair(&mut tape, &mut memory, |_| {}).unwrap();
                let found = scan(&tape.image()).unwrap();
                let whole = i == 0 || i == 1;
                assert_eq!(found.tree.len(), usize::from(whole), "{i} of {}", writes.len());
            }
        }
        image[*block as usize] = data.clone();
    }
    assert!(scan(&image).unwrap().tree.is_empty());
}

#[test]
fn stops_at_a_failed_write() {
    let mut run = Run::new(64);
    run.step(&Op::Create(s("a"))).unwrap();
    run.step(&Op::Write(s("a"), 0, 13 * B)).unwrap();
    let start = run.tape.image();
    for op in [
        Op::Write(s("a"), 5, 15 * B),
        Op::Len(s("a"), 3),
        Op::Remove(s("a")),
        Op::Create(s("b")),
        Op::Rename(s("a"), s("b")),
    ] {
        for left in (0..40).step_by(CUTS) {
            let tape = Tape::new(start.clone());
            let mut run = Run {
                fs: Fs::mount(tape.clone()).unwrap(),
                tape: tape.clone(),
                tree: run.tree.clone(),
                ids: run.ids,
                turn: 5,
                given: BTreeSet::new(),
                open: None,
            };
            tape.reel().left = left;
            let before = run.tree.clone();
            let result = run.step(&op);
            let writes = tape.reel().log.len();
            tape.reel().left = usize::MAX;
            if result.is_ok() {
                assert!(writes <= left);
                break;
            }
            assert_eq!(writes, left, "{op:?}");
            assert_eq!(run.step(&Op::Create(s("c"))), Err(ERR_STOPPED), "{op:?}");
            assert!(run.step(&Op::Len(s("a"), 0)).is_err(), "{op:?}");
            assert_eq!(tape.reel().log.len(), left, "{op:?}");
            let mut after = Run { fs: Fs::mount(Tape::new(start.clone())).unwrap(), ..run };
            after.turn = 5;
            after.tree = before.clone();
            after.step(&op).unwrap();
            let mut tally = Tally::default();
            judge(tape.image(), &before, &after.tree, &BTreeSet::new(), &mut tally)
                .unwrap_or_else(|err| panic!("{op:?}: {left}: {err}"));
        }
    }
}

/// A read that fails in the middle of a change ends it, and the file system goes on, unless that
/// left a file with more blocks than its length says.
#[test]
#[cfg_attr(miri, ignore = "takes minutes")]
fn goes_on_after_a_failed_read() {
    let mut run = Run::new(96);
    for op in [
        Op::Create(s("old")),
        Op::Write(s("old"), 0, 80 * B),
        Op::Remove(s("old")),
        Op::Create(s("a")),
        Op::Write(s("a"), 0, 13 * B + 7),
        Op::Write(s("a"), (TWO + 1) * B, 9),
        Op::Create(s("b")),
        Op::Write(s("b"), 0, 3 * B),
    ] {
        run.step(&op).unwrap();
    }
    let start = run.tape.image();
    let mut failed = 0;
    for op in [
        Op::Write(s("a"), 13 * B, 5 * B),
        Op::Write(s("a"), (TWO - 1) * B, 2 * B),
        Op::Write(s("a"), (TWO + 1022) * B, 4 * B),
        Op::Len(s("a"), 13 * B + 3),
        Op::Len(s("a"), 3),
        Op::Both(s("a"), (TWO + 9) * B, s("c")),
        Op::Remove(s("a")),
        Op::Create(s("d")),
    ] {
        for bad in (1..200).step_by(CUTS) {
            let tape = Tape::new(start.clone());
            let fresh = |fs| Run {
                fs,
                tape: tape.clone(),
                tree: run.tree.clone(),
                ids: run.ids,
                turn: 5,
                given: BTreeSet::new(),
                open: None,
            };
            let mut after = fresh(Fs::mount(Tape::new(start.clone())).unwrap());
            after.step(&op).unwrap();
            let mut now = fresh(Fs::mount(tape.clone()).unwrap());
            tape.reel().reads = 0;
            tape.reel().bad_read = bad;
            let result = now.step(&op);
            let is_done = tape.reel().reads < bad;
            tape.reel().bad_read = 0;
            if is_done {
                result.unwrap();
                break;
            }
            failed += 1;
            let mut tally = Tally::default();
            let mut look = |image, before: &Tree, after: &Tree| {
                judge(image, before, after, &BTreeSet::new(), &mut tally)
                    .unwrap_or_else(|err| panic!("{op:?}: read {bad} fails: {err}"));
            };
            look(tape.image(), &run.tree, &after.tree);
            (now.ids, after.ids) = (20, 20);
            let is_changed = tape.image() != start;
            for next in [Op::Create(s("new")), Op::Write(s("new"), 0, 14 * B), Op::Remove(s("b"))] {
                match now.step(&next) {
                    Err(ERR_STOPPED) if is_changed && matches!(op, Op::Len(..)) => break,
                    done => done.unwrap(),
                }
                after.step(&next).unwrap();
            }
            look(tape.image(), &now.tree, &after.tree);
        }
    }
    std::println!("{failed} failed reads");
}

/// A file that a failed read kept from being shortened doesn't show its old bytes when it grows.
#[test]
fn a_file_cut_in_part_grows_with_zeros() {
    let tape = {
        let mut tape = Tape::blank(1200);
        crate::format(&mut tape, BY).unwrap();
        tape
    };
    let mut fs = Fs::mount(tape).unwrap();
    let id = fs.create(ROOT, "a", 0o644, BY).unwrap();
    let old = vec![1; 1100 * BLOCK];
    fs.write(id, 0, &old, BY).unwrap();
    let start = fs.into_device().image();
    let (mut kept, mut stopped) = ([0; 2], 0);
    for (turn, len) in [13 * BLOCK + 3, 1060 * BLOCK].into_iter().enumerate() {
        for bad in 1.. {
            let tape = Tape::new(start.clone());
            let mut fs = Fs::mount(tape.clone()).unwrap();
            tape.reel().reads = 0;
            tape.reel().bad_read = bad;
            let result = fs.set_len(id, len as u64, BY);
            tape.reel().bad_read = 0;
            if result.is_ok() {
                break;
            }
            let mut data = vec![2; old.len()];
            let now = fs.read(id, 0, &mut data).unwrap();
            assert!(data[..now] == old[..now], "read {bad} fails");
            match fs.set_len(id, old.len() as u64, BY) {
                Err(err) => {
                    assert_eq!(err, ERR_STOPPED);
                    stopped += 1;
                }
                Ok(()) => {
                    kept[turn] += usize::from(now == old.len());
                    assert_eq!(fs.read(id, 0, &mut data).unwrap(), old.len());
                    assert!(data[now..].iter().all(|&byte| byte == 0), "read {bad} fails");
                }
            }
        }
    }
    // The first read is of the inode, and the next are of the pointers that change: one block for
    // the first length and two for the other.
    assert!(kept[0] >= 2 && kept[1] >= 3 && stopped > 0, "{kept:?} kept, {stopped} stopped");
}

/// When all reads fail from one on, a write that ends early has raised the version of what it has
/// changed, and left nothing after the end that shows later, or all changes end.
#[test]
fn a_write_that_cannot_be_undone_ends_changes() {
    let (mut refused, mut stopped) = (0, 0);
    for blocks in [5, 13, 1035] {
        let mut tape = Tape::blank(1200);
        crate::format(&mut tape, BY).unwrap();
        let mut fs = Fs::mount(tape).unwrap();
        let id = fs.create(ROOT, "a", 0o644, BY).unwrap();
        let old = vec![1; blocks * BLOCK - 5];
        fs.write(id, 0, &old, BY).unwrap();
        let version = fs.qid(id).unwrap().version;
        let start = fs.into_device().image();
        for (first, bad) in
            [2, 1, 0].into_iter().flat_map(|back| (1..30).map(move |bad| (back, bad)))
        {
            let tape = Tape::new(start.clone());
            let mut fs = Fs::mount(tape.clone()).unwrap();
            tape.reel().reads = 0;
            (tape.reel().bad_read, tape.reel().is_bad_after) = (bad, true);
            let result = fs.write(id, ((blocks - first) * BLOCK) as u64, &[3; 2 * BLOCK], BY);
            (tape.reel().bad_read, tape.reel().is_bad_after) = (0, false);
            if result.is_ok() {
                continue;
            }
            refused += 1;
            let mut data = vec![0; old.len() + 4 * BLOCK];
            let len = fs.read(id, 0, &mut data).unwrap();
            let is_changed = data[..len] != old;
            let is_raised = fs.qid(id).unwrap().version != version;
            assert!(!is_changed || is_raised, "{blocks} blocks: reads fail from {bad}");
            match fs.set_len(id, data.len() as u64, BY) {
                Err(err) => {
                    assert_eq!(err, ERR_STOPPED);
                    stopped += 1;
                }
                Ok(()) => {
                    assert_eq!(fs.read(id, 0, &mut data).unwrap(), data.len());
                    let is_zero = data[old.len()..].iter().all(|&byte| byte == 0);
                    assert!(is_zero, "{blocks} blocks: reads fail from {bad}");
                }
            }
        }
    }
    assert!(stopped > 0 && stopped < refused, "{stopped} of {refused}");
}

/// What a write that a failed read ended has put after the end of a file doesn't show when the
/// file grows.
#[test]
fn a_refused_write_does_not_show_later() {
    let mut refused = 0;
    for blocks in [5, 13, 1035, 2059] {
        let mut tape = Tape::blank(2200);
        crate::format(&mut tape, BY).unwrap();
        let mut fs = Fs::mount(tape).unwrap();
        let id = fs.create(ROOT, "a", 0o644, BY).unwrap();
        let old = vec![1; blocks * BLOCK];
        fs.write(id, 0, &old, BY).unwrap();
        let start = fs.into_device().image();
        for bad in 1.. {
            let tape = Tape::new(start.clone());
            let mut fs = Fs::mount(tape.clone()).unwrap();
            tape.reel().reads = 0;
            tape.reel().bad_read = bad;
            let result = fs.write(id, old.len() as u64, &[3; 2 * BLOCK], BY);
            tape.reel().bad_read = 0;
            if result.is_ok() {
                break;
            }
            refused += 1;
            fs.set_len(id, (old.len() + 4 * BLOCK) as u64, BY).unwrap();
            let mut data = vec![2; old.len() + 4 * BLOCK];
            assert_eq!(fs.read(id, 0, &mut data).unwrap(), data.len());
            let is_zero = data[old.len()..].iter().all(|&byte| byte == 0);
            assert!(data.starts_with(&old) && is_zero, "{blocks} blocks: read {bad} fails");
        }
    }
    assert!(refused > 8, "{refused} refused");
}

/// A write that a failed read ends may have changed the file, whose version says so.
#[test]
fn a_write_that_ends_early_raises_the_version() {
    let by = By { uid: "none", time: 1 };
    let mut fs = Fs::mount({
        let mut tape = Tape::blank(96);
        crate::format(&mut tape, by).unwrap();
        tape
    })
    .unwrap();
    let id = fs.create(ROOT, "a", 0o644, by).unwrap();
    fs.write(id, 0, &[1; 16 * BLOCK], by).unwrap();
    let start = fs.into_device().image();
    let mut changed = 0;
    for bad in 1.. {
        let tape = Tape::new(start.clone());
        let mut fs = Fs::mount(tape.clone()).unwrap();
        let look = |fs: &mut Fs<Tape>| {
            let (mut stat, mut data) = ([0; 200], vec![0; 16 * BLOCK]);
            let len = fs.stat(id, &mut stat).unwrap();
            assert_eq!(fs.read(id, 0, &mut data).unwrap(), data.len());
            (Stat::decode(&stat[..len]).unwrap().qid.version, data)
        };
        let before = look(&mut fs);
        tape.reel().reads = 0;
        tape.reel().bad_read = bad;
        let result = fs.write(id, 0, &[2; 15 * BLOCK + 9], by);
        tape.reel().bad_read = 0;
        if result.is_ok() {
            break;
        }
        let after = look(&mut fs);
        assert!(after.1 == before.1 || after.0 != before.0, "read {bad} fails");
        changed += usize::from(after.1 != before.1);
    }
    assert!(changed > 0, "no write ended early");
}

/// A file system that is only read refuses every change, and has nothing written to its disk.
#[test]
fn a_disk_that_is_only_read_stays_as_it_is() {
    let mut tape = Tape::blank(96);
    crate::format(&mut tape, BY).unwrap();
    let mut fs = Fs::mount(tape).unwrap();
    let id = fs.create(ROOT, "a", 0o644, BY).unwrap();
    fs.write(id, 0, &[1; 3 * BLOCK], BY).unwrap();
    let version = fs.qid(id).unwrap().version;
    let start = fs.into_device().image();
    let tape = Tape::new(start.clone());
    let mut fs = Fs::mount(tape.clone()).unwrap().read_only();
    let renamed = Stat { name: "b", ..Stat::unchanged() };
    assert_eq!(fs.create(ROOT, "b", 0o644, BY), Err(ERR_READONLY));
    assert_eq!(fs.write(id, 5, &[2], BY), Err(ERR_READONLY));
    assert_eq!(fs.set_len(id, 0, BY), Err(ERR_READONLY));
    assert_eq!(fs.wstat(id, &renamed, BY), Err(ERR_READONLY));
    assert_eq!(fs.remove(id, BY), Err(ERR_READONLY));
    fs.open(id).unwrap();
    let mut data = [0; 4 * BLOCK];
    assert_eq!(fs.read(id, 0, &mut data), Ok(3 * BLOCK));
    fs.set_atime(id, 99).unwrap();
    fs.close(id).unwrap();
    assert!(data[..3 * BLOCK].iter().all(|&byte| byte == 1));
    assert_eq!(fs.qid(id).unwrap().version, version);
    assert_eq!(fs.walk(ROOT, "a"), Ok(id));
    assert!(tape.image() == start);
}

/// A write that the disk fails ends all changes, so what the version of a file says can't be kept,
/// and each has 0, which stands for no contents.
#[test]
fn a_stopped_disk_gives_no_versions() {
    let tape = {
        let mut tape = Tape::blank(96);
        crate::format(&mut tape, BY).unwrap();
        tape
    };
    let mut fs = Fs::mount(tape.clone()).unwrap();
    let id = fs.create(ROOT, "a", 0o644, BY).unwrap();
    fs.write(id, 0, &[1; 3 * BLOCK], BY).unwrap();
    let versions = |fs: &mut Fs<Tape>| {
        let (mut stat, mut entry) = ([0; 200], [0; 200]);
        let stat_len = fs.stat(id, &mut stat).unwrap();
        let (entry_len, _) = fs.read_dir(ROOT, 0, &mut entry).unwrap();
        let version = |bytes: &[u8]| Stat::decode(bytes).unwrap().qid.version;
        [fs.qid(id).unwrap().version, version(&stat[..stat_len]), version(&entry[..entry_len])]
    };
    assert_eq!(versions(&mut fs), [1; 3]);
    tape.reel().left = 1;
    assert!(fs.write(id, 0, &[2; 3 * BLOCK], BY).is_err());
    tape.reel().left = usize::MAX;
    assert_eq!(versions(&mut fs), [0; 3]);
}
