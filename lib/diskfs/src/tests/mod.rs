//! The file system on a disk in memory.

extern crate std;

mod cache;
mod crash;
mod cuts;
mod disk;
mod fuzz;
mod handover;
mod hostile;
mod model;
mod ops;

use std::collections::BTreeMap;
use std::format;
use std::string::{String, ToString};
use std::vec;
use std::vec::Vec;

use ninep::{DMDIR, Stat, record_len};

use crate::*;
use disk::Disk;

/// Who changes files in the tests that are not about it.
const BY: By<'static> = By { uid: "glenda", time: 100 };

/// A generator of numbers that are not quite random, the same for the same seed.
struct Random(u64);

impl Random {
    fn new(seed: u64) -> Random {
        Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A number below `limit`.
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % limit
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

/// How often a test is to do something: the number in the environment variable `name`
/// if there is one, and `usual` if not, or `few` under Miri.
fn rounds(name: &str, usual: u64, few: u64) -> u64 {
    match std::env::var(name) {
        Ok(text) => text.parse().unwrap(),
        Err(_) if cfg!(miri) => few,
        Err(_) => usual,
    }
}

/// An empty file system of `blocks` blocks.
fn new_fs(blocks: u32) -> Fs<Disk> {
    let mut disk = Disk::new(blocks);
    format(&mut disk, BY).unwrap();
    Fs::mount(disk).unwrap()
}

/// The findings of a check of `disk`, and its summary.
fn check_disk(disk: &mut Disk) -> (Vec<Finding>, Summary) {
    let mut scratch = vec![0xff; scratch_len(disk).unwrap()];
    let mut found = Vec::new();
    let summary = check(disk, &mut scratch, |finding| found.push(finding)).unwrap();
    let repairable = found.iter().filter(|finding| finding.is_repairable()).count();
    assert_eq!(summary.repairable as usize, repairable);
    assert_eq!(summary.damage as usize, found.len() - repairable);
    (found, summary)
}

/// Fail unless there is nothing wrong with the disk of `fs`.
fn assert_clean(fs: &mut Fs<Disk>) {
    let (found, summary) = check_disk(&mut fs.dev);
    assert_eq!(found, []);
    assert_eq!(summary.free_blocks, fs.free_blocks());
}

fn repair_disk(disk: &mut Disk) -> Result<Summary, &'static str> {
    let mut scratch = vec![0xff; scratch_len(disk)?];
    repair(disk, &mut scratch, |_| ())
}

/// The whole file `id`.
fn contents(fs: &mut Fs<Disk>, id: Id) -> Vec<u8> {
    let len = with_stat(fs, id, |stat| stat.length);
    let mut data = vec![0; len as usize + 1];
    assert_eq!(fs.read(id, 0, &mut data), Ok(len as usize));
    data.pop();
    data
}

fn with_stat<T>(fs: &mut Fs<Disk>, id: Id, f: impl FnOnce(Stat<'_>) -> T) -> T {
    let mut buf = [0; 512];
    let len = fs.stat(id, &mut buf).unwrap();
    f(Stat::decode(&buf[..len]).unwrap())
}

/// The names and paths of the files in the directory `dir`, read `count` bytes at a
/// time.
fn list(fs: &mut Fs<Disk>, dir: Id, count: usize) -> Vec<(String, Id)> {
    let mut files = Vec::new();
    let mut from = 0;
    loop {
        let mut buf = vec![0; count];
        let (len, next) = fs.read_dir(dir, from, &mut buf).unwrap();
        if len == 0 {
            return files;
        }
        let mut rest = &buf[..len];
        while !rest.is_empty() {
            let (record, more) = rest.split_at(record_len(rest).unwrap());
            let stat = Stat::decode(record).unwrap();
            files.push((stat.name.to_string(), stat.qid.path));
            rest = more;
        }
        from = next;
    }
}

/// All the files by their paths, with what is in those that are not directories.
type Files = BTreeMap<String, Option<Vec<u8>>>;

fn all_files(fs: &mut Fs<Disk>) -> Files {
    let mut files = Files::new();
    let mut dirs = vec![(String::new(), ROOT)];
    while let Some((path, dir)) = dirs.pop() {
        for (name, id) in list(fs, dir, 4096) {
            let path = format!("{path}/{name}");
            let is_dir = fs.is_dir(id).unwrap();
            let data = if is_dir { None } else { Some(contents(fs, id)) };
            assert!(files.insert(path.clone(), data).is_none(), "{path} is there twice");
            if is_dir {
                dirs.push((path, id));
            }
        }
    }
    files
}

/// The file at `path`, which begins with a slash.
fn find(fs: &mut Fs<Disk>, path: &str) -> Id {
    path[1..].split('/').fold(ROOT, |dir, name| fs.walk(dir, name).unwrap())
}

/// Make the file `name` in the root with `data` in it.
fn add(fs: &mut Fs<Disk>, name: &str, data: &[u8]) -> Id {
    let id = fs.create(ROOT, name, 0o644, BY).unwrap();
    fs.write(id, 0, data, BY).unwrap();
    id
}

/// What the block `old` may hold as `new` is written over it, and `new` at the end: every set of
/// the sectors that change, or some when there are more than three.
fn steps(old: &Block, new: &Block, random: &mut Random) -> Vec<Block> {
    let sector = |block: &Block, n: usize| block[n * SECTOR..][..SECTOR].to_vec();
    let changed: Vec<usize> =
        (0..BLOCK / SECTOR).filter(|&n| sector(old, n) != sector(new, n)).collect();
    let all = (1_u64 << changed.len()) - 1;
    let sets: Vec<u64> = match changed.len() {
        0..=3 => (1..all).collect(),
        _ => (0..10).map(|_| random.below(all)).collect(),
    };
    let step = |set: u64| {
        let mut block = *old;
        for (_, &n) in changed.iter().enumerate().filter(|(bit, _)| set >> bit & 1 != 0) {
            block[n * SECTOR..][..SECTOR].copy_from_slice(&sector(new, n));
        }
        block
    };
    sets.into_iter().map(step).chain([*new]).collect()
}
