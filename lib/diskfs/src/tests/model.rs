//! Random changes to a file system on a disk and to `memfs`, which is asked with the
//! messages of its clients, and then looked at for a difference.
//!
//! The two are the same when each request is granted by both or refused by both with the
//! same text, and then the types, modes and lengths of the files, their bytes, and the
//! names in each directory are the same.  What `memfs` does not have is compared with
//! what the change should have made of it: the times, and the files' users.  Not the same
//! are:
//!
//! - the paths of qids, of which each file system has its own;
//! - the versions, but when `memfs` has a new one there must be a new one on the disk;
//! - the order of a directory;
//! - the name of a file that is open and removed, which the disk does not keep: it cannot
//!   be given that name again;
//! - a full disk, which `memfs` knows nothing of: that must change nothing, and `memfs` is
//!   then not asked.

use super::*;
use fileserver::{MSIZE, new_mode};
use memfs::Tree;
use ninep::msg::{NOFID, NOTAG, Names, ORDWR, OREAD, R, T, VERSION, max_data};
use std::println;

/// How many names files are given: few enough that they are often in use, and enough for a
/// directory of several blocks.
const NAMES: u64 = 50;

/// The most files at once.
const FILES: usize = 90;

/// The server of `memfs`, whose clock is not looked at.
type Server = fileserver::Server<Tree, fn() -> u32>;

/// The fid of `memfs`'s root.
const ROOT_FID: u32 = 0;

/// A fid for the time of one change.
const TMP: u32 = 1;

type Answer = Result<(), String>;

/// A file on both sides.
#[derive(Clone)]
struct Node {
    id: Id,
    /// A fid that is not open.
    fid: u32,
    /// The fid that has the file open.
    open: Option<u32>,
    is_removed: bool,
    is_dir: bool,
    /// The versions when last looked at, `memfs`'s first.
    versions: (u32, u32),
    /// When the bytes last changed.
    mtime: u32,
}

struct Pair {
    fs: Fs<Disk>,
    server: Server,
    /// The files, the root first.
    nodes: Vec<Node>,
    last_fid: u32,
    time: u32,
    full: u32,
    /// Whether files are mostly made, and not mostly removed.
    is_growing: bool,
    /// How many creates, removes, writes and wstats were granted.
    granted: [u32; 4],
}

/// The reply of `server` to `request`.
fn ask(server: &mut Server, request: T, out: &mut [u8; MSIZE]) -> usize {
    let mut message = [0; MSIZE];
    let tag = if matches!(request, T::Version { .. }) { NOTAG } else { 1 };
    let len = request.encode(tag, &mut message).unwrap();
    server.reply(&message[..len], out).unwrap()
}

fn answer(server: &mut Server, request: T) -> Answer {
    let mut out = [0; MSIZE];
    let len = ask(server, request, &mut out);
    match R::decode(&out[..len]).unwrap().1 {
        R::Error { name } => Err(name.to_string()),
        _ => Ok(()),
    }
}

impl Pair {
    fn new(blocks: u32) -> Pair {
        let mut server = Server::new(Tree::new(512 << 20, "none").unwrap(), || 0);
        server.set_checks(false);
        answer(&mut server, T::Version { msize: MSIZE as u32, version: VERSION }).unwrap();
        let attach = T::Attach { fid: ROOT_FID, afid: NOFID, uname: "glenda", aname: "" };
        answer(&mut server, attach).unwrap();
        let stat = Stat { mode: DMDIR | 0o755, ..Stat::unchanged() };
        answer(&mut server, T::Wstat { fid: ROOT_FID, stat }).unwrap();
        let mut pair = Pair {
            fs: new_fs(blocks),
            server,
            nodes: Vec::new(),
            last_fid: TMP,
            time: 1000,
            full: 0,
            is_growing: true,
            granted: [0; 4],
        };
        pair.nodes.push(Node {
            id: ROOT,
            fid: ROOT_FID,
            open: None,
            is_removed: false,
            is_dir: true,
            versions: (0, 0),
            mtime: BY.time,
        });
        pair
    }

    fn by(&self) -> By<'static> {
        By { uid: "glenda", time: self.time }
    }

    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Answer {
        let names = Names::new(names).unwrap();
        answer(&mut self.server, T::Walk { fid, newfid, names })
    }

    fn clunk(&mut self, fid: u32) {
        answer(&mut self.server, T::Clunk { fid }).unwrap();
    }

    fn new_fid(&mut self) -> u32 {
        self.last_fid += 1;
        self.last_fid
    }

    /// Whether `memfs` is to be asked for what the disk answered with `result`: not when
    /// the disk is full.
    fn is_asked<T>(&mut self, result: &Result<T, &'static str>) -> bool {
        let is_full = matches!(result, Err(ERR_FULL));
        self.full += is_full as u32;
        !is_full
    }

    fn create(&mut self, dir: usize, name: &str, mode: u32) {
        let node = self.nodes[dir].clone();
        let name = if node.is_removed { "a" } else { name };
        let dir_mode = self.fs.mode(node.id).unwrap_or(0);
        let made = self.fs.create(node.id, name, new_mode(mode, dir_mode), self.by());
        if !self.is_asked(&made) {
            return;
        }
        let want = self.walk(node.fid, TMP, &[]).and_then(|()| {
            let made =
                answer(&mut self.server, T::Create { fid: TMP, name, perm: mode, mode: OREAD });
            self.clunk(TMP);
            made
        });
        assert_eq!(made.map(|_| ()).map_err(String::from), want);
        let Ok(id) = made else { return };
        self.granted[0] += 1;
        let fid = self.new_fid();
        self.walk(node.fid, fid, &[name]).unwrap();
        self.nodes[dir].mtime = self.time;
        self.nodes.push(Node {
            id,
            fid,
            open: None,
            is_removed: false,
            is_dir: mode & DMDIR != 0,
            versions: (0, 0),
            mtime: self.time,
        });
    }

    fn remove(&mut self, index: usize) {
        let node = self.nodes[index].clone();
        let parent = self.fs.parent(node.id);
        let removed = self.fs.remove(node.id, self.by());
        let want = self
            .walk(node.fid, TMP, &[])
            .and_then(|()| answer(&mut self.server, T::Remove { fid: TMP }));
        assert_eq!(removed.map_err(String::from), want);
        if removed.is_err() {
            return;
        }
        self.granted[1] += 1;
        let time = self.time;
        self.nodes.iter_mut().find(|node| Ok(node.id) == parent).unwrap().mtime = time;
        self.nodes[index].is_removed = true;
        if node.open.is_none() {
            self.clunk(node.fid);
            self.nodes.remove(index);
        }
    }

    /// Open the file, or close it when it is open.
    fn open_or_close(&mut self, index: usize) {
        let node = self.nodes[index].clone();
        match node.open {
            Some(open) => {
                self.fs.close(node.id).unwrap();
                self.clunk(open);
                self.nodes[index].open = None;
                if node.is_removed {
                    assert_eq!(self.fs.qid(node.id), Err(ERR_GONE));
                    self.clunk(node.fid);
                    self.nodes.remove(index);
                }
            }
            None => {
                let fid = self.new_fid();
                self.fs.open(node.id).unwrap();
                self.walk(node.fid, fid, &[]).unwrap();
                let mode = if node.is_dir { OREAD } else { ORDWR };
                answer(&mut self.server, T::Open { fid, mode }).unwrap();
                self.nodes[index].open = Some(fid);
            }
        }
    }

    /// Write to a file, which must be open.
    fn write(&mut self, index: usize, offset: u64, data: &[u8]) {
        let node = self.nodes[index].clone();
        let written = self.fs.write(node.id, offset, data, self.by());
        if !self.is_asked(&written) {
            return;
        }
        let mut at = offset;
        for data in data.chunks(max_data(MSIZE as u32) as usize) {
            answer(&mut self.server, T::Write { fid: node.open.unwrap(), offset: at, data })
                .unwrap();
            at += data.len() as u64;
        }
        assert_eq!(written, Ok(()));
        self.granted[2] += 1;
        self.nodes[index].mtime = self.time;
    }

    fn wstat(&mut self, index: usize, name: &str, mode: u32, length: u64) {
        let node = self.nodes[index].clone();
        let name = if node.is_removed && self.is_called(node.fid, name) { "" } else { name };
        let stat = Stat { name, mode, length, ..Stat::unchanged() };
        let parent = self.fs.parent(node.id);
        let old = parent.and_then(|parent| self.fs.walk(parent, name));
        let is_kept = node.is_dir && length == 0;
        let kept = if is_kept { u64::MAX } else { length };
        let changed = self.fs.wstat(node.id, &Stat { length: kept, ..stat }, self.by());
        let want = answer(&mut self.server, T::Wstat { fid: node.fid, stat });
        assert_eq!(changed.map_err(String::from), want);
        if changed.is_err() {
            return;
        }
        self.granted[3] += 1;
        if kept != u64::MAX {
            self.nodes[index].mtime = self.time;
        }
        if !name.is_empty() && old == Err(ERR_NOENT) {
            let time = self.time;
            self.nodes.iter_mut().find(|node| Ok(node.id) == parent).unwrap().mtime = time;
        }
    }

    /// Whether `memfs` calls the file of `fid` `name`.
    fn is_called(&mut self, fid: u32, name: &str) -> bool {
        let mut out = [0; MSIZE];
        let len = ask(&mut self.server, T::Stat { fid }, &mut out);
        matches!(R::decode(&out[..len]), Ok((_, R::Stat { stat })) if stat.name == name)
    }

    fn walk_both(&mut self, index: usize, name: &str) {
        let node = self.nodes[index].clone();
        let walked = self.fs.walk(node.id, name);
        let want = self.walk(node.fid, TMP, &[name]);
        assert_eq!(walked.map(|_| ()).map_err(String::from), want);
        if let Ok(id) = walked {
            let mut out = [0; MSIZE];
            let len = ask(&mut self.server, T::Stat { fid: TMP }, &mut out);
            let R::Stat { stat } = R::decode(&out[..len]).unwrap().1 else { panic!() };
            with_stat(&mut self.fs, id, |mine| assert_eq!(mine.name, stat.name));
            self.clunk(TMP);
        }
    }

    /// Compare what a stat says of the file, and give its length.
    fn compare_stat(&mut self, index: usize) -> u64 {
        let node = self.nodes[index].clone();
        let mut out = [0; MSIZE];
        let len = ask(&mut self.server, T::Stat { fid: node.fid }, &mut out);
        let R::Stat { stat } = R::decode(&out[..len]).unwrap().1 else { panic!() };
        let versions = with_stat(&mut self.fs, node.id, |mine| {
            let name = if node.is_removed { "" } else { stat.name };
            assert_eq!((mine.name, mine.mode, mine.length), (name, stat.mode, stat.length));
            assert_eq!((mine.qid.path, mine.qid.ty), (node.id, stat.qid.ty));
            assert_eq!((mine.uid, mine.gid, mine.muid), ("glenda", "glenda", "glenda"));
            assert_eq!(mine.mtime, node.mtime, "{}", mine.name);
            (stat.qid.version, mine.qid.version)
        });
        if versions.0 != node.versions.0 {
            assert_ne!(versions.1, node.versions.1);
        }
        self.nodes[index].versions = versions;
        stat.length
    }

    /// Compare the bytes of a file from `offset` to `end`.
    fn compare_bytes(&mut self, index: usize, mut offset: u64, end: u64) {
        let node = self.nodes[index].clone();
        let fid = match node.open {
            Some(fid) => fid,
            None => {
                self.walk(node.fid, TMP, &[]).unwrap();
                answer(&mut self.server, T::Open { fid: TMP, mode: OREAD }).unwrap();
                TMP
            }
        };
        let mut out = [0; MSIZE];
        let mut mine = [0; MSIZE];
        while offset < end {
            let count = max_data(MSIZE as u32).min((end - offset) as u32);
            let len = ask(&mut self.server, T::Read { fid, offset, count }, &mut out);
            let R::Read { data } = R::decode(&out[..len]).unwrap().1 else { panic!() };
            let len = self.fs.read(node.id, offset, &mut mine[..count as usize]).unwrap();
            assert!(mine[..len] == *data, "the bytes from {offset} on");
            offset += count as u64;
        }
        if node.open.is_none() {
            self.clunk(TMP);
        }
    }

    /// Compare the names in a directory.
    fn compare_names(&mut self, index: usize) {
        let node = self.nodes[index].clone();
        if node.is_removed {
            return;
        }
        self.walk(node.fid, TMP, &[]).unwrap();
        answer(&mut self.server, T::Open { fid: TMP, mode: OREAD }).unwrap();
        let mut names = Vec::new();
        let mut offset = 0;
        loop {
            let mut out = [0; MSIZE];
            let count = max_data(MSIZE as u32);
            let len = ask(&mut self.server, T::Read { fid: TMP, offset, count }, &mut out);
            let R::Read { mut data } = R::decode(&out[..len]).unwrap().1 else { panic!() };
            if data.is_empty() {
                break;
            }
            offset += data.len() as u64;
            while !data.is_empty() {
                let (record, rest) = data.split_at(record_len(data).unwrap());
                names.push(Stat::decode(record).unwrap().name.to_string());
                data = rest;
            }
        }
        self.clunk(TMP);
        names.sort();
        let mut mine: Vec<_> =
            list(&mut self.fs, node.id, 3000).into_iter().map(|(name, _)| name).collect();
        mine.sort();
        assert_eq!(mine, names);
    }

    /// Compare everything, and check the disk: only files that are open and removed may
    /// be in no directory.
    fn compare_all(&mut self) {
        for index in 0..self.nodes.len() {
            let length = self.compare_stat(index);
            if self.nodes[index].is_dir {
                self.compare_names(index);
            } else {
                self.compare_bytes(index, 0, length + 1);
            }
        }
        let (found, summary) = check_disk(&mut self.fs.dev);
        let mut lost: Vec<_> =
            self.nodes.iter().filter(|node| node.is_removed).map(|node| node.id as u32).collect();
        lost.sort();
        let files = found.iter().filter_map(|finding| match finding {
            Finding::LostFile { ino } => Some(*ino),
            Finding::UnusedBlock { .. } if !lost.is_empty() => None,
            other => panic!("{other:?}"),
        });
        assert_eq!(files.collect::<Vec<_>>(), lost);
        if lost.is_empty() {
            assert_eq!(summary.free_blocks, self.fs.free_blocks());
        }
        assert_eq!((summary.files + summary.dirs) as usize, self.nodes.len() - lost.len());
    }

    /// Close every file, and mount the disk again.
    fn remount(&mut self) {
        while let Some(index) = self.nodes.iter().position(|node| node.open.is_some()) {
            self.open_or_close(index);
        }
        let disk = self.fs.dev.clone();
        self.fs = Fs::mount(disk).unwrap();
    }

    /// Make one random change, and compare the file it was made to and its directory.
    fn step(&mut self, random: &mut Random) {
        self.time += 1;
        let index = random.below(self.nodes.len() as u64) as usize;
        let node = self.nodes[index].clone();
        let name = &match random.below(NAMES + 4) {
            0 => "..".to_string(),
            1 => "x/y".to_string(),
            2 => "long".repeat(60),
            number => format!("n{number}"),
        };
        let edge = 1036 * BLOCK as u64;
        let far = random.below(80) == 0;
        let place = |random: &mut Random| match far {
            true => edge - 10_000 + random.below(20_000),
            false => {
                let limit = random.pick(&[100, 9000, 70_000]);
                random.below(limit)
            }
        };
        let id = node.id;
        match random.below(16) {
            0..=3 if self.is_growing && self.nodes.len() < FILES => {
                let mode = random.pick(&[0o644, 0, DMDIR | 0o755, DMDIR | 0o700, 0o1000]);
                let index = if random.below(2) == 0 { 0 } else { index };
                self.create(index, name, mode);
            }
            0..=4 if !self.is_growing || random.below(8) == 0 => self.remove(index),
            5 | 6 => self.open_or_close(index),
            7 => {
                let mode = random.pick(&[0o600, 0o777, DMDIR | 0o711, u32::MAX]);
                self.wstat(index, name, mode, u64::MAX);
            }
            8 => {
                let len = place(random);
                let name = if random.below(4) == 0 { name } else { "" };
                self.wstat(index, name, u32::MAX, len);
            }
            9 => self.walk_both(index, name),
            _ if node.is_dir => self.walk_both(index, name),
            _ => {
                if node.open.is_none() {
                    self.open_or_close(index);
                }
                let limit = random.pick(&[20, 5000, 30_000]);
                let len = 1 + random.below(limit) as usize;
                let first = random.below(256) as u8;
                let data: Vec<u8> = (0..len).map(|at| first.wrapping_add(at as u8)).collect();
                let offset = place(random);
                self.write(index, offset, &data);
                self.compare_bytes(index, offset.saturating_sub(5000), offset + len as u64 + 5000);
            }
        }
        let Some(index) = self.nodes.iter().position(|node| node.id == id) else { return };
        let length = self.compare_stat(index);
        if self.nodes[index].is_dir {
            self.compare_names(index);
        } else {
            let start = if length < 100_000 { 0 } else { length - 10_000 };
            self.compare_bytes(index, start, length + 1);
        }
        if let Ok(parent) = self.fs.parent(id) {
            let parent = self.nodes.iter().position(|node| node.id == parent).unwrap();
            self.compare_stat(parent);
            self.compare_names(parent);
        }
    }
}

/// Make `steps` random changes to a disk of `blocks` blocks, and give how many the disk
/// was too full for.
fn run(blocks: u32, seed: u64, steps: u64) -> u32 {
    println!("{blocks} blocks, seed {seed}");
    let mut random = Random::new(seed);
    let mut pair = Pair::new(blocks);
    let mut most = 0;
    for step in 0..steps {
        pair.is_growing = step % 3000 < 2000;
        pair.step(&mut random);
        most = most.max(pair.nodes.len());
        if step % 250 == 0 {
            pair.compare_all();
        }
        if step % 1000 == 999 {
            pair.remount();
            pair.compare_all();
        }
    }
    pair.compare_all();
    println!(
        "creates, removes, writes and wstats: {:?}, too full: {}, most files: {most}",
        pair.granted, pair.full
    );
    assert!(pair.granted.iter().all(|&count| count as u64 >= steps / 100));
    pair.full
}

/// Each disk is a test, so that they run side by side.
#[test]
fn random_changes_to_a_large_disk_do_what_they_do_in_memory() {
    let seed = rounds("DISKFS_SEED", 1, 1);
    assert_eq!(run(6000, seed, rounds("DISKFS_STEPS", 200_000, 150) / 2), 0);
}

#[test]
fn random_changes_to_a_small_disk_do_what_they_do_in_memory() {
    let seed = rounds("DISKFS_SEED", 1, 1);
    assert!(run(110, seed, rounds("DISKFS_STEPS", 200_000, 150) / 2) > 0 || cfg!(miri));
}
