//! Cuts between every two writes, and in them between the sectors.  A sector that the cut tears
//! has the old contents, so it is the same as a cut before it.

use super::*;
use ninep::DMTMP;
use std::println;
use std::rc::Rc;

/// Every how many cuts are looked at.
const CUTS: usize = if cfg!(miri) { 20 } else { 1 };

/// One change, by the path of its file.
#[derive(Clone, Debug)]
enum Op {
    Create(String, u32),
    /// The offset, how many bytes, and the byte to write.
    Write(String, u64, usize, u8),
    SetLen(String, u64),
    Remove(String),
    /// The new name, and a new length.
    Wstat(String, String, Option<u64>),
}

use Op::*;

fn split(path: &str) -> (&str, &str) {
    path.rsplit_once('/').unwrap()
}

fn dir_of(fs: &mut Fs<Disk>, path: &str) -> Id {
    let (dir, _) = split(path);
    if dir.is_empty() { ROOT } else { find(fs, dir) }
}

impl Op {
    fn apply(&self, fs: &mut Fs<Disk>) -> Result<(), &'static str> {
        match self {
            Create(path, mode) => {
                let dir = dir_of(fs, path);
                fs.create(dir, split(path).1, *mode, BY).map(|_| ())
            }
            Write(path, offset, len, byte) => {
                let id = find(fs, path);
                fs.write(id, *offset, &vec![*byte; *len], BY)
            }
            SetLen(path, len) => {
                let id = find(fs, path);
                fs.set_len(id, *len, BY)
            }
            Remove(path) => {
                let id = find(fs, path);
                fs.remove(id, BY)
            }
            Wstat(path, name, len) => {
                let id = find(fs, path);
                let length = len.unwrap_or(u64::MAX);
                fs.wstat(id, &Stat { name, length, ..Stat::unchanged() }, BY)
            }
        }
    }

    /// Do to `files` what the change does to a file system.
    fn apply_to_files(&self, files: &mut Files) {
        let mut resize = |path: &String, len: u64| {
            files.get_mut(path).unwrap().as_mut().unwrap().resize(len as usize, 0)
        };
        match self {
            Create(path, mode) => {
                let data = if mode & DMDIR != 0 { None } else { Some(Vec::new()) };
                files.insert(path.clone(), data);
            }
            Write(path, offset, len, byte) => {
                let data = files.get_mut(path).unwrap().as_mut().unwrap();
                let start = *offset as usize;
                data.resize(data.len().max(start + len), 0);
                data[start..start + len].fill(*byte);
            }
            SetLen(path, len) => resize(path, *len),
            Remove(path) => {
                files.remove(path);
            }
            Wstat(path, _, len) => {
                if let Some(len) = len {
                    resize(path, *len);
                }
                let data = files.remove(path).unwrap();
                files.insert(self.new_path(), data);
            }
        }
    }

    fn path(&self) -> &str {
        match self {
            Create(path, _) | Write(path, ..) | SetLen(path, _) | Remove(path) => path,
            Wstat(path, ..) => path,
        }
    }

    fn new_path(&self) -> String {
        match self {
            Wstat(path, name, _) => format!("{}/{name}", split(path).0),
            _ => self.path().to_string(),
        }
    }

    /// Fail unless `now` is what a cut in the change may leave of `old` and `new`, and
    /// every other file is as it was.
    fn check(&self, old: &Files, new: &Files, now: &Files) {
        let mut names = [self.path().to_string(), self.new_path()].to_vec();
        names.dedup();
        for (path, data) in old {
            assert!(names.contains(path) || now.get(path) == Some(data), "{self:?}: {path}");
        }
        for path in now.keys() {
            assert!(names.contains(path) || old.contains_key(path), "{self:?}: {path}");
        }
        let mut found = names.iter().filter_map(|path| now.get(path));
        match self {
            Create(path, _) | Remove(path) => {
                let is_known = now.get(path) == old.get(path) || now.get(path) == new.get(path);
                assert!(is_known, "{self:?}");
            }
            _ => {
                let old = old[self.path()].as_ref();
                let new = new[&self.new_path()].as_ref();
                let now = found.next().expect("the file is there").as_ref();
                assert!(found.next().is_none(), "{self:?}: two names");
                match (old, new, now) {
                    (Some(old), Some(new), Some(now)) => self.check_data(old, new, now),
                    _ => assert!(old.is_none() && new.is_none() && now.is_none()),
                }
            }
        }
    }

    fn check_data(&self, old: &[u8], new: &[u8], now: &[u8]) {
        if now.len() == new.len() && now.len() != old.len() {
            assert!(now == new, "{self:?}: the length is new and the data is not");
            return;
        }
        assert_eq!(now.len(), old.len(), "{self:?}");
        for (index, now) in now.chunks(SECTOR).enumerate() {
            let is_part_of =
                |data: &[u8]| data.get(index * SECTOR..).is_some_and(|data| data.starts_with(now));
            assert!(is_part_of(old) || is_part_of(new), "{self:?}: sector {index}");
        }
    }
}

/// The writes `log` to `disk` with the steps of each.
pub(super) fn in_steps(disk: &Disk, log: Vec<disk::Write>) -> Vec<disk::Write> {
    let mut disk = disk.clone();
    let mut all = Vec::new();
    let mut random = Random::new(log.len() as u64);
    for (at, data) in log {
        let steps = steps(&disk.block(at), &data, &mut random);
        all.extend(steps.into_iter().map(|step| (at, Rc::new(step))));
        disk.set(&(at, data));
    }
    all
}

/// Cut `ops`, done to `disk`, after every write and in it, and give how many cuts that made.
fn cut_everywhere(disk: Disk, ops: &[Op]) -> usize {
    let mut fs = Fs::mount(disk.clone()).unwrap();
    let mut files = all_files(&mut fs);
    let mut disk = disk;
    let mut cuts = 0_usize;
    for op in ops {
        fs.dev.log = Some(Vec::new());
        let old = files.clone();
        match op.apply(&mut fs) {
            Ok(()) => op.apply_to_files(&mut files),
            Err(ERR_FULL) => assert_eq!(fs.dev.log, Some(vec![]), "{op:?}"),
            Err(err) => panic!("{op:?}: {err}"),
        }
        for write in in_steps(&disk, fs.dev.log.take().unwrap()) {
            if cuts.is_multiple_of(CUTS) {
                check_cut(&disk, op, &old, &files);
            }
            disk.set(&write);
            cuts += 1;
        }
        assert!(disk.is_like(&fs.dev));
        if CUTS == 1 {
            assert_clean(&mut fs);
            let mut whole = Fs::mount(disk.clone()).unwrap();
            assert!(all_files(&mut whole) == files, "{op:?}");
        }
    }
    cuts
}

/// Fail unless `disk`, cut in the change `op`, keeps the rules before a repair, after a
/// repair cut after any of its writes, and after a repair, and can then be used.
fn check_cut(disk: &Disk, op: &Op, old: &Files, new: &Files) {
    let mut disk = disk.clone();
    let (found, _) = check_disk(&mut disk);
    let is_known = |finding: &Finding| {
        matches!(
            finding,
            Finding::UnusedBlock { .. } | Finding::LostFile { .. } | Finding::PastEnd { .. }
        )
    };
    assert!(found.iter().all(is_known), "{op:?}: {found:?}");
    let mut before = Fs::mount(disk.clone()).unwrap();
    op.check(old, new, &all_files(&mut before));

    let mut repaired = disk.clone();
    repaired.log = Some(Vec::new());
    repair_disk(&mut repaired).unwrap();
    for write in in_steps(&disk, repaired.log.take().unwrap()) {
        disk.set(&write);
        let mut again = disk.clone();
        repair_disk(&mut again).unwrap();
        assert_eq!(check_disk(&mut again).0, []);
        assert!(again.is_like(&repaired), "{op:?}");
    }
    assert!(disk.is_like(&repaired));

    let mut fs = Fs::mount(repaired).unwrap();
    assert_clean(&mut fs);
    let mut now = all_files(&mut fs);
    op.check(old, new, &now);
    if let Ok(id) = fs.create(ROOT, "after", 0o600, BY) {
        now.insert("/after".to_string(), Some(Vec::new()));
        if fs.write(id, 0, &[0xaa; 3 * BLOCK], BY).is_ok() {
            now.insert("/after".to_string(), Some(vec![0xaa; 3 * BLOCK]));
        }
    }
    assert!(all_files(&mut fs) == now, "{op:?}");
    assert_clean(&mut fs);
}

/// A disk with files, whose first free blocks have the bytes of one that was removed.
fn used_disk(blocks: u32) -> Disk {
    let mut fs = new_fs(blocks);
    let dirty = add(&mut fs, "dirty", &[0xee; 30 * BLOCK]);
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    for (name, len) in [("small", 100), ("large", 14 * BLOCK + 7)] {
        let id = fs.create(dir, name, 0o644, BY).unwrap();
        fs.write(id, 0, &vec![name.len() as u8; len], BY).unwrap();
    }
    fs.remove(dirty, BY).unwrap();
    fs.dev
}

fn op_path(name: &str) -> String {
    format!("/{name}")
}

#[test]
fn a_cut_in_a_create_or_remove_leaves_all_other_files() {
    let mut ops = Vec::new();
    for index in 0..17 {
        ops.push(Create(format!("/file{index}"), 0o644));
    }
    ops.extend([
        Create(op_path("new"), DMDIR | 0o755),
        Create(op_path("new/first"), 0o644),
        Create(op_path("new/dir"), DMDIR | 0o755),
        Remove(op_path("new/first")),
        Remove(op_path("new/dir")),
        Remove(op_path("new")),
        Remove(op_path("file0")),
        Create(op_path("again"), 0o644),
        Remove(op_path("dir/small")),
        Remove(op_path("dir/large")),
        Remove(op_path("dir")),
    ]);
    assert!(cut_everywhere(used_disk(200), &ops) > 80);
}

#[test]
fn a_cut_in_a_write_leaves_old_or_new_bytes() {
    let block = BLOCK as u64;
    let write = |offset, len, byte| Write(op_path("file"), offset, len, byte);
    let ops = [
        Create(op_path("file"), 0o644),
        write(0, 100, 1),
        write(50, 100, 2),
        write(100, 2 * BLOCK, 3),
        write(5, 2 * BLOCK, 4),
        write(3 * block + 9, 10, 5),
        write(11 * block, BLOCK, 6),
        write(12 * block, BLOCK, 7),
        write(5 * block, 9 * BLOCK, 8),
        write(16 * block + 1, 1, 9),
        write(14 * block + 3, 9, 9),
        write(1036 * block - 5, 10, 10),
        write(1036 * block + 100, BLOCK, 11),
        write((1036 + 1024) * block - 1, 2, 12),
        SetLen(op_path("file"), 1037 * block),
        SetLen(op_path("file"), 1036 * block + 1),
        SetLen(op_path("file"), 1036 * block),
        SetLen(op_path("file"), 13 * block + 1),
        write(14 * block, 1, 13),
        SetLen(op_path("file"), 12 * block),
        write(12 * block, 1, 14),
        SetLen(op_path("file"), 4097),
        SetLen(op_path("file"), 9000),
        write(0, 20 * BLOCK, 15),
        SetLen(op_path("file"), 0),
    ];
    let is_near =
        |op: &&Op| !matches!(op, Write(_, offset, ..) | SetLen(_, offset) if *offset > 100 * block);
    let near: Vec<_> = ops.iter().filter(is_near).cloned().collect();
    let ops = if cfg!(miri) { &near[..] } else { &ops[..] };
    assert!(cut_everywhere(used_disk(200), ops) > 50);
}

#[test]
fn a_cut_in_a_rename_leaves_one_name() {
    let wstat = |path, name: &str, len| Wstat(op_path(path), name.to_string(), len);
    let ops = [
        wstat("dir/large", "big", None),
        wstat("dir/big", "a much longer name than it had before", Some(5000)),
        wstat("dir/a much longer name than it had before", "x", Some(20_000)),
        Create(op_path("empty"), DMDIR | 0o755),
        wstat("empty", "moved", None),
    ];
    assert!(cut_everywhere(used_disk(200), &ops) > 10);
}

/// The longest names, in every slot of two blocks.
#[test]
fn a_cut_while_long_names_come_and_go_leaves_the_others() {
    let long = |index: u32, byte: &str| format!("/{index:02}{}", byte.repeat(NAME_MAX - 2));
    let count = if cfg!(miri) { 3 } else { 2 * crate::layout::SLOTS };
    let ops: Vec<_> = (0..count)
        .map(|index| Create(long(index, "a"), 0o600))
        .chain((0..count).map(|index| {
            let name = long(index, "b");
            Wstat(long(index, "a"), name[1..].to_string(), None)
        }))
        .chain((0..count).map(|index| Remove(long(index, "b"))))
        .collect();
    assert!(cut_everywhere(new_fs(100).dev, &ops) > ops.len());
}

/// A directory with more blocks than its inode points to.
#[test]
fn a_cut_while_a_large_directory_grows_leaves_its_files() {
    if cfg!(miri) {
        return;
    }
    let count = 12 * crate::layout::SLOTS;
    let mut fs = new_fs(1000);
    for index in 0..count - 1 {
        fs.create(ROOT, &format!("f{index}"), 0o600, BY).unwrap();
    }
    let ops: Vec<_> = (0..count + 2)
        .skip(count as usize - 1)
        .map(|index| Create(format!("/f{index}"), 0o600))
        .chain([Remove(op_path("f3")), Create(op_path("last"), 0o600)])
        .chain((0..15).map(|index| Create(format!("/g{index}"), 0o600)))
        .collect();
    assert!(cut_everywhere(fs.dev, &ops) > 50);
}

/// A change to a tree with `files`, whose result is known.
fn random_op(random: &mut Random, files: &Files, step: usize) -> Op {
    let paths = |is_dir: bool| -> Vec<&String> {
        files.iter().filter(|(_, data)| data.is_none() == is_dir).map(|(path, _)| path).collect()
    };
    let (dirs, plain) = (paths(true), paths(false));
    let root = String::new();
    let dir = if dirs.is_empty() || random.below(2) == 0 { &root } else { random.pick(&dirs) };
    let name = format!("n{step}");
    let is_empty = |path: &&String| !files.keys().any(|other| split(other).0 == *path);
    let mut spare: Vec<_> = dirs.iter().copied().filter(is_empty).collect();
    spare.extend(&plain);
    match random.below(12) {
        0..=2 if files.len() < 30 => Create(format!("{dir}/{name}"), 0o644),
        3 => Create(format!("{dir}/{name}"), DMDIR | 0o755),
        4 | 5 if !spare.is_empty() => Remove(random.pick(&spare).clone()),
        6 if !spare.is_empty() => Wstat(random.pick(&spare).clone(), name, None),
        _ if plain.is_empty() => Create(format!("{dir}/{name}"), 0o644),
        7 => Wstat(random.pick(&plain).clone(), name, Some(random.below(80_000))),
        8 => SetLen(random.pick(&plain).clone(), random.below(80_000)),
        _ => {
            let len = 1 + random.pick(&[10, 5000, 20_000]) * random.below(3) as usize;
            let byte = 1 + (step % 200) as u8;
            Write(random.pick(&plain).clone(), random.below(60_000), len, byte)
        }
    }
}

#[test]
fn a_cut_anywhere_in_random_changes_keeps_the_rules() {
    let first = rounds("DISKFS_SEED", 1, 1);
    let mut cuts = 0;
    for seed in first..first + rounds("DISKFS_CRASHES", 12, 1) {
        println!("seed {seed}");
        let mut random = Random::new(seed);
        let disk = used_disk(random.pick(&[70, 90, 300]));
        let mut fs = Fs::mount(disk.clone()).unwrap();
        let mut files = all_files(&mut fs);
        let mut ops = Vec::new();
        for step in 0..if cfg!(miri) { 4 } else { 60 } {
            let op = random_op(&mut random, &files, step);
            match op.apply(&mut fs) {
                Ok(()) => op.apply_to_files(&mut files),
                Err(err) => assert_eq!(err, ERR_FULL, "{op:?}"),
            }
            ops.push(op);
        }
        cuts += cut_everywhere(disk, &ops);
    }
    println!("{cuts} cuts");
}

#[test]
fn a_cut_in_a_format_leaves_no_file_system_or_an_empty_one() {
    let mut disk = used_disk(100);
    let mut cut = disk.clone();
    disk.log = Some(Vec::new());
    let time = 7;
    format(&mut disk, By { time, ..BY }).unwrap();
    let writes = disk.log.take().unwrap();
    for (index, write) in writes.iter().enumerate() {
        cut.set(write);
        let mut found = cut.clone();
        match Fs::mount(cut.clone()) {
            Ok(mut fs) if index == 0 => assert!(!all_files(&mut fs).is_empty()),
            Ok(mut fs) => {
                assert!(index + 2 >= writes.len());
                assert!(all_files(&mut fs).is_empty());
                repair_disk(&mut found).unwrap();
                assert!(found.is_like(&disk));
            }
            Err(err) => {
                assert_eq!(err, ERR_FORMAT);
                assert!((1..writes.len() - 2).contains(&index));
            }
        }
    }
    assert!(cut.is_like(&disk));
}

#[test]
fn a_disk_that_fails_to_write_is_left_as_by_a_cut() {
    let op = Write(op_path("dir/large"), 5000, 60_000, 9);
    let disk = used_disk(200);
    let mut fs = Fs::mount(disk.clone()).unwrap();
    let old = all_files(&mut fs);
    let mut new = old.clone();
    op.apply_to_files(&mut new);
    for writes in (0..).step_by(CUTS) {
        let mut fs = Fs::mount(disk.clone()).unwrap();
        fs.dev.writes_left = writes;
        if op.apply(&mut fs).is_ok() {
            assert!(writes > 15 || cfg!(miri));
            break;
        }
        fs.dev.writes_left = usize::MAX;
        assert_eq!(fs.create(ROOT, "x", 0, BY), Err(ERR_STOPPED));
        let small = find(&mut fs, "/dir/small");
        assert_eq!(fs.set_len(small, 0, BY), Err(ERR_STOPPED));
        check_cut(&fs.dev, &op, &old, &new);
    }
}

/// Wherever a file is cut off while another takes its place, as `libr9` does it, its name leads to
/// the old one or the new one once the disk is repaired and settled.
#[test]
fn a_cut_while_a_file_is_replaced_leaves_the_old_or_the_new_one() {
    let wstat = |path, name: &str| Wstat(op_path(path), name.to_string(), None);
    let (old, new, len) = ("dir/large", "dir/large.~7.0", 9 * BLOCK + 5);
    let ops = [
        Create(op_path(new), 0o644),
        Write(op_path(new), 0, 5 * BLOCK, 9),
        Write(op_path(new), 5 * BLOCK as u64, 4 * BLOCK + 5, 9),
        wstat(old, "large.~old"),
        wstat(new, "large"),
        Remove(op_path("dir/large.~old")),
    ];
    let mut fs = Fs::mount(used_disk(200)).unwrap();
    let before = all_files(&mut fs)[&op_path(old)].clone();
    let after = Some(vec![9; len]);
    let mut disk = fs.dev.clone();
    let (mut settled, mut found) = (0, [0; 2]);
    for op in &ops {
        fs.dev.log = Some(Vec::new());
        op.apply(&mut fs).unwrap();
        for write in in_steps(&disk, fs.dev.log.take().unwrap()) {
            disk.set(&write);
            let mut cut = disk.clone();
            repair_disk(&mut cut).unwrap();
            let aside = check_disk(&mut cut).1.aside;
            let mut cut = Fs::mount(cut).unwrap();
            let mut names = Vec::new();
            if !aside.is_empty() {
                cut.settle(&aside, BY, |settled| names.push(format!("{settled:?}"))).unwrap();
            }
            assert!(names.iter().all(|name| name == "Back(\"large\")") && names.len() < 2);
            settled += names.len();
            assert_clean(&mut cut);
            let now = all_files(&mut cut)[&op_path(old)].clone();
            assert!(now == before || now == after, "{op:?}");
            found[usize::from(now == after)] += 1;
        }
    }
    assert!(settled > 0 && found[0] > 0 && found[1] > 0, "{settled} {found:?}");
}

/// A new file as `libr9` makes it, with the mark until it has its name: wherever that is cut off, the
/// name leads to the old one or the new one, whole, once the disk is repaired and settled, and the
/// new one is under no other name.
#[test]
fn a_cut_leaves_no_unfinished_file() {
    const NEW: &str = "/dir/large.~7.0";
    let step = |fs: &mut Fs<Disk>, step: usize| {
        let dir = find(fs, "/dir");
        let id = |fs: &mut Fs<Disk>, path| find(fs, path);
        let (old, unchanged) = ("/dir/large", Stat::unchanged());
        match step {
            0 => fs.create(dir, "large.~7.0", DMTMP | 0o644, BY).map(drop),
            1..=3 => {
                let new = id(fs, NEW);
                let at = (step - 1) * 3 * BLOCK;
                fs.write(new, at as u64, &[9; 3 * BLOCK], BY).map(drop)
            }
            4 => {
                let old = id(fs, old);
                fs.wstat(old, &Stat { name: "large.~old", ..unchanged }, BY)
            }
            5 => {
                let new = id(fs, NEW);
                fs.wstat(new, &Stat { name: "large", mode: 0o640, ..unchanged }, BY)
            }
            _ => {
                let old = id(fs, "/dir/large.~old");
                fs.remove(old, BY)
            }
        }
    };
    let mut fs = Fs::mount(used_disk(200)).unwrap();
    let before = all_files(&mut fs)["/dir/large"].clone();
    let after = Some(vec![9; 9 * BLOCK]);
    let mut disk = fs.dev.clone();
    let (mut back, mut removed, mut is_marked, mut found) = (0, 0, 0, [0; 2]);
    for at in 0..7 {
        fs.dev.log = Some(Vec::new());
        step(&mut fs, at).unwrap();
        for write in in_steps(&disk, fs.dev.log.take().unwrap()) {
            disk.set(&write);
            let mut cut = disk.clone();
            repair_disk(&mut cut).unwrap();
            let aside = check_disk(&mut cut).1.aside;
            let mut cut = Fs::mount(cut).unwrap();
            let is_put_aside = !all_files(&mut cut).contains_key("/dir/large");
            let mut done = [0; 2];
            cut.settle(&aside, BY, |settled| match settled {
                Settled::Back(name) => {
                    assert_eq!(name, "large");
                    done[0] += 1;
                }
                Settled::Removed(name) => {
                    assert_eq!(name, "large.~7.0");
                    done[1] += 1;
                }
                Settled::Kept(name) => panic!("{name} was kept"),
            })
            .unwrap();
            assert_eq!(done[0] == 1, is_put_aside, "step {at}");
            (back, removed) = (back + done[0], removed + done[1]);
            assert_clean(&mut cut);
            let files = all_files(&mut cut);
            let now = files["/dir/large"].clone();
            assert!(now == before || now == after, "step {at}");
            assert!(at < 5 || is_put_aside || now == after, "step {at}");
            assert!(!files.contains_key(NEW), "step {at}");
            found[usize::from(now == after)] += 1;
            let id = find(&mut cut, "/dir/large");
            with_stat(&mut cut, id, |stat| is_marked += usize::from(stat.mode & DMTMP != 0));
        }
    }
    assert!(back > 0 && removed > back && is_marked == 1, "{back} {removed} {is_marked}");
    assert!(found[0] > 0 && found[1] > 0, "{found:?}");
    let id = find(&mut fs, "/dir/large");
    with_stat(&mut fs, id, |stat| assert_eq!(stat.mode, 0o640));
}

/// When the mark can't be taken off once the name is written, that is an error, and the file has the
/// name and all its bytes.  The old one can't take the name back.
#[test]
fn a_name_whose_mark_stays_is_an_error() {
    let mut fs = new_fs(100);
    add(&mut fs, "file.~old", b"old");
    let id = fs.create(ROOT, "file.~7.0", DMTMP | 0o644, BY).unwrap();
    fs.write(id, 0, b"new", BY).unwrap();
    let wanted = Stat { name: "file", mode: 0o644, ..Stat::unchanged() };
    fs.dev.writes_left = 1;
    assert!(fs.wstat(id, &wanted, BY).is_err());
    fs.dev.writes_left = usize::MAX;
    let old = find(&mut fs, "/file.~old");
    assert!(fs.wstat(old, &Stat { name: "file", ..Stat::unchanged() }, BY).is_err());
    let mut fs = Fs::mount(fs.dev.clone()).unwrap();
    let aside = check_disk(&mut fs.dev).1.aside;
    fs.settle(&aside, BY, |settled| panic!("{settled:?}")).unwrap();
    let files = all_files(&mut fs);
    assert_eq!(
        (&files["/file"], &files["/file.~old"]),
        (&Some(b"new".to_vec()), &Some(b"old".to_vec()))
    );
    with_stat(&mut fs, id, |stat| assert_eq!(stat.mode, DMTMP | 0o644));
}

/// Only a file with both, the mark and the form of the name, is removed, and only if there is a
/// file of the name that it was to get.
#[test]
fn settling_removes_only_what_has_the_mark_and_the_name() {
    let mut fs = new_fs(100);
    let names = [
        "a.~1.2.~30.4",
        "a.~1.2",
        "a.~.2",
        "a.~1.",
        "a.~1",
        "a.~1.2.3",
        "a.~1.x",
        ".~1.2",
        "a~1.2",
        "a.~1.2 ",
        "a.~+1.2",
        "plain",
        "a.~old.~1",
    ];
    for name in names {
        fs.create(ROOT, name, DMTMP | 0o644, BY).unwrap();
    }
    for name in ["a", "a.~1.2", "a.~1.2.~30.4", "b.~1.2", "b", "c"] {
        if fs.walk(ROOT, name).is_err() {
            fs.create(ROOT, name, 0o644, BY).unwrap();
        }
    }
    fs.create(ROOT, "gone.~1.2", DMTMP | 0o644, BY).unwrap();
    fs.create(ROOT, "d", 0o644, BY).unwrap();
    fs.create(ROOT, "d.~1.2", DMDIR | DMTMP | 0o755, BY).unwrap();
    let mut gone = Vec::new();
    let aside = check_disk(&mut fs.dev).1.aside;
    fs.settle(&aside, BY, |settled| gone.push(format!("{settled:?}"))).unwrap();
    assert_eq!(gone, ["Removed(\"a.~1.2.~30.4\")", "Removed(\"a.~1.2\")", "Kept(\"gone.~1.2\")"]);
    assert_eq!(all_files(&mut fs).len(), names.len() - 2 + 7);
    assert_clean(&mut fs);
}

/// A whole copy that was kept, as nothing had its name, is there at the next start too, when the
/// name has been used again.
#[test]
fn a_copy_that_was_kept_stays() {
    let mut fs = new_fs(100);
    let id = fs.create(ROOT, "f.~7.1", DMTMP | 0o644, BY).unwrap();
    fs.write(id, 0, b"the only copy", BY).unwrap();
    for said in [&["Kept(\"f.~7.1\")"][..], &[]] {
        let aside = check_disk(&mut fs.dev).1.aside;
        let mut settled = Vec::new();
        fs.settle(&aside, BY, |what| settled.push(format!("{what:?}"))).unwrap();
        assert_eq!(settled, said);
        assert_eq!(all_files(&mut fs)["/f.~7.1"], Some(b"the only copy".to_vec()));
        assert_eq!(with_stat(&mut fs, id, |stat| stat.mode), 0o644);
        if !said.is_empty() {
            add(&mut fs, "f", b"short");
        }
    }
}

/// Unless a file is one to be removed before or after a wstat, no cut in that has it removed, with
/// every mix of names, marks and lengths, and there are the files whose names it could want.
#[test]
fn a_cut_in_a_wstat_never_leaves_a_file_to_be_removed() {
    let names = ["f", "g", "f.~1.2", "g.~3.4", "f.~old"];
    let is_doomed = |name, mark| unfinished(name).is_some() && mark != 0;
    let pairs = names.iter().flat_map(|from| names.iter().map(move |to| (*from, *to)));
    let marks = [(0, 0), (0, DMTMP), (DMTMP, 0), (DMTMP, DMTMP)];
    for ((from, to), (before, after)) in pairs.flat_map(|pair| marks.map(|marks| (pair, marks))) {
        if is_doomed(from, before) || is_doomed(to, after) {
            continue;
        }
        for length in [u64::MAX, 0, 3, 9000] {
            let mut fs = new_fs(100);
            let others = ["f", "g"].iter().filter(|name| **name != from && **name != to);
            let count = 1 + others.map(|name| add(&mut fs, name, b"other")).count();
            let id = fs.create(ROOT, from, before | 0o644, BY).unwrap();
            fs.write(id, 0, b"the text", BY).unwrap();
            let mut disk = fs.dev.clone();
            fs.dev.log = Some(Vec::new());
            let wanted = Stat { name: to, mode: after | 0o600, length, ..Stat::unchanged() };
            fs.wstat(id, &wanted, BY).unwrap();
            for write in in_steps(&disk, fs.dev.log.take().unwrap()) {
                disk.set(&write);
                let mut cut = disk.clone();
                repair_disk(&mut cut).unwrap();
                let aside = check_disk(&mut cut).1.aside;
                let mut cut = Fs::mount(cut).unwrap();
                cut.settle(&aside, BY, |_| {}).unwrap();
                let left = all_files(&mut cut).len();
                assert_eq!(left, count, "{from} {before:x} to {to} {after:x}, {length}");
            }
        }
    }
}

/// Only a file that nothing has taken the place of is given its name back.
#[test]
fn settling_changes_no_other_name() {
    let mut fs = new_fs(100);
    for name in ["both", "both.~old", "alone.~old", ".~old", "other.~older"] {
        add(&mut fs, name, name.as_bytes());
    }
    fs.create(ROOT, "dir.~old", DMDIR | 0o755, BY).unwrap();
    let mut names = Vec::new();
    let aside = check_disk(&mut fs.dev).1.aside;
    fs.settle(&aside, BY, |settled| names.push(format!("{settled:?}"))).unwrap();
    assert_eq!(names, ["Back(\"alone\")"]);
    let mut left: Vec<_> = all_files(&mut fs).into_keys().collect();
    left.sort();
    assert_eq!(left, ["/.~old", "/alone", "/both", "/both.~old", "/dir.~old", "/other.~older"]);
}

/// Files are found in as many directories as there may be, and few blocks are read for few.
#[test]
fn settling_reaches_every_directory() {
    for count in [1, 8, 9, 40] {
        let mut fs = new_fs(400);
        for index in 0..count {
            let dir = fs.create(ROOT, &format!("d{index}"), DMDIR | 0o755, BY).unwrap();
            fs.create(dir, "f.~old", 0o644, BY).unwrap();
        }
        let aside = check_disk(&mut fs.dev).1.aside;
        assert_eq!(aside.dirs().is_some(), count <= 8);
        let mut settled = 0;
        fs.settle(&aside, BY, |_| settled += 1).unwrap();
        assert_eq!(settled, count);
        assert!((0..count).all(|index| all_files(&mut fs).contains_key(&format!("/d{index}/f"))));
    }
}

/// Whatever a cut leaves of a [`Fs::settle`], the next one ends as if nothing had been cut, also when
/// that is cut again, and no file that is the only one of its name's family ever goes.
#[test]
fn a_cut_in_a_settle_changes_nothing() {
    let family = [
        ("f", 0),
        ("f.~old", 0),
        ("f.~old", DMTMP),
        ("f.~7.0", DMTMP),
        ("f.~8.0", DMTMP),
        ("f.~9.0", 0),
    ];
    for order in [false, true] {
        for set in 1..1_usize << family.len() {
            let mut files: Vec<_> = family
                .iter()
                .enumerate()
                .filter(|(at, _)| set >> at & 1 != 0)
                .map(|(_, file)| *file)
                .collect();
            if files.iter().filter(|(name, _)| *name == "f.~old").count() > 1 {
                continue;
            }
            if order {
                files.reverse();
            }
            let mut fs = new_fs(100);
            for (name, mode) in &files {
                let id = fs.create(ROOT, name, mode | 0o644, BY).unwrap();
                fs.write(id, 0, name.as_bytes(), BY).unwrap();
            }
            let settle = |mut disk: Disk, is_logged: bool| {
                repair_disk(&mut disk).unwrap();
                let aside = check_disk(&mut disk).1.aside;
                let mut fs = Fs::mount(disk).unwrap();
                let before = fs.dev.clone();
                fs.dev.log = is_logged.then(Vec::new);
                fs.settle(&aside, BY, |_| {}).unwrap();
                let writes = fs.dev.log.take().unwrap_or_default();
                let mut states = Vec::new();
                for (name, _) in list(&mut fs, ROOT, 8192) {
                    let id = find(&mut fs, &format!("/{name}"));
                    let text = contents(&mut fs, id);
                    states.push((name, text, with_stat(&mut fs, id, |stat| stat.mode)));
                }
                states.sort();
                (states, before, writes)
            };
            let (want, mut disk, writes) = settle(fs.dev.clone(), true);
            let has = |text: &str| want.iter().any(|(_, held, _)| held == text.as_bytes());
            let olds = files.iter().any(|(name, _)| ["f", "f.~old"].contains(name));
            for (name, mode) in &files {
                assert!(has(name) || olds && *mode != 0 && *name != "f.~old", "{files:?}: {name}");
            }
            for write in in_steps(&disk.clone(), writes) {
                disk.set(&write);
                let (now, mut again, writes) = settle(disk.clone(), true);
                assert_eq!(now, want, "{files:?}");
                for write in in_steps(&again.clone(), writes) {
                    again.set(&write);
                    assert_eq!(settle(again.clone(), false).0, want, "{files:?}, twice");
                }
            }
        }
    }
}

/// A flush that failed may have lost a write for good, so a later one that works says nothing of it.
#[test]
fn a_flush_that_failed_is_never_made_good() {
    let mut fs = new_fs(100);
    let id = fs.create(ROOT, "f.~7.0", DMTMP | 0o644, BY).unwrap();
    fs.dev.is_flush_failing = true;
    let wanted = Stat { name: "f", mode: 0o644, ..Stat::unchanged() };
    assert!(fs.wstat(id, &wanted, BY).is_err());
    assert_eq!(find(&mut fs, "/f"), id);
    fs.dev.is_flush_failing = false;
    assert!(fs.wstat(id, &Stat::unchanged(), BY).is_err());
}

/// When a rename fails at any of its writes, so does the wstat after it that changes nothing, also
/// when the disk works again, and one of the writes leaves the new name.
#[test]
fn a_name_whose_write_failed_is_never_made_good() {
    let mut placed = 0;
    for left in 0..3 {
        let mut fs = new_fs(100);
        let id = add(&mut fs, "f.~7.0", b"the text");
        fs.dev.writes_left = left;
        assert!(fs.wstat(id, &Stat { name: "f", ..Stat::unchanged() }, BY).is_err());
        placed += usize::from(all_files(&mut fs).contains_key("/f"));
        fs.dev.writes_left = usize::MAX;
        assert!(fs.wstat(id, &Stat::unchanged(), BY).is_err());
    }
    assert_eq!(placed, 1);
}
