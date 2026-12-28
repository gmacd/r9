//! Disks with anything on them.  The disk of the tests fails on a block that is not
//! there, and on more reads than there can be.

use super::*;
use crate::layout::{BITMAP, FILE_BLOCKS, get, put};
use std::println;

/// A disk with files of every kind of pointer, and the blocks that are of interest.
fn base_disk() -> (Disk, Vec<u32>) {
    let mut fs = new_fs(120);
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let sub = fs.create(dir, "sub", DMDIR | 0o755, BY).unwrap();
    for index in 0..17 {
        fs.create(sub, &format!("file{index}"), 0o600, BY).unwrap();
    }
    add(&mut fs, "small", b"small");
    add(&mut fs, "large", &[7; 20 * BLOCK]);
    let huge = add(&mut fs, "huge", b"x");
    fs.write(huge, 1035 * BLOCK as u64, &[1; 2 * BLOCK], BY).unwrap();
    fs.write(huge, (1036 + 1024) * BLOCK as u64, b"x", BY).unwrap();
    assert_clean(&mut fs);
    let layout = fs.layout();
    let used = (layout.data..layout.blocks - 1).filter(|&at| {
        let block = fs.dev.block(at);
        block != [0; BLOCK] && block[100..200] != [7; 100]
    });
    let used = (BITMAP..layout.data).chain(used).collect();
    (fs.dev, used)
}

/// Change a few numbers on `disk`, most of them to one that may lead astray.
fn mutate(random: &mut Random, disk: &mut Disk, places: &[u32]) {
    for _ in 0..1 + random.below(4) {
        let at = random.pick(places);
        match random.below(10) {
            0 => {
                let other = disk.block(random.pick(places));
                disk.change(at, |block| *block = other);
            }
            1 => {
                let start = random.below(BLOCK as u64) as usize;
                let byte = random.below(256) as u8;
                disk.change(at, |block| block[start] = byte);
            }
            _ => {
                let count = disk.count() as u64;
                let block = disk.block(at);
                let used: Vec<_> = (0..BLOCK / 4).filter(|&at| get(&block, 4 * at) != 0).collect();
                let word = if used.is_empty() || random.below(4) == 0 {
                    random.below(BLOCK as u64 / 4) as usize
                } else {
                    random.pick(&used)
                };
                let value = match random.below(6) {
                    0 => random.pick(&[0, 1, 2, u32::MAX, 1 << 31, 1 << 31 | 0o755, 4096]),
                    1 => (count - 1 + random.below(3)) as u32,
                    2 | 3 => random.below(count) as u32,
                    4 => get(&block, 4 * word) ^ 1 << random.below(32),
                    _ => random.below(1 << 32) as u32,
                };
                disk.change(at, |block| put(block, 4 * word, value));
            }
        }
    }
}

/// Do everything there is to do with the disk, and give whether the check found nothing
/// that cannot be repaired.
fn use_disk(disk: &Disk) -> bool {
    let mut disk = disk.clone();
    let Ok(len) = scratch_len(&mut disk) else {
        assert!(Fs::mount(disk).is_err());
        return false;
    };
    let layout = Layout::new(crate::layout::get(&disk.block(1), 16)).unwrap();
    let limit = 10 + 8 * layout.inodes as u64 + 20 * layout.blocks as u64;
    disk.reads_left = limit;
    let (found, summary) = check_disk(&mut disk);
    assert!(found.len() < 1000 + 20 * layout.blocks as usize);
    disk.reads_left = 3 * limit;
    let repaired = check_repair(&mut disk, len);
    assert_eq!(repaired.is_ok(), summary.damage == 0);

    let mut fs = Fs::mount(disk).unwrap();
    use_files(&mut fs, repaired.is_ok());
    repaired.is_ok()
}

fn check_repair(disk: &mut Disk, len: usize) -> Result<Summary, &'static str> {
    let mut scratch = vec![0; len];
    let summary = repair(disk, &mut scratch, |_| ())?;
    assert_eq!(check_disk(disk).0, []);
    Ok(summary)
}

/// Read and then change every file that is found in the first directories.  Nothing may
/// fail for damage when the disk is `is_good`.
fn use_files(fs: &mut Fs<Disk>, is_good: bool) {
    const STEP: u64 = 4 * FILE_BLOCKS as u64;
    let mut ids = vec![ROOT];
    let mut at = 0;
    let check = |result: Result<(), &'static str>| {
        assert!(!is_good || result != Err(ERR_DAMAGED));
    };
    while at < ids.len() && ids.len() < 60 {
        let id = ids[at];
        at += 1;
        fs.dev.reads_left = STEP;
        let mut buf = [0; 600];
        check(fs.stat(id, &mut buf).map(|_| ()));
        check(fs.walk(id, "..").map(|_| ()));
        check(fs.walk(id, "sub").map(|_| ()));
        for offset in [0, 11, 12, 1035, 1036, 1036 + 1024, FILE_BLOCKS as u64 - 1] {
            check(fs.read(id, offset * BLOCK as u64 + 4000, &mut buf).map(|_| ()));
        }
        let mut from = 0;
        while let Ok((len, next)) = fs.read_dir(id, from, &mut buf) {
            assert!(next >= from);
            from = next;
            if len == 0 || ids.len() > 60 {
                break;
            }
            let mut rest = &buf[..len];
            while !rest.is_empty() {
                let (record, more) = rest.split_at(record_len(rest).unwrap());
                ids.push(Stat::decode(record).unwrap().qid.path);
                rest = more;
            }
        }
    }
    for (index, &id) in ids.iter().enumerate() {
        fs.dev.reads_left = STEP;
        check(fs.create(id, "new", 0o600, BY).map(|_| ()));
        check(fs.write(id, 11 * BLOCK as u64 + 9, &[3; 2 * BLOCK], BY));
        check(fs.write(id, 1036 * BLOCK as u64 - 9, &[3; 20], BY));
        let name = &format!("name{index}");
        let length = 1035 * BLOCK as u64;
        check(fs.wstat(id, &Stat { name, length, ..Stat::unchanged() }, BY));
        check(fs.wstat(id, &Stat { name, ..Stat::unchanged() }, BY));
        if index % 2 == 0 {
            check(fs.remove(id, BY));
        }
        check(fs.set_len(id, 3, BY));
    }
    if is_good {
        fs.dev.reads_left = u64::MAX;
        assert_clean(fs);
    }
}

#[test]
fn a_changed_disk_is_checked_and_used_without_harm() {
    let (base, places) = base_disk();
    let first = rounds("DISKFS_SEED", 1, 1);
    let mut good = 0;
    let count = rounds("DISKFS_FUZZ", 2000, 4);
    for seed in first..first + count {
        let mut random = Random::new(seed);
        let mut disk = base.clone();
        mutate(&mut random, &mut disk, &places);
        good += run_seed(seed, &disk) as u64;
    }
    println!("{good} of {count} could be repaired");
    assert!(cfg!(miri) || count < 1000 || (good > count / 20 && good < count * 19 / 20));
}

/// Only the superblocks are good.
#[test]
fn a_disk_of_noise_is_checked_and_used_without_harm() {
    let (base, _) = base_disk();
    let first = rounds("DISKFS_SEED", 1, 1);
    for seed in first..first + rounds("DISKFS_FUZZ", 2000, 4) / 4 {
        let mut random = Random::new(seed);
        let mut disk = base.clone();
        for at in BITMAP..disk.count() - 1 {
            let limit = random.pick(&[2, 256]);
            disk.change(at, |block| block.fill_with(|| random.below(limit) as u8));
        }
        run_seed(seed, &disk);
    }
}

/// Use the disk, and name the seed when that fails.
fn run_seed(seed: u64, disk: &Disk) -> bool {
    struct Seed(u64);
    impl Drop for Seed {
        fn drop(&mut self) {
            if std::thread::panicking() {
                println!("seed {}", self.0);
            }
        }
    }
    let _seed = Seed(seed);
    use_disk(disk)
}

/// Every inode has the same blocks of pointers to the same blocks.
#[test]
fn a_check_of_blocks_that_all_lead_to_each_other_is_short() {
    let (mut disk, _) = base_disk();
    let layout = Layout::new(disk.count()).unwrap();
    let huge = BLOCK as u32;
    for at in layout.data..layout.blocks - 1 {
        disk.change(at, |block| {
            for index in 0..BLOCK / 4 {
                put(block, 4 * index, layout.data + (index as u32 + at) % (huge % 97 + 10));
            }
        });
    }
    let root = disk.block(layout.table);
    for ino in 1..layout.inodes {
        let (at, start) = layout.inode_place(ino);
        disk.change(at, |block| {
            block[start..start + 256].copy_from_slice(&root[256..512]);
            block[start..start + 4].copy_from_slice(&0o600u32.to_le_bytes());
            block[start + 24..start + 32].copy_from_slice(&FILE_MAX.to_le_bytes());
            for index in 0..14 {
                put(block, start + 120 + 4 * index, layout.data + index as u32);
            }
        });
    }
    use_disk(&disk);
}
