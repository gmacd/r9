//! The memory for blocks between the file system and its device.

use super::disk::ERR_DISK;
use super::*;

/// A disk with memory for `blocks` blocks.
fn cached(disk: Disk, blocks: usize) -> Cache<Disk, Vec<Block>> {
    Cache::new(disk, vec![[0; BLOCK]; blocks])
}

/// How many blocks `fs` reads from its disk to do `f`.
fn reads<M: AsMut<[Block]>>(
    fs: &mut Fs<Cache<Disk, M>>,
    f: impl FnOnce(&mut Fs<Cache<Disk, M>>),
) -> u64 {
    let left = fs.dev.device().reads_left;
    f(fs);
    left - fs.dev.device().reads_left
}

/// Whatever is asked for, a block reads as the device has it, also after errors.
#[test]
fn a_block_is_as_the_device_has_it() {
    for (seed, blocks) in [(1, 0), (2, 1), (3, 2), (4, 7), (5, CACHE_MAX), (6, CACHE_MAX + 9)] {
        let mut random = Random::new(seed);
        let mut disk = cached(Disk::new(400), blocks);
        for turn in 0..rounds("DISKFS_CACHE", 20_000, 300) {
            let range = random.pick(&[4, 20, 399]);
            let at = 1 + random.below(range) as u32;
            let mut found = [1; BLOCK];
            match random.below(8) {
                0..3 => disk.write(at, &[turn as u8; BLOCK]).unwrap(),
                3 => {
                    disk.dev.writes_left = 0;
                    assert_eq!(disk.write(at, &[turn as u8; BLOCK]), Err(ERR_DISK));
                    disk.dev.writes_left = usize::MAX;
                    disk.dev.change(at, |data| data[..SECTOR].fill(turn as u8));
                }
                4 => {
                    let wrong = disk.dev.failing.insert(at);
                    let was_kept = disk.read(at, &mut found).is_ok();
                    assert!(wrong && (!was_kept || found == disk.dev.block(at)));
                    disk.dev.failing.clear();
                }
                _ => {}
            }
            disk.read(at, &mut found).unwrap();
            assert!(found == disk.dev.block(at), "block {at} in turn {turn} with {blocks}");
        }
    }
}

/// The one that was used the longest time ago goes, and a write counts as a use.
#[test]
fn what_was_used_last_is_kept() {
    let mut disk = cached(Disk::new(20), 3);
    let mut data = [0; BLOCK];
    for at in [1, 2, 3, 1] {
        disk.read(at, &mut data).unwrap();
    }
    disk.write(4, &data).unwrap();
    disk.dev.reads_left = 0;
    for at in [3, 1, 4] {
        disk.read(at, &mut data).unwrap();
    }
    disk.dev.reads_left = 1;
    disk.read(2, &mut data).unwrap();
    assert_eq!(disk.dev.reads_left, 0);
}

/// A read that fails leaves nothing of what it had begun in the place of another block.
#[test]
fn a_failed_read_spoils_no_other_block() {
    let mut disk = cached(Disk::new(20), 2);
    let mut data = [0; BLOCK];
    for at in [1, 2] {
        disk.write(at, &[at as u8; BLOCK]).unwrap();
    }
    disk.dev.failing.insert(3);
    assert_eq!(disk.read(3, &mut data), Err(ERR_DISK));
    for at in [1, 2] {
        disk.read(at, &mut data).unwrap();
        assert!(data == [at as u8; BLOCK]);
    }
}

/// What the device may have lost, or had before other memory was given, is read again.
#[test]
fn a_flush_that_fails_keeps_nothing() {
    let mut disk = cached(Disk::new(20), 3);
    let mut data = [0; BLOCK];
    let is_read = |disk: &mut Cache<Disk, Vec<Block>>, data: &mut Block| {
        let left = disk.dev.reads_left;
        disk.read(1, data).unwrap();
        left > disk.dev.reads_left
    };
    assert!(is_read(&mut disk, &mut data));
    disk.flush().unwrap();
    assert!(!is_read(&mut disk, &mut data));
    disk.dev.is_flush_failing = true;
    assert_eq!(disk.flush(), Err(ERR_DISK));
    assert!(is_read(&mut disk, &mut data));
    disk.set_memory(vec![[7; BLOCK]; 2]);
    assert!(is_read(&mut disk, &mut data) && data == [0; BLOCK]);
}

/// The device has the same writes in the same order as without the memory, so a loss of power can
/// leave nothing else, and each request has the same answer, up to a write that fails and after it.
/// So does a repair of what that leaves.
#[test]
fn the_writes_are_the_same() {
    for seed in 1..=rounds("DISKFS_CACHE_WRITES", 40, 1) {
        let mut disk = Disk::new(300);
        format(&mut disk, BY).unwrap();
        disk.log = Some(Vec::new());
        disk.writes_left = 201 + 20 * (seed as usize % 20);
        let blocks = [0, 1, 3, 16, CACHE_MAX][seed as usize % 5];
        let mut plain = Fs::mount(disk.clone()).unwrap();
        let mut fs = Fs::mount(cached(disk, blocks)).unwrap();
        let answers = change(&mut plain, seed);
        assert_eq!(change(&mut fs, seed), answers);
        assert!(answers.iter().any(|answer| answer.starts_with("Err(\"disk error")));
        let (log, wanted) = (fs.dev.dev.log.as_ref(), plain.dev.log.as_ref());
        assert!(log.is_some_and(|log| log.len() > 200) && log == wanted, "seed {seed}");
        assert!(fs.dev.dev.is_like(&plain.dev));

        let mut plain = plain.into_device();
        plain.writes_left = usize::MAX;
        let mut disk = cached(plain.clone(), blocks);
        assert_eq!(repair_device(&mut disk), repair_device(&mut plain));
        assert!(disk.dev.is_like(&plain) && disk.dev.log == plain.log);
    }
}

fn repair_device(dev: &mut impl Device) -> (Result<Summary, &'static str>, Vec<Finding>) {
    let mut found = Vec::new();
    let mut scratch = vec![0xff; scratch_len(dev).unwrap()];
    (repair(dev, &mut scratch, |finding| found.push(finding)), found)
}

/// Make changes by chance to `fs`, and give what each says.
fn change<D: Device>(fs: &mut Fs<D>, seed: u64) -> Vec<String> {
    let mut random = Random::new(seed);
    let mut files = Vec::new();
    let mut answers = Vec::new();
    for turn in 0..900 {
        let by = By { uid: "glenda", time: turn };
        let name = format!("f{}", random.below(30));
        let (offset, len) = (random.below(70_000), random.below(9000) as usize);
        let kind = random.below(10);
        let file = if files.is_empty() { ROOT } else { random.pick(&files) };
        let mut data = vec![turn as u8; len];
        answers.push(match kind {
            0..3 => {
                let made = fs.create(ROOT, &name, 0o644, by);
                files.extend(made);
                format!("{made:?}")
            }
            3..6 => format!("{:?}", fs.write(file, offset, &data, by)),
            6 => format!("{:?} {data:?}", fs.read(file, offset, &mut data)),
            7 => format!("{:?}", fs.set_len(file, offset, by)),
            8 => format!("{:?}", fs.wstat(file, &Stat { name: &name, ..Stat::unchanged() }, by)),
            _ => format!("{:?}", fs.remove(file, by)),
        });
    }
    answers
}

/// A file of the size of a program, read in the pieces that a message holds, costs a read for
/// each of its blocks and a few for its inode and pointers.  Saving a small one again costs none.
#[test]
fn each_block_is_read_once() {
    const LEN: usize = 270_000;
    const PIECE: usize = 8168;
    let mut disk = Disk::new(2000);
    format(&mut disk, BY).unwrap();
    let mut fs = Fs::mount(cached(disk, CACHE_MAX)).unwrap();
    let program = fs.create(ROOT, "ed", 0o755, BY).unwrap();
    for at in (0..LEN).step_by(PIECE) {
        fs.write(program, at as u64, &[1; PIECE], BY).unwrap();
    }
    let read_all = |fs: &mut Fs<Cache<Disk, Vec<Block>>>| {
        let file = fs.walk(ROOT, "ed").unwrap();
        for at in (0..LEN).step_by(PIECE) {
            assert_eq!(fs.read(file, at as u64, &mut [0; PIECE]), Ok(PIECE));
        }
    };
    let blocks = LEN.div_ceil(PIECE) as u64 * PIECE as u64;
    let blocks = blocks.div_ceil(BLOCK as u64);
    fs.device_mut().set_memory(vec![[0; BLOCK]; 16]);
    let cold = reads(&mut fs, read_all);
    assert!((blocks..=blocks + 4).contains(&cold), "{cold} reads of {blocks} blocks");
    fs.device_mut().set_memory(vec![[0; BLOCK]; CACHE_MAX]);
    reads(&mut fs, read_all);
    assert_eq!(reads(&mut fs, read_all), 0);

    let save = |fs: &mut Fs<Cache<Disk, Vec<Block>>>| {
        let new = fs.create(ROOT, "new", 0o644, BY).unwrap();
        fs.write(new, 0, &[2; 2700], BY).unwrap();
        if let Ok(old) = fs.walk(ROOT, "old") {
            fs.remove(old, BY).unwrap();
        }
        fs.wstat(new, &Stat { name: "old", ..Stat::unchanged() }, BY).unwrap();
    };
    reads(&mut fs, save);
    assert_eq!(reads(&mut fs, save), 0);
}
