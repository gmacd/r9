//! Each operation and each limit.

use super::*;
use crate::fs::{ERR_ASIDE_GROUPS, ERR_NO_GROUPS, ERR_OLD_GROUPS, ERR_OPEN_GROUPS};
use crate::layout::{BITS, DIRECT, FANOUT, FILE_BLOCKS, Inode, SLOTS, SUPER};
use crate::tests::disk::ERR_DISK;
use fileserver::GROUPS_MAX;
use fileserver::Groups;
use ninep::{DMAPPEND, DMAUTH, DMDIR, DMEXCL, DMTMP, QTAPPEND, QTDIR};

const LATER: By<'static> = By { uid: "bootes", time: 200 };

fn wanted() -> Stat<'static> {
    Stat::unchanged()
}

/// A disk with one large file, whose first part is `free` blocks short of all.
fn fill_disk(fs: &mut Fs<Disk>, free: u32) {
    let id = fs.create(ROOT, "filler", 0o600, BY).unwrap();
    let mut index = 0;
    while fs.free_blocks() > free {
        match fs.write(id, index * BLOCK as u64, &[1; BLOCK], BY) {
            Ok(()) => index += 1,
            Err(err) => panic!("{err} with {} blocks", fs.free_blocks()),
        }
    }
}

#[test]
fn the_size_of_a_disk_decides_its_layout() {
    for blocks in 0..BLOCKS_MIN {
        assert_eq!(Layout::new(blocks), Err(ERR_SMALL));
        assert_eq!(format(&mut Disk::new(blocks), BY), Err(ERR_SMALL));
        assert_eq!(Fs::mount(Disk::new(blocks)).err(), Some(ERR_FORMAT));
    }
    assert_eq!(Layout::new(8), Ok(Layout { blocks: 8, inodes: 16, table: 3, data: 4 }));
    assert_eq!(Layout::new(4096), Ok(Layout { blocks: 4096, inodes: 1024, table: 3, data: 67 }));
    let bits = Layout::new(BITS + 1).unwrap();
    assert_eq!((bits.inodes, bits.table), (8192, 4));
    let largest = Layout::new(u32::MAX).unwrap();
    assert_eq!(largest.inodes, 1 << 30);
    assert_eq!(largest.table, 2 + (1 << 17));
    assert_eq!(largest.data, largest.table + (1 << 26));
}

#[test]
fn the_structures_are_the_bytes_the_format_says() {
    let mut fs = new_fs(100);
    let id = fs.create(ROOT, "ab", 0o640 | DMTMP, LATER).unwrap();
    fs.write(id, 0, &[7; 5], LATER).unwrap();
    let block = fs.dev.block(1);
    assert_eq!(&block[..8], b"r9diskfs");
    let numbers: Vec<_> = (2..10).map(|at| crate::layout::get(&block, 4 * at)).collect();
    assert_eq!(numbers[..7], [2, 4096, 100, 32, 2, 3, 5]);
    let hash = block[..36]
        .iter()
        .fold(0x811c_9dc5u32, |hash, &b| (hash ^ b as u32).wrapping_mul(16_777_619));
    assert_eq!(numbers[7], hash);
    assert_eq!(block, fs.dev.block(99));

    let table = fs.dev.block(3);
    let mut inode = [0; 256];
    let put = |inode: &mut [u8], at: usize, bytes: &[u8]| {
        inode[at..at + bytes.len()].copy_from_slice(bytes);
    };
    put(&mut inode, 0, &0x0400_01a0u32.to_le_bytes());
    for (at, number) in [(4, 1), (8, 1), (12, 1), (16, 200), (20, 200), (24, 5), (32, 1), (120, 6)]
    {
        put(&mut inode, at, &u32::to_le_bytes(number));
    }
    put(&mut inode, 36, b"\x06bootes");
    put(&mut inode, 64, b"\x06glenda");
    put(&mut inode, 92, b"\x06bootes");
    assert_eq!(table[512..768], inode);
    assert_eq!(id, 1 << 32 | 2);

    let slots = fs.dev.block(5);
    assert_eq!(&slots[..8], b"\x02\0\0\0\x02ab\0");
    assert!(slots[8..].iter().all(|&b| b == 0));
    assert_eq!(fs.dev.block(2)[0], 0b0111_1111);
    assert_eq!(fs.dev.block(2)[12..14], [0b1111_1000, 0xff]);
}

#[test]
fn an_inode_that_cannot_be_is_refused() {
    let layout = Layout::new(100).unwrap();
    let mut fs = new_fs(100);
    add(&mut fs, "file", b"x");
    let good = &fs.dev.block(3)[512..768];
    assert!(Inode::decode(good, &layout).unwrap().is_used);
    for (at, byte) in
        [(12, 2), (1, 0x02), (3, 0x08), (36, 28), (37, 0xff), (30, 1), (32, 0), (32, 32), (3, 0x80)]
    {
        let mut bad = good.to_vec();
        bad[at] = byte;
        assert_eq!(Inode::decode(&bad, &layout), Err(ERR_DAMAGED), "{at}");
    }
}

#[test]
fn a_file_is_written_and_read_at_any_offset() {
    let mut fs = new_fs(200);
    let id = add(&mut fs, "file", b"hello");
    fs.write(id, 3, b"p me", BY).unwrap();
    assert_eq!(contents(&mut fs, id), b"help me");
    fs.write(id, 10_000, b"far", BY).unwrap();
    let data = contents(&mut fs, id);
    assert_eq!(data.len(), 10_003);
    assert_eq!(&data[..7], b"help me");
    assert!(data[7..10_000].iter().all(|&b| b == 0));
    assert_eq!(&data[10_000..], b"far");
    let mut buf = [9; 4];
    assert_eq!(fs.read(id, 10_001, &mut buf), Ok(2));
    assert_eq!(buf, *b"ar\x09\x09");
    assert_eq!(fs.read(id, 10_003, &mut buf), Ok(0));
    assert_eq!(fs.read(id, u64::MAX, &mut buf), Ok(0));
    assert_eq!(fs.write(id, u64::MAX, &[], BY), Err(ERR_FILEMAX));
    assert_eq!(fs.write(id, 0, &[], BY), Ok(()));
    assert_clean(&mut fs);
}

#[test]
fn a_file_goes_on_through_every_kind_of_pointer() {
    let mut fs = new_fs(3000);
    let id = fs.create(ROOT, "file", 0o644, BY).unwrap();
    let block = BLOCK as u64;
    let single = DIRECT as u64;
    let double = single + FANOUT as u64;
    let edges = [0, single - 1, single, double - 1, double, double + 1023, double + 1024];
    for (index, &edge) in edges.iter().enumerate() {
        fs.write(id, edge * block, &[1 + index as u8; BLOCK], BY).unwrap();
    }
    for (index, &edge) in edges.iter().enumerate() {
        let mut buf = [0; BLOCK];
        assert_eq!(fs.read(id, edge * block, &mut buf), Ok(BLOCK));
        assert!(buf.iter().all(|&b| b == 1 + index as u8), "{edge}");
    }
    let free = fs.free_blocks();
    assert_eq!(new_fs(3000).free_blocks() - free, 1 + 7 + 1 + 3);
    assert_clean(&mut fs);
    for (index, &edge) in edges.iter().enumerate().rev() {
        fs.set_len(id, edge * block + 1, BY).unwrap();
        let mut buf = [0; 2];
        assert_eq!(fs.read(id, edge * block, &mut buf), Ok(1));
        assert_eq!(buf[0], 1 + index as u8);
        assert_clean(&mut fs);
    }
    assert_eq!(new_fs(3000).free_blocks() - fs.free_blocks(), 2);
}

/// One write across the end of the pointers in the inode, and one across the end of the
/// block of pointers.
#[test]
fn one_write_goes_from_one_kind_of_pointer_to_the_next() {
    for edge in [DIRECT as u64, DIRECT as u64 + FANOUT as u64] {
        let mut fs = new_fs(200);
        let id = fs.create(ROOT, "file", 0o644, BY).unwrap();
        let data: Vec<u8> = (0..4 * BLOCK).map(|at| (at / 7) as u8).collect();
        let offset = (edge - 2) * BLOCK as u64 + 10;
        fs.write(id, offset, &data, BY).unwrap();
        let mut back = vec![0; data.len()];
        assert_eq!(fs.read(id, offset, &mut back), Ok(data.len()));
        assert!(back == data);
        assert_clean(&mut fs);
        fs.remove(id, BY).unwrap();
        assert_clean(&mut fs);
    }
}

#[test]
fn a_file_has_a_largest_size() {
    assert_eq!(FILE_MAX, 4_299_210_752);
    let mut fs = new_fs(100);
    let id = fs.create(ROOT, "file", 0o644, BY).unwrap();
    fs.write(id, FILE_MAX - 1, b"z", BY).unwrap();
    assert_eq!(with_stat(&mut fs, id, |stat| stat.length), FILE_MAX);
    let mut buf = [0; 10];
    assert_eq!(fs.read(id, FILE_MAX - 5, &mut buf), Ok(5));
    assert_eq!(buf, *b"\0\0\0\0z\0\0\0\0\0");
    assert_clean(&mut fs);
    assert_eq!(fs.write(id, FILE_MAX, b"z", BY), Err(ERR_FILEMAX));
    assert_eq!(fs.write(id, FILE_MAX - 1, b"zz", BY), Err(ERR_FILEMAX));
    assert_eq!(fs.set_len(id, FILE_MAX + 1, BY), Err(ERR_FILEMAX));
    let length = FILE_MAX + 1;
    assert_eq!(fs.wstat(id, &Stat { length, ..wanted() }, BY), Err(ERR_FILEMAX));
    let mode = DMAPPEND | 0o600;
    fs.wstat(id, &Stat { mode, ..wanted() }, BY).unwrap();
    assert_eq!(fs.write(id, 0, b"z", BY), Err(ERR_FILEMAX));
    fs.set_len(id, FILE_MAX - 1, BY).unwrap();
    fs.set_len(id, FILE_MAX, BY).unwrap();
    assert_eq!(fs.read(id, FILE_MAX - 5, &mut buf), Ok(5));
    assert_eq!(buf[..5], [0; 5]);
    fs.remove(id, BY).unwrap();
    assert_clean(&mut fs);
}

#[test]
fn a_file_that_grows_after_a_cut_has_zeros() {
    let mut fs = new_fs(100);
    let id = add(&mut fs, "file", &[5; 3 * BLOCK]);
    fs.set_len(id, 10, BY).unwrap();
    fs.set_len(id, 20, BY).unwrap();
    assert_eq!(contents(&mut fs, id), [[5; 10], [0; 10]].concat());
    fs.set_len(id, 10, BY).unwrap();
    fs.write(id, 2 * BLOCK as u64, b"x", BY).unwrap();
    let data = contents(&mut fs, id);
    assert!(data[10..2 * BLOCK].iter().all(|&b| b == 0));
    fs.set_len(id, 10, BY).unwrap();
    fs.write(id, 15, b"x", BY).unwrap();
    assert_eq!(contents(&mut fs, id)[10..], *b"\0\0\0\0\0x");
}

#[test]
fn an_append_only_file_grows_at_its_end() {
    let mut fs = new_fs(100);
    let id = fs.create(ROOT, "log", DMAPPEND | 0o600, BY).unwrap();
    fs.write(id, 0, b"one ", BY).unwrap();
    fs.write(id, 0, b"two", BY).unwrap();
    assert_eq!(contents(&mut fs, id), b"one two");
    assert_eq!(fs.qid(id).unwrap().ty, QTAPPEND);
}

#[test]
fn a_create_refuses_bad_names_and_modes_and_makes_nothing() {
    let mut fs = new_fs(100);
    let file = add(&mut fs, "file", b"x");
    let before = fs.dev.clone();
    let long = "n".repeat(NAME_MAX + 1);
    for name in ["", ".", "..", "a/b", "a\nb", "\x7f", "\0", &long] {
        assert_eq!(fs.create(ROOT, name, 0, BY), Err(ERR_BADNAME), "{name:?}");
    }
    assert_eq!(fs.create(ROOT, "file", 0, BY), Err(ERR_EXISTS));
    assert_eq!(fs.create(file, "x", 0, BY), Err(ERR_NOTDIR));
    assert_eq!(fs.create(99, "x", 0, BY), Err(ERR_GONE));
    assert_eq!(fs.create(1 << 32 | 1, "x", 0, BY), Err(ERR_GONE));
    for mode in [DMAUTH, 0o1000, 0x1000_0000] {
        assert_eq!(fs.create(ROOT, "x", mode, BY), Err(ERR_BADMODE));
    }
    for uid in ["", "a\n", &"u".repeat(OWNER_MAX + 1)] {
        assert_eq!(fs.create(ROOT, "x", 0, By { uid, time: 0 }), Err(ERR_BADOWNER));
    }
    assert!(fs.dev.is_like(&before));
    let uid = &"u".repeat(OWNER_MAX);
    let longest = &long[..NAME_MAX];
    let id = fs.create(ROOT, longest, DMDIR | DMEXCL | DMTMP | 0o777, By { uid, time: 0 }).unwrap();
    assert_eq!(fs.walk(ROOT, longest), Ok(id));
    with_stat(&mut fs, id, |stat| {
        assert_eq!((stat.name, stat.uid, stat.gid), (longest, uid.as_str(), "glenda"));
        assert_eq!(stat.mode, DMDIR | DMEXCL | DMTMP | 0o777);
        assert_eq!(stat.qid.ty as u32, stat.mode >> 24);
    });
    assert_clean(&mut fs);
}

#[test]
fn a_walk_goes_down_and_up() {
    let mut fs = new_fs(100);
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let file = fs.create(dir, "file", 0o644, BY).unwrap();
    assert_eq!(fs.walk(ROOT, "dir"), Ok(dir));
    assert_eq!(fs.walk(dir, "file"), Ok(file));
    assert_eq!(fs.walk(dir, ".."), Ok(ROOT));
    assert_eq!(fs.walk(ROOT, ".."), Ok(ROOT));
    assert_eq!(fs.parent(file), Ok(dir));
    assert_eq!(fs.walk(dir, "dir"), Err(ERR_NOENT));
    assert_eq!(fs.walk(file, "x"), Err(ERR_NOTDIR));
    assert_eq!(fs.walk(file, ".."), Err(ERR_NOTDIR));
    assert_eq!(fs.is_dir(dir), Ok(true));
    assert_eq!(fs.qid(dir).unwrap().ty, QTDIR);
}

#[test]
fn a_directory_reads_as_whole_records_however_small_the_reads() {
    let mut fs = new_fs(400);
    let count = 3 * SLOTS + 1;
    let mut names: Vec<_> = (0..count).map(|index| format!("file{index}")).collect();
    for name in &names {
        fs.create(ROOT, name, 0o600, BY).unwrap();
    }
    for size in [80, 200, 1000, 60_000] {
        let listed: Vec<_> = list(&mut fs, ROOT, size).into_iter().map(|(name, _)| name).collect();
        assert_eq!(listed, names);
    }
    assert_eq!(fs.read_dir(ROOT, 0, &mut [0; 30]), Err(ERR_COUNT));
    let file = fs.walk(ROOT, "file0").unwrap();
    assert_eq!(fs.read_dir(file, 0, &mut [0; 30]), Err(ERR_NOTDIR));
    assert_eq!(fs.read_dir(ROOT, u32::MAX, &mut [0; 30]), Ok((0, u32::MAX)));

    let mut buf = [0; 200];
    let (_, next) = fs.read_dir(ROOT, 0, &mut buf).unwrap();
    fs.remove(file, BY).unwrap();
    let (len, _) = fs.read_dir(ROOT, next, &mut buf).unwrap();
    assert!(len > 0);
    assert_eq!(Stat::decode(&buf).unwrap().name, format!("file{next}"));

    let free = fs.free_blocks();
    fs.create(ROOT, "new", 0o600, BY).unwrap();
    assert_eq!(fs.free_blocks(), free);
    names[0] = "new".to_string();
    let listed: Vec<_> = list(&mut fs, ROOT, 999).into_iter().map(|(name, _)| name).collect();
    assert_eq!(listed, names);
}

#[test]
fn a_remove_frees_everything_and_only_when_it_may() {
    let mut fs = new_fs(200);
    fs.create(ROOT, "keep", 0o600, BY).unwrap();
    let free = fs.free_blocks();
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let file = fs.create(dir, "file", 0o644, BY).unwrap();
    fs.write(file, 0, &[1; 20 * BLOCK], BY).unwrap();
    assert_eq!(fs.remove(dir, BY), Err(ERR_NOTEMPTY));
    assert_eq!(fs.remove(ROOT, BY), Err(ERR_ROOT));
    fs.remove(file, LATER).unwrap();
    assert_eq!(fs.remove(file, BY), Err(ERR_GONE));
    with_stat(&mut fs, dir, |stat| assert_eq!((stat.mtime, stat.muid), (200, "bootes")));
    fs.remove(dir, BY).unwrap();
    assert_eq!(fs.walk(ROOT, "dir"), Err(ERR_NOENT));
    assert_eq!(fs.free_blocks(), free);
    assert_clean(&mut fs);
}

#[test]
fn a_removed_file_lives_until_nobody_has_it_open() {
    let mut fs = new_fs(200);
    let id = add(&mut fs, "file", &[1; 5000]);
    fs.open(id).unwrap();
    fs.open(id).unwrap();
    fs.remove(id, BY).unwrap();
    assert_eq!(fs.walk(ROOT, "file"), Err(ERR_NOENT));
    assert_eq!(fs.open(id), Err(ERR_GONE));
    assert_eq!(fs.remove(id, BY), Err(ERR_GONE));
    assert_eq!(fs.parent(id), Err(ERR_GONE));
    fs.write(id, 5000, b"more", BY).unwrap();
    assert_eq!(contents(&mut fs, id).len(), 5004);
    with_stat(&mut fs, id, |stat| assert_eq!(stat.name, ""));
    assert_eq!(fs.wstat(id, &Stat { name: "x", ..wanted() }, BY), Err(ERR_GONE));
    let other = add(&mut fs, "file", b"other");
    assert_ne!(other, id);
    let (found, _) = check_disk(&mut fs.dev);
    assert_eq!(found[0], Finding::LostFile { ino: id as u32 });
    fs.close(id).unwrap();
    assert_eq!(contents(&mut fs, id).len(), 5004);
    fs.close(id).unwrap();
    assert_eq!(fs.qid(id), Err(ERR_GONE));
    assert_clean(&mut fs);
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    fs.open(dir).unwrap();
    fs.remove(dir, BY).unwrap();
    assert_eq!(fs.create(dir, "x", 0, BY), Err(ERR_GONE));
    assert_eq!(fs.read_dir(dir, 0, &mut [0; 100]), Ok((0, 0)));
    fs.close(dir).unwrap();
    assert_clean(&mut fs);
}

#[test]
fn there_are_so_many_open_files_and_no_more() {
    let mut fs = new_fs(2000);
    let ids: Vec<_> =
        (0..=NOPEN).map(|index| fs.create(ROOT, &format!("{index}"), 0o600, BY).unwrap()).collect();
    for &id in &ids[..NOPEN] {
        fs.open(id).unwrap();
    }
    fs.open(ids[0]).unwrap();
    assert_eq!(fs.open(ids[NOPEN]), Err(ERR_TOOMANY));
    fs.close(ids[5]).unwrap();
    fs.open(ids[NOPEN]).unwrap();
}

#[test]
fn a_used_inode_is_a_new_file_the_next_time() {
    let mut fs = new_fs(8);
    let mut seen = Vec::new();
    for _ in 0..60 {
        let id = add(&mut fs, "file", b"x");
        assert!(!seen.contains(&id));
        for &old in &seen {
            assert_eq!(fs.qid(old), Err(ERR_GONE));
        }
        assert_eq!(fs.qid(id).unwrap().version, 1);
        seen.push(id);
        fs.remove(id, BY).unwrap();
    }
    assert!(seen.iter().any(|id| id >> 32 >= 4));
}

#[test]
fn a_change_makes_a_new_version_and_sets_the_times() {
    let mut fs = new_fs(100);
    let id = add(&mut fs, "file", b"x");
    let mut last = fs.qid(id).unwrap().version;
    let mut changed = |fs: &mut Fs<Disk>, is_expected: bool| {
        let version = fs.qid(id).unwrap().version;
        assert_eq!(version != last, is_expected);
        last = version;
    };
    fs.write(id, 0, b"y", LATER).unwrap();
    changed(&mut fs, true);
    with_stat(&mut fs, id, |stat| {
        assert_eq!((stat.atime, stat.mtime), (100, 200));
        assert_eq!((stat.uid, stat.gid, stat.muid), ("glenda", "glenda", "bootes"));
    });
    fs.read(id, 0, &mut [0; 1]).unwrap();
    fs.write(id, 0, b"", LATER).unwrap();
    fs.wstat(id, &wanted(), LATER).unwrap();
    fs.set_atime(id, 300).unwrap();
    changed(&mut fs, false);
    with_stat(&mut fs, id, |stat| assert_eq!((stat.atime, stat.mtime), (300, 200)));
    let day = 24 * 60 * 60;
    let steps = [
        (301, 300),
        (299 + day, 300),
        (300 + day, 300 + day),
        (301, 300 + day),
        (300, 300),
        (10, 300),
    ];
    for (time, expected) in steps {
        fs.dev.log = Some(Vec::new());
        fs.set_atime(id, time).unwrap();
        let is_written = !fs.dev.log.take().unwrap().is_empty();
        assert_eq!(is_written, time == expected, "{time}");
        with_stat(&mut fs, id, |stat| assert_eq!(stat.atime, expected));
    }
    fs.set_len(id, 0, By { time: 400, ..BY }).unwrap();
    changed(&mut fs, true);
    for (time, expected) in [(399, 300), (400, 400), (401, 400)] {
        fs.set_atime(id, time).unwrap();
        with_stat(&mut fs, id, |stat| assert_eq!(stat.atime, expected, "{time}"));
    }
    with_stat(&mut fs, id, |stat| assert_eq!((stat.mtime, stat.muid), (400, "glenda")));
    fs.wstat(id, &Stat { mode: 0o600, ..wanted() }, BY).unwrap();
    changed(&mut fs, true);
    let root = fs.qid(ROOT).unwrap().version;
    let other = fs.create(ROOT, "other", 0, LATER).unwrap();
    assert_eq!(fs.qid(ROOT).unwrap().version, root + 1);
    with_stat(&mut fs, ROOT, |stat| {
        assert_eq!((stat.name, stat.length, stat.mtime), ("/", 0, 200));
    });
    fs.wstat(other, &Stat { name: "o", ..wanted() }, BY).unwrap();
    assert_eq!(fs.qid(ROOT).unwrap().version, root + 2);
    fs.remove(other, BY).unwrap();
    assert_eq!(fs.qid(ROOT).unwrap().version, root + 3);
}

#[test]
fn a_wstat_changes_all_it_is_asked_or_nothing() {
    let mut fs = new_fs(100);
    let id = add(&mut fs, "file", &[1; 5000]);
    add(&mut fs, "other", b"x");
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let before = fs.dev.clone();
    let long = "u".repeat(OWNER_MAX + 1);
    let all = Stat { name: "new", mode: 0o600, length: 1, ..wanted() };
    for (bad, err) in [
        (Stat { name: "other", ..all }, ERR_EXISTS),
        (Stat { name: "a/b", ..all }, ERR_BADNAME),
        (Stat { mode: DMDIR | 0o600, ..all }, ERR_BADMODE),
        (Stat { mode: 0o1000, ..all }, ERR_BADMODE),
        (Stat { length: FILE_MAX + 1, ..all }, ERR_FILEMAX),
        (Stat { uid: &long, ..all }, ERR_BADOWNER),
        (Stat { atime: 1, ..all }, ERR_FIXED),
        (Stat { dev: 1, ..all }, ERR_FIXED),
        (Stat { ty: 1, ..all }, ERR_FIXED),
        (Stat { qid: Default::default(), ..all }, ERR_FIXED),
    ] {
        assert_eq!(fs.wstat(id, &bad, BY), Err(err));
    }
    assert_eq!(fs.wstat(dir, &Stat { length: 0, ..wanted() }, BY), Err(ERR_ISDIR));
    assert_eq!(fs.wstat(ROOT, &Stat { name: "x", ..wanted() }, BY), Err(ERR_ROOT));
    assert!(fs.dev.is_like(&before));

    let uid = &long[..OWNER_MAX];
    let mode = DMAPPEND | DMEXCL | DMTMP | 0o70;
    let good = Stat { uid, gid: "sys", muid: "adm", mtime: 5, mode, ..all };
    fs.wstat(id, &good, LATER).unwrap();
    with_stat(&mut fs, id, |stat| {
        assert_eq!((stat.name, stat.uid, stat.gid, stat.muid), ("new", uid, "sys", "adm"));
        assert_eq!((stat.mtime, stat.mode, stat.length), (5, mode, 1));
    });
    assert_eq!(fs.walk(ROOT, "file"), Err(ERR_NOENT));
    fs.wstat(id, &Stat { name: "new", ..wanted() }, LATER).unwrap();
    with_stat(&mut fs, id, |stat| assert_eq!((stat.mtime, stat.muid), (5, "adm")));
    fs.wstat(id, &Stat { mtime: 6, ..wanted() }, LATER).unwrap();
    with_stat(&mut fs, id, |stat| assert_eq!((stat.mtime, stat.muid), (6, "bootes")));
    fs.wstat(ROOT, &Stat { gid: "sys", mode: DMDIR | 0o700, ..wanted() }, BY).unwrap();
    let child = fs.create(ROOT, "child", 0, BY).unwrap();
    with_stat(&mut fs, child, |stat| assert_eq!(stat.gid, "sys"));
    assert_clean(&mut fs);
}

#[test]
fn a_full_disk_refuses_more_and_goes_on() {
    for free in 0..4 {
        let mut fs = new_fs(100);
        let id = add(&mut fs, "file", &[2; 12 * BLOCK]);
        fill_disk(&mut fs, free);
        let before = fs.dev.clone();
        let more = vec![3; free as usize * BLOCK];
        assert_eq!(fs.write(id, 12 * BLOCK as u64, &[&more[..], b"x"].concat(), BY), Err(ERR_FULL));
        if free > 0 {
            assert_eq!(fs.write(id, 12 * BLOCK as u64, &more, BY), Err(ERR_FULL));
        }
        assert!(fs.dev.is_like(&before));
        if free > 1 {
            fs.write(id, 12 * BLOCK as u64, &more[BLOCK..], BY).unwrap();
            assert_eq!(fs.free_blocks(), 0);
        }
        assert_clean(&mut fs);
        fs.write(id, 0, &[4; 12 * BLOCK], BY).unwrap();
        fs.set_len(id, FILE_MAX, BY).unwrap();
        fs.remove(id, BY).unwrap();
        assert!(fs.free_blocks() >= 12);
        assert_clean(&mut fs);
    }
}

#[test]
fn a_full_disk_has_no_room_for_a_larger_directory() {
    let mut fs = new_fs(200);
    for index in 0..SLOTS - 1 {
        fs.create(ROOT, &format!("{index}"), 0o600, BY).unwrap();
    }
    fill_disk(&mut fs, 0);
    let before = fs.dev.clone();
    assert_eq!(fs.create(ROOT, "x", 0, BY), Err(ERR_FULL));
    assert!(fs.dev.is_like(&before));
    assert_clean(&mut fs);
    let id = fs.walk(ROOT, "3").unwrap();
    fs.remove(id, BY).unwrap();
    fs.create(ROOT, "x", 0, BY).unwrap();
    assert_clean(&mut fs);
}

#[test]
fn a_full_inode_table_refuses_more_and_goes_on() {
    let mut fs = new_fs(BLOCKS_MIN);
    for index in 0..14 {
        fs.create(ROOT, &format!("{index}"), 0o600, BY).unwrap();
    }
    let before = fs.dev.clone();
    assert_eq!(fs.create(ROOT, "x", 0, BY), Err(ERR_FULL));
    assert!(fs.dev.is_like(&before));
    assert_clean(&mut fs);
    let id = fs.walk(ROOT, "3").unwrap();
    fs.remove(id, BY).unwrap();
    fs.create(ROOT, "x", 0, BY).unwrap();
    assert_clean(&mut fs);
}

/// A directory through the pointers of its inode and well into a block of them.
#[test]
fn a_directory_has_as_many_files_as_there_are_inodes() {
    let mut fs = new_fs(if cfg!(miri) { 60 } else { 1600 });
    let count = fs.layout().inodes - 2;
    for index in 0..count {
        fs.create(ROOT, &format!("{index}"), 0o600, BY).unwrap();
    }
    assert_eq!(fs.create(ROOT, "x", 0, BY), Err(ERR_FULL));
    assert_eq!(list(&mut fs, ROOT, 8000).len(), count as usize);
    assert_clean(&mut fs);
    for index in 0..count {
        let id = fs.walk(ROOT, &format!("{index}")).unwrap();
        fs.remove(id, BY).unwrap();
    }
    let blocks = count.div_ceil(SLOTS);
    let taken = blocks + (blocks > DIRECT as u32) as u32;
    assert_eq!(fs.free_blocks(), new_fs(fs.layout().blocks).free_blocks() - taken);
    assert_clean(&mut fs);
}

/// The blocks of one file are counted in two blocks of the bitmap.
#[test]
fn a_disk_with_a_bitmap_of_several_blocks_works() {
    if cfg!(miri) {
        return;
    }
    let blocks = BITS + 1000;
    let mut fs = new_fs(blocks);
    let id = add(&mut fs, "file", &[1; 20 * BLOCK]);
    fs.next_block = BITS - 10;
    fs.write(id, 0, &[2; 60 * BLOCK], BY).unwrap();
    assert_eq!(contents(&mut fs, id), vec![2; 60 * BLOCK]);
    assert_clean(&mut fs);
    let mut again = Fs::mount(fs.dev.clone()).unwrap();
    assert_eq!(again.free_blocks(), fs.free_blocks());
    fs.next_block = blocks - 2;
    fs.write(id, 60 * BLOCK as u64, &[3; 5 * BLOCK], BY).unwrap();
    assert_clean(&mut fs);
    fs.remove(id, BY).unwrap();
    assert_clean(&mut fs);
    again.remove(id, BY).unwrap();
    assert_clean(&mut again);
}

#[test]
fn either_superblock_is_enough() {
    let mut fs = new_fs(100);
    add(&mut fs, "file", b"x");
    for (at, other) in [(SUPER, 99), (99, SUPER)] {
        let mut disk = fs.dev.clone();
        disk.change(at, |block| block[20] ^= 1);
        assert!(!all_files(&mut Fs::mount(disk.clone()).unwrap()).is_empty());
        assert_eq!(check_disk(&mut disk).0, [Finding::Superblock { block: at }]);
        repair_disk(&mut disk).unwrap();
        assert!(disk.is_like(&fs.dev));
        disk.change(at, |block| block.fill(0));
        disk.change(other, |block| block.fill(0));
        assert_eq!(Fs::mount(disk.clone()).err(), Some(ERR_FORMAT));
        assert_eq!(repair_disk(&mut disk), Err(ERR_FORMAT));
    }
}

/// The first superblock says how large the file system is, and the copy is not looked for
/// anywhere but in the last block.
#[test]
fn a_disk_moved_to_a_larger_one_needs_its_first_superblock() {
    let mut fs = new_fs(100);
    add(&mut fs, "file", b"x");
    let mut disk = fs.dev;
    disk.count = 150;
    assert_eq!(check_disk(&mut disk).0, []);
    assert_eq!(all_files(&mut Fs::mount(disk.clone()).unwrap()).len(), 1);
    disk.count = 99;
    assert_eq!(Fs::mount(disk.clone()).err(), Some(ERR_CUT));
    assert_eq!(scratch_len(&mut disk), Err(ERR_CUT));
    disk.count = 150;
    disk.change(SUPER, |block| block.fill(0));
    assert_eq!(Fs::mount(disk.clone()).err(), Some(ERR_FORMAT));
    disk.count = 99;
    assert_eq!(Fs::mount(disk).err(), Some(ERR_FORMAT));
}

#[test]
fn a_check_says_what_it_finds_and_mends_what_it_can() {
    let mut fs = new_fs(100);
    let layout = fs.layout();
    let dir_id = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let file = add(&mut fs, "file", &[1; 13 * BLOCK]) as u32;
    let sub = fs.create(dir_id, "sub", DMDIR | 0o755, BY).unwrap() as u32;
    let dir = dir_id as u32;
    let (_, summary) = check_disk(&mut fs.dev);
    let free_blocks = fs.free_blocks();
    assert_eq!(
        summary,
        Summary {
            files: 1,
            dirs: 3,
            free_blocks,
            repairable: 0,
            damage: 0,
            aside: Aside::default()
        }
    );
    let inode_at = |ino: u32| layout.inode_place(ino).1;
    let table = layout.table;
    let first =
        |fs: &Fs<Disk>, ino: u32| crate::layout::get(&fs.dev.block(table), inode_at(ino) + 120);
    let (root_block, dir_block) = (first(&fs, 1), first(&fs, dir));
    let file_block = first(&fs, file);
    let found = |at: u32, start: usize, bytes: &[u8]| {
        let mut disk = fs.dev.clone();
        disk.change(at, |block| block[start..start + bytes.len()].copy_from_slice(bytes));
        let before = disk.clone();
        let (found, summary) = check_disk(&mut disk);
        assert!(disk.is_like(&before));
        let repaired = repair_disk(&mut disk);
        if summary.damage > 0 {
            assert_eq!(repaired, Err(ERR_DAMAGED));
            assert!(disk.is_like(&before));
        } else {
            assert_eq!(repaired, Ok(summary));
            assert_eq!(check_disk(&mut disk).0, []);
        }
        found
    };
    assert_eq!(found(2, 10, &[1]), [Finding::UnusedBlock { block: 80 }]);
    let bit = file_block as usize;
    let bits = [0xff ^ 1 << (bit % 8)];
    assert!(found(2, bit / 8, &bits).contains(&Finding::UnmarkedBlock { block: file_block }));
    let lost = found(root_block, 512, &[0; 4]);
    assert_eq!(lost[0], Finding::LostFile { ino: file });
    assert_eq!(lost.len(), 1 + 14);
    let past = found(table, inode_at(file) + 24, &(12 * BLOCK as u32).to_le_bytes());
    assert_eq!(past[0], Finding::PastEnd { ino: file });
    assert_eq!(past.len(), 1 + 2);
    assert!(found(table, inode_at(file) + 12, &[9]).contains(&Finding::BadInode { ino: file }));
    assert_eq!(found(table, inode_at(1) + 4, &[1]), [Finding::BadInode { ino: 1 }]);
    for bad in [1, layout.data - 1, 99, 100, u32::MAX] {
        let bad = found(table, inode_at(file) + 120, &bad.to_le_bytes());
        assert!(matches!(bad[0], Finding::BadPointer { .. }));
    }
    let shared = found(table, inode_at(file) + 124, &file_block.to_le_bytes());
    assert_eq!(shared[0], Finding::SharedBlock { ino: file, block: file_block });
    assert!(found(root_block, 4, &[0]).contains(&Finding::BadEntry { ino: 1 }));
    assert!(found(root_block, 0, &[0xff]).contains(&Finding::BadEntry { ino: 1 }));
    assert!(found(root_block, 0, &[20]).contains(&Finding::WrongEntry { dir: 1, ino: 20 }));
    let moved = found(root_block, 0, &[sub as u8]);
    assert!(moved.contains(&Finding::WrongEntry { dir: 1, ino: sub }));
    assert!(moved.contains(&Finding::CutOff { ino: dir }));
    assert!(moved.contains(&Finding::CutOff { ino: sub }));
    assert!(found(root_block, 0, &[file as u8]).contains(&Finding::TwoNames { ino: file }));
    let own = found(dir_block, 0, &[dir as u8]);
    assert!(own.contains(&Finding::WrongEntry { dir, ino: dir }));
}

/// Two directories that are each in the other.
#[test]
fn a_check_ends_on_a_ring_of_directories() {
    let mut fs = new_fs(100);
    let a = fs.create(ROOT, "a", DMDIR, BY).unwrap();
    let b = fs.create(a, "b", DMDIR, BY).unwrap();
    let (at, start) = fs.layout().inode_place(a as u32);
    let mut slot = [0; 5];
    let mut block = 0;
    fs.dev.change(at, |data| {
        data[start + 32] = b as u8;
        block = crate::layout::get(data, start + 120);
    });
    let (at, start) = fs.layout().inode_place(ROOT as u32);
    let root_block = crate::layout::get(&fs.dev.block(at), start + 120);
    fs.dev.change(root_block, |data| {
        slot.copy_from_slice(&data[..5]);
        data.fill(0);
    });
    let c = add(&mut fs, "c", b"x");
    fs.remove(c, BY).unwrap();
    let (at, start) = fs.layout().inode_place(b as u32);
    let free = (fs.layout().data..99)
        .find(|&at| fs.dev.block(at) == [0; BLOCK] && ![block, root_block].contains(&at));
    let free = free.unwrap();
    fs.dev.change(at, |data| {
        data[start + 24..start + 28].copy_from_slice(&(BLOCK as u32).to_le_bytes());
        data[start + 120..start + 124].copy_from_slice(&free.to_le_bytes());
    });
    fs.dev.change(free, |data| {
        data[..5].copy_from_slice(&slot);
        data[5] = b'a';
    });
    fs.dev.reads_left = 1000;
    let (found, _) = check_disk(&mut fs.dev);
    for ino in [a as u32, b as u32] {
        assert!(found.contains(&Finding::CutOff { ino }), "{found:?}");
    }
    assert!(!found.iter().any(|finding| matches!(finding, Finding::WrongEntry { .. })));
}

#[test]
fn a_check_needs_its_memory() {
    let mut fs = new_fs(100);
    let len = scratch_len(&mut fs.dev).unwrap();
    assert_eq!(len, 2 * BLOCK + 13 + 32);
    for len in (2 * BLOCK - 1..len).chain([0, BLOCK - 1, BLOCK]) {
        assert_eq!(check(&mut fs.dev, &mut vec![0; len], |_| ()), Err(ERR_SCRATCH));
    }
}

#[test]
fn the_longest_files_are_no_longer_than_their_pointers() {
    assert_eq!(FILE_BLOCKS, 12 + 1024 + 1024 * 1024);
}

/// The groups are read when their file is new or has changed.  One that can't be used gives none, and
/// that is said once.
#[test]
fn the_groups_are_those_of_adm_users() {
    let mut fs = new_fs(400);
    let has = |groups: Option<Groups>| groups.map(|groups| groups.has_member("dev", "ann"));
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)));
    assert_eq!(fs.new_groups().map(has), Ok(None));
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(None));
    let users = list_ann(&mut fs, adm, "users");
    assert_eq!(fs.new_groups().map(has), Ok(Some(true)));
    assert_eq!(fs.new_groups().map(has), Ok(None));
    fs.write(users, 1, b"\xff", BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)));
    assert_eq!(fs.new_groups().map(has), Ok(None));
    fs.set_len(users, GROUPS_MAX as u64 + 1, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)));
    fs.remove(users, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)));
    let dir = fs.create(adm, "users", DMDIR | 0o755, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)));
    fs.remove(dir, BY).unwrap();

    let new = list_ann(&mut fs, adm, "new");
    fs.wstat(new, &Stat { name: "users", ..wanted() }, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(true)), "another file has the name");
    fs.wstat(adm, &Stat { name: "old", ..wanted() }, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(Some(false)), "the directory has another name");
}

/// A file `name` in `dir` that says in its second block that `ann` is in `dev`.
fn list_ann(fs: &mut Fs<Disk>, dir: Id, name: &str) -> Id {
    let id = fs.create(dir, name, 0o644, BY).unwrap();
    let text = format!("#{}\n1:dev::ann\n", "x".repeat(BLOCK));
    for (at, part) in (0..).step_by(BLOCK).zip(text.as_bytes().chunks(BLOCK)) {
        fs.write(id, at, part, BY).unwrap();
    }
    id
}

/// While the list of groups is replaced nobody gets the groups that count without one: what is known
/// stays, and at a start this is an error.
#[test]
fn a_list_that_is_put_aside_is_not_a_missing_one() {
    let mut fs = new_fs(400);
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    let old = list_ann(&mut fs, adm, "users");
    assert!(fs.new_groups().is_ok_and(|groups| groups.is_some()));
    let new = list_ann(&mut fs, adm, "users.~1.0");
    assert!(fs.new_groups().is_ok_and(|groups| groups.is_none()));
    fs.wstat(old, &Stat { name: "users.~old", ..wanted() }, BY).unwrap();
    assert_eq!(fs.new_groups().err(), Some(ERR_ASIDE_GROUPS));
    let mut started = Fs::mount(fs.dev.clone()).unwrap();
    assert_eq!(started.new_groups().err(), Some(ERR_ASIDE_GROUPS));
    fs.wstat(new, &Stat { name: "users", ..wanted() }, BY).unwrap();
    let has = |groups: Option<Groups>| groups.map(|groups| groups.has_member("dev", "ann"));
    assert_eq!(fs.new_groups().map(has), Ok(Some(true)));
    fs.remove(old, BY).unwrap();
    assert_eq!(fs.new_groups().map(has), Ok(None));
}

std::thread_local! {
    /// What was said of the list of groups.
    static SAID: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A list that somebody else than `adm` and the root's owner could have written, or put there, gives
/// no groups and no leaders until that is mended, and is said once.
#[test]
fn groups_that_others_can_change_do_not_count() {
    let mut fs = new_fs(400);
    fs.set_report(|text| SAID.with_borrow_mut(|said| said.push(text.to_string())));
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    let users = list_ann(&mut fs, adm, "users");
    let mode = |mode| Stat { mode, ..wanted() };
    let uid = |uid| Stat { uid, ..wanted() };
    let muid = |muid| Stat { muid, ..wanted() };
    let all = |uid| Stat { uid, muid: uid, ..wanted() };
    let good = [(ROOT, all("glenda")), (adm, all("adm")), (users, all("adm"))];
    for (id, stat) in good {
        fs.wstat(id, &stat, BY).unwrap();
    }
    let has = |groups: Option<Groups>| {
        groups.map(|groups| (groups.has_member("dev", "ann"), groups.has_leader("eve", "eve")))
    };
    assert_eq!(fs.new_groups().map(has), Ok(Some((true, true))));
    for (id, bad, back) in [
        (ROOT, mode(DMDIR | 0o757), mode(DMDIR | 0o755)),
        (ROOT, mode(DMDIR | 0o775), mode(DMDIR | 0o755)),
        (adm, mode(DMDIR | 0o757), mode(DMDIR | 0o755)),
        (adm, mode(DMDIR | 0o775), mode(DMDIR | 0o755)),
        (users, mode(0o646), mode(0o644)),
        (users, mode(0o664), mode(0o644)),
        (ROOT, uid("none"), uid("glenda")),
        (adm, uid("eve"), uid("glenda")),
        (adm, uid("none"), uid("adm")),
        (users, uid("eve"), uid("glenda")),
        (users, uid("none"), uid("adm")),
        (users, muid("eve"), muid("glenda")),
        (users, muid("none"), muid("adm")),
    ] {
        fs.wstat(id, &bad, BY).unwrap();
        assert_eq!(fs.new_groups().map(has), Ok(Some((false, false))), "{bad:?}");
        assert_eq!(fs.new_groups().map(has), Ok(None));
        assert_eq!(SAID.take(), [ERR_OPEN_GROUPS]);
        fs.wstat(id, &back, BY).unwrap();
        assert_eq!(fs.new_groups().map(has), Ok(Some((true, true))), "{back:?}");
    }
}

/// Without a list the groups are the default, but only where nobody else could have removed it.
#[test]
fn a_list_that_others_can_remove_is_not_missed() {
    let mut fs = new_fs(400);
    fs.set_report(|text| SAID.with_borrow_mut(|said| said.push(text.to_string())));
    let leads = |groups: Option<Groups>| groups.map(|groups| groups.has_leader("dev", "dev"));
    assert_eq!(fs.new_groups().map(leads), Ok(Some(true)));
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    for id in [ROOT, adm] {
        fs.wstat(id, &Stat { mode: DMDIR | 0o777, ..wanted() }, BY).unwrap();
        assert_eq!(fs.new_groups().map(leads), Ok(Some(false)));
        fs.wstat(id, &Stat { mode: DMDIR | 0o755, ..wanted() }, BY).unwrap();
        assert_eq!(fs.new_groups().map(leads), Ok(Some(true)));
    }
    assert_eq!(SAID.take(), [ERR_NO_GROUPS; 2]);
}

/// Wherever the power goes, or the disk fails, while somebody writes over a file of another's, neither
/// text has the name of the other.
#[test]
fn a_text_never_has_the_name_of_another_writer() {
    for (first, second) in [("adm", "eve"), ("eve", "adm")] {
        let mut fs = new_fs(400);
        let id = fs.create(ROOT, "list", 0o666, BY).unwrap();
        fs.write(id, 0, b"old", By { uid: first, time: 100 }).unwrap();
        let check = |fs: &mut Fs<Disk>| {
            let mut text = [0; 3];
            fs.read(id, 0, &mut text).unwrap();
            let muid = fs.attributes(id).unwrap().muid;
            let writer = if &text == b"old" { first } else { second };
            assert!([writer, "none"].contains(&muid.as_str()), "{text:?} of {muid:?}");
        };
        let before = fs.dev.clone();
        let mut disk = before.clone();
        fs.dev.log = Some(Vec::new());
        let by = By { uid: second, time: 200 };
        fs.write(id, 0, b"new", by).unwrap();
        assert_eq!(fs.attributes(id).unwrap().muid.as_str(), second);
        let log = fs.dev.log.take().unwrap();
        assert_eq!(log.len(), 3, "nobody's name, a text and a name");
        for write in &log {
            disk.set(write);
            check(&mut Fs::mount(disk.clone()).unwrap());
        }
        for block in (0..before.count).filter(|&at| before.block(at) != [0; BLOCK]) {
            let mut fs = Fs::mount(before.clone()).unwrap();
            fs.dev.failing.insert(block);
            let _ = fs.write(id, 0, b"new", by);
            fs.dev.failing.clear();
            check(&mut fs);
        }
        for writes in 0..3 {
            let mut fs = Fs::mount(before.clone()).unwrap();
            fs.dev.writes_left = writes;
            assert!(fs.write(id, 0, b"new", by).is_err());
            fs.dev.writes_left = usize::MAX;
            check(&mut fs);
        }
    }
}

/// When the disk fails to read, the groups stay as they were, which is said once, and the next look
/// that can reads them.
#[test]
fn groups_that_cannot_be_read_stay() {
    let mut fs = new_fs(400);
    fs.set_report(|text| SAID.with_borrow_mut(|said| said.push(text.to_string())));
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    list_ann(&mut fs, adm, "users");
    let table = fs.layout().table;
    let used: Vec<u32> =
        (table..fs.dev.count).filter(|&at| fs.dev.block(at) != [0; BLOCK]).collect();
    let failed = used.iter().filter(|&&at| {
        fs.dev.failing.insert(at);
        fs.known_groups = None;
        let groups = fs.new_groups();
        fs.dev.failing.remove(&at);
        groups.is_err_and(|err| err == ERR_DISK)
    });
    assert!(failed.count() >= 5, "the inodes, two directories and the list");
    assert_eq!(SAID.take(), [ERR_OLD_GROUPS]);
    let fails = |fs: &mut Fs<Disk>| {
        fs.dev.failing.extend(&used);
        assert!(fs.new_groups().is_err());
        fs.dev.failing.clear();
    };
    fs.new_groups().unwrap();
    fails(&mut fs);
    assert_eq!(SAID.take(), [ERR_OLD_GROUPS], "it could be read in between");
    fs.wstat(ROOT, &Stat { mode: DMDIR | 0o777, ..wanted() }, BY).unwrap();
    assert!(fs.new_groups().unwrap().is_some());
    fails(&mut fs);
    assert!(fs.new_groups().unwrap().is_some());
    assert_eq!(SAID.take(), [ERR_OPEN_GROUPS, ERR_OLD_GROUPS, ERR_OPEN_GROUPS]);
    fs.wstat(ROOT, &Stat { mode: DMDIR | 0o755, ..wanted() }, BY).unwrap();
    fs.known_groups = None;
    let groups = fs.new_groups().unwrap().unwrap();
    assert!(groups.has_member("dev", "ann"));
}

/// All files of some users and groups go to another, those of the others stay, and doing it again
/// finds nothing.  The new owner must be somebody.
#[test]
fn files_are_given_to_another_user() {
    let mut fs = new_fs(400);
    let who = |uid| By { uid, time: 100 };
    let files: Vec<Id> = (0..60)
        .map(|n| {
            let uid = ["none", "ann", "old"][n % 3];
            fs.create(ROOT, &format!("f{n}"), 0o644, who(uid)).unwrap()
        })
        .collect();
    fs.wstat(files[1], &Stat { gid: "none", ..wanted() }, who("ann")).unwrap();
    let gone = fs.create(ROOT, "gone", 0o644, who("none")).unwrap();
    fs.remove(gone, BY).unwrap();
    for name in ["a\n", "", "none", "ann,bob", "a/b", "a:b", "a b", ".x", &"x".repeat(28)] {
        assert_eq!(fs.give(&["none"], name), Err(ERR_BADOWNER), "{name}");
    }
    assert_eq!(fs.give(&["none", "old", "r9"], "r9"), Ok(41));
    for (n, &id) in files.iter().enumerate() {
        let file = fs.attributes(id).unwrap();
        let is_anns = n % 3 == 1;
        assert_eq!(file.uid.as_str(), if is_anns { "ann" } else { "r9" });
        assert_eq!(file.gid.as_str(), if n == 1 { "r9" } else { "glenda" });
        assert_eq!(file.muid.as_str(), ["none", "ann", "old"][n % 3]);
    }
    assert_eq!(fs.give(&["none", "old"], "r9"), Ok(0));
    let mut fs = fs.read_only();
    assert_eq!(fs.give(&["r9"], "ann"), Err(ERR_READONLY));
}

/// When the disk fails half way the rest can be given after the next mount.
#[test]
fn files_can_be_given_in_two_goes() {
    let mut fs = new_fs(400);
    let by = By { uid: "none", time: 100 };
    for n in 0..60 {
        fs.create(ROOT, &format!("f{n}"), 0o644, by).unwrap();
    }
    fs.dev.writes_left = 2;
    assert_eq!(fs.give(&["none"], "r9"), Err(ERR_DISK));
    assert_eq!(fs.give(&["none"], "r9"), Err(ERR_STOPPED));
    fs.dev.writes_left = usize::MAX;
    let mut fs = Fs::mount(fs.into_device()).unwrap();
    assert!((1..60).contains(&fs.give(&["none"], "r9").unwrap()));
    assert_eq!(fs.give(&["none"], "r9"), Ok(0));
}
