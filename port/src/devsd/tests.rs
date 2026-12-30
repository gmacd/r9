use super::*;
use crate::proc::{kproc, lock_for_test, reset_for_test};
use std::sync::{Mutex, MutexGuard, OnceLock};

/// A disk in memory that keeps what it was asked: whether it was a write, the sector and
/// the bytes.
struct Memory {
    geometry: Geometry,
    bytes: Mutex<Vec<u8>>,
    asked: Mutex<Vec<(bool, u64, usize)>>,

    /// The sector that can't be read or written.
    bad: u64,
}

impl Memory {
    fn new(sectors: usize, sector_size: usize) -> Memory {
        Memory {
            geometry: Geometry { sectors: sectors as u64, sector_size, is_read_only: false },
            bytes: Mutex::new((0..sectors * sector_size).map(pattern).collect()),
            asked: Mutex::new(Vec::new()),
            bad: u64::MAX,
        }
    }

    /// Note a request, and give where its bytes are.
    fn ask(&self, is_write: bool, sector: u64, len: usize) -> crate::Result<usize> {
        self.geometry.check(sector, len)?;
        assert_ne!(len, 0);
        crate::arch::splx(crate::arch::splhi());
        self.asked.lock().unwrap().push((is_write, sector, len));
        let count = (len / self.geometry.sector_size) as u64;
        if (sector..sector + count).contains(&self.bad) {
            return Err("bad sector");
        }
        Ok(sector as usize * self.geometry.sector_size)
    }

    fn asked(&self) -> Vec<(bool, u64, usize)> {
        core::mem::take(&mut self.asked.lock().unwrap())
    }
}

impl Disk for Memory {
    fn geometry(&self) -> Geometry {
        self.geometry
    }

    fn read(&self, sector: u64, skip: usize, buf: &mut [u8]) -> crate::Result<()> {
        assert!(skip < self.geometry.sector_size);
        let len = (skip + buf.len()).next_multiple_of(self.geometry.sector_size);
        let at = self.ask(false, sector, len)? + skip;
        buf.copy_from_slice(&self.bytes.lock().unwrap()[at..at + buf.len()]);
        Ok(())
    }

    fn write(&self, sector: u64, data: &[u8]) -> crate::Result<()> {
        let at = self.ask(true, sector, data.len())?;
        self.bytes.lock().unwrap()[at..at + data.len()].copy_from_slice(data);
        Ok(())
    }

    fn flush(&self) -> crate::Result<()> {
        self.asked.lock().unwrap().push((true, 0, 0));
        Ok(())
    }
}

fn pattern(n: usize) -> u8 {
    (n / 256 + n * 5) as u8
}

fn setup() -> MutexGuard<'static, ()> {
    let guard = lock_for_test();
    reset_for_test();
    let pid = kproc("a", |_| {}, 0);
    crate::mach::mach().current.store(pid, core::sync::atomic::Ordering::Relaxed);
    guard
}

/// Every write, whatever sectors it cuts, changes its bytes and no others, and a read
/// gives them back.
#[test]
#[cfg_attr(miri, ignore = "comparing the whole disk each time takes too long")]
fn bytes_are_written_and_read_at_any_offset() {
    let len = 32 * 512;
    for sector_size in [512, 4096] {
        for at in [0, 1, 511, 512, 513, 3000, 4095, 4096, 4099] {
            for n in [1, 2, 511, 512, 513, 1023, 4095, 4096, 4097, 8192] {
                let disk = Memory::new(len / sector_size, sector_size);
                let mut want: Vec<u8> = (0..len).map(pattern).collect();
                let data: Vec<u8> = (0..n).map(|n| !pattern(n * 3)).collect();
                want[at..at + n].copy_from_slice(&data);
                let wrote = write(&disk, &mut [0xee; PIECE], at as u64, &data);
                assert_eq!(wrote, Ok(n), "{n} at {at}");
                assert!(*disk.bytes.lock().unwrap() == want, "{n} at {at}");
                let mut buf = vec![0; n];
                assert_eq!(read(&disk, at as u64, &mut buf), Ok(n));
                assert_eq!(buf, data);
            }
        }
    }
}

#[test]
fn only_sectors_that_are_cut_are_read_first() {
    let disk = Memory::new(32, 512);
    let write = |at, n| {
        write(&disk, &mut [0; PIECE], at, &vec![1; n]).unwrap();
        disk.asked()
    };
    assert_eq!(write(512, 1024), [(true, 1, 1024)]);
    assert_eq!(write(520, 8), [(false, 1, 512), (true, 1, 512)]);
    assert_eq!(write(512, 8), [(false, 1, 512), (true, 1, 512)]);
    assert_eq!(write(520, 504), [(false, 1, 512), (true, 1, 512)]);
    assert_eq!(write(520, 1024), [(false, 1, 512), (false, 3, 512), (true, 1, 1536)]);
    assert_eq!(
        write(100, 5000),
        [(false, 0, 512), (true, 0, 4096), (false, 9, 512), (true, 8, 1024)]
    );
}

#[test]
fn a_read_stops_at_the_end() {
    let disk = Memory::new(4, 512);
    let mut buf = [0; 100];
    assert_eq!(read(&disk, 2000, &mut buf), Ok(48));
    assert_eq!(read(&disk, 2048, &mut buf), Ok(0));
    assert_eq!(read(&disk, u64::MAX, &mut buf), Ok(0));
    assert_eq!(write(&disk, &mut [0; PIECE], 2000, &buf), Ok(48));
}

/// What was done before a bad sector counts, and a bad sector that is cut is not written.
#[test]
fn an_error_after_the_first_piece_is_a_short_count() {
    let disk = Memory { bad: 9, ..Memory::new(32, 512) };
    assert_eq!(read(&disk, 100, &mut [0; 8000]), Ok(PIECE - 100));
    assert_eq!(read(&disk, 4096, &mut [0; 8000]), Err("bad sector"));
    assert_eq!(write(&disk, &mut [0; PIECE], 0, &[0; 8000]), Ok(PIECE));
    assert_eq!(write(&disk, &mut [0; PIECE], 9 * 512 + 1, &[0; 8]), Err("bad sector"));
    assert_eq!(disk.asked().last(), Some(&(false, 9, 512)));
}

fn chan(file: File) -> Arc<Chan> {
    Chan::new(dev::SD, file.qid(), b"/dev/x").unwrap()
}

/// A device with one disk of 16 sectors.
fn one_disk(is_read_only: bool) -> (Disks, &'static Memory) {
    static DISK: std::sync::OnceLock<[Memory; 2]> = std::sync::OnceLock::new();
    let disks = DISK.get_or_init(|| {
        [false, true].map(|is_read_only| {
            let disk = Memory::new(16, 512);
            Memory { geometry: Geometry { is_read_only, ..disk.geometry }, ..disk }
        })
    });
    let disk = &disks[usize::from(is_read_only)];
    let device = Disks::new();
    assert_eq!(device.register(disk), Ok(0));
    (device, disk)
}

#[test]
fn the_files_walk_and_stat() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    let walk = |dir, elem: &[u8]| device.walk(&chan(dir), elem).map(|node| File::of(node.qid));
    assert_eq!(walk(File::Root, b"sd0"), Ok(File::Disk(0)));
    assert_eq!(walk(File::Root, b"sd1"), Err(ERR_NOENT));
    assert_eq!(walk(File::Disk(0), b"data"), Ok(File::Part(0, DATA)));
    assert_eq!(walk(File::Disk(0), b"ctl"), Ok(File::Ctl(0)));
    assert_eq!(walk(File::Disk(0), b"sd0"), Err(ERR_NOENT));
    assert_eq!(walk(File::Part(0, DATA), b"data"), Err(ERR_NOENT));

    let mut record = [0; dev::RECORD_MAX];
    for (file, name, len) in [
        (File::Root, "x", 0),
        (File::Disk(0), "sd0", 0),
        (File::Part(0, DATA), "data", 8192),
        (File::Ctl(0), "ctl", 0),
    ] {
        let n = device.stat(&chan(file), &mut record).unwrap();
        let stat = ninep::Stat::decode(&record[..n]).unwrap();
        assert_eq!((stat.name, stat.length, stat.qid), (name, len, file.qid()));
    }
    assert_eq!(device.length(&chan(File::Part(0, DATA))), Ok(8192));

    let mut names = Vec::new();
    for dir in [File::Root, File::Disk(0)] {
        let n = device.read(&chan(dir), 0, &mut record).unwrap();
        let mut rest = &record[..n];
        while !rest.is_empty() {
            let len = 2 + usize::from(u16::from_le_bytes([rest[0], rest[1]]));
            names.push(String::from(ninep::Stat::decode(&rest[..len]).unwrap().name));
            rest = &rest[len..];
        }
    }
    assert_eq!(names, ["sd0", "ctl", "data"]);
}

#[test]
fn files_are_known_by_their_qids() {
    for n in 0..NDISKS {
        for file in [File::Root, File::Disk(n), File::Ctl(n), File::Part(n, DATA), File::Part(n, 9)]
        {
            assert_eq!(File::of(file.qid()), file);
        }
    }
}

#[test]
fn ctl_gives_the_geometry_and_flushes() {
    let _guard = setup();
    let (device, disk) = one_disk(false);
    let mut buf = [0; 64];
    let n = device.read(&chan(File::Ctl(0)), 0, &mut buf).unwrap();
    assert_eq!(&buf[..n], b"geometry 16 512\npart data 0 16\n");
    disk.asked();
    assert_eq!(device.write(&chan(File::Ctl(0)), 0, b"flush\n"), Ok(6));
    assert_eq!(disk.asked(), [(true, 0, 0)]);
    for bad in ["", "flush now", "delpart", "delpart fs x", "geometry 1 512", "\u{e9}"] {
        assert_eq!(device.write(&chan(File::Ctl(0)), 0, bad.as_bytes()), Err(ERR_BADARG), "{bad}");
    }
}

#[test]
fn a_write_past_the_end_fails() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    let data = chan(File::Part(0, DATA));
    assert_eq!(device.write(&data, 8192, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&data, u64::MAX, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&data, 8190, b"four"), Ok(2));
    assert_eq!(device.write(&data, 9000, b""), Ok(0));
}

#[test]
fn a_read_only_disk_is_not_written() {
    let _guard = setup();
    let (device, _) = one_disk(true);
    assert!(device.open(chan(File::Part(0, DATA)), OREAD).is_ok());
    assert_eq!(device.open(chan(File::Part(0, DATA)), ORDWR).err(), Some(ERR_PERM));
    assert_eq!(device.write(&chan(File::Part(0, DATA)), 0, b"x"), Err(ERR_PERM));
    assert_eq!(device.perm(File::Part(0, DATA).qid()), Ok(0o440));
}

/// One Chan at a time has a disk open for writing, and readers don't count.
#[test]
fn a_disk_is_open_for_writing_once() {
    let _guard = setup();
    let (device, disk) = one_disk(false);
    assert_eq!(device.register(disk), Ok(1));
    let open = |file, mode| device.open(chan(file), mode);
    let reader = open(File::Part(0, DATA), OREAD).unwrap();
    let writer = open(File::Part(0, DATA), ORDWR).unwrap();
    for mode in [OWRITE, ORDWR, OWRITE | OTRUNC] {
        assert_eq!(open(File::Part(0, DATA), mode).err(), Some(ERR_INUSE));
    }
    let others = [
        open(File::Part(0, DATA), OREAD),
        open(File::Ctl(0), ORDWR),
        open(File::Part(1, DATA), OWRITE),
    ];
    for other in others {
        device.close(&other.unwrap()).unwrap();
    }
    device.close(&reader).unwrap();
    assert_eq!(open(File::Part(0, DATA), OWRITE).err(), Some(ERR_INUSE));
    device.close(&writer).unwrap();
    assert!(open(File::Part(0, DATA), OWRITE).is_ok());
}

/// Write a message to the `ctl` of the first disk.
fn tell(device: &Disks, message: &str) -> crate::Result<()> {
    let wrote = device.write(&chan(File::Ctl(0)), 0, message.as_bytes())?;
    assert_eq!(wrote, message.len());
    Ok(())
}

/// The file of the partition `name` of the first disk.
fn part(device: &Disks, name: &str) -> crate::Result<File> {
    let node = device.walk(&chan(File::Disk(0)), name.as_bytes())?;
    Ok(File::of(node.qid))
}

#[test]
fn partitions_come_and_go() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    let text = || {
        let mut buf = [0; 200];
        let n = device.read(&chan(File::Ctl(0)), 0, &mut buf).unwrap();
        String::from_utf8(buf[..n].to_vec()).unwrap()
    };
    tell(&device, "part fs 8 16\n").unwrap();
    tell(&device, "part swap 2 9").unwrap();
    assert_eq!(text(), "geometry 16 512\npart data 0 16\npart fs 8 16\npart swap 2 9\n");
    for line in text().lines().skip(1) {
        assert_eq!(tell(&device, line), Ok(()));
    }
    let fs = part(&device, "fs").unwrap();
    assert_eq!(device.length(&chan(fs)), Ok(4096));
    for (message, err) in [
        ("part fs 8 15", ERR_EXISTS),
        ("part data 1 16", ERR_EXISTS),
        ("part a 8 17", disktable::ERR_RANGE),
        ("part ctl 8 16", disktable::ERR_NAME),
        ("part a 8", disktable::ERR_LINE),
        ("delpart data", ERR_PERM),
        ("delpart a", ERR_NOENT),
    ] {
        assert_eq!(tell(&device, message), Err(err), "{message}");
    }

    tell(&device, "delpart fs").unwrap();
    assert_eq!(part(&device, "fs"), Err(ERR_NOENT));
    tell(&device, "part fs 8 16").unwrap();
    assert_ne!(part(&device, "fs"), Ok(fs), "a qid is not given twice");
    assert_eq!(device.open(chan(fs), OREAD).err(), Some(ERR_NOENT));
    assert_eq!(device.read(&chan(fs), 0, &mut [0; 4]), Err(ERR_NOENT));
}

#[test]
fn there_is_room_for_a_table() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    for n in 1..NPARTS {
        tell(&device, &format!("part p{n} 0 1")).unwrap();
    }
    assert_eq!(tell(&device, "part more 0 1"), Err(ERR_NOMEM));
    tell(&device, "delpart p3").unwrap();
    assert_eq!(tell(&device, "part more 0 1"), Ok(()));
}

#[test]
fn a_line_of_ctl_has_room() {
    let name = "x".repeat(disktable::NAME_MAX);
    let line = part_line(&Partition { name: &name, start: u64::MAX, end: u64::MAX });
    assert_eq!(line.as_bytes().len(), LINE_MAX);
    assert_eq!(line.as_bytes().last(), Some(&b'\n'));
}

/// `ctl` reads the same in pieces of any length.
#[test]
fn ctl_is_read_in_pieces() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    tell(&device, "part fs 8 16").unwrap();
    let want = b"geometry 16 512\npart data 0 16\npart fs 8 16\n";
    for len in 1..=want.len() + 1 {
        let (mut got, mut buf) = (Vec::<u8>::new(), vec![0; len]);
        loop {
            let n = device.read(&chan(File::Ctl(0)), got.len() as u64, &mut buf).unwrap();
            if n == 0 {
                break;
            }
            assert_eq!(n, len.min(want.len() - got.len()));
            got.extend(&buf[..n]);
        }
        assert_eq!(got, want);
    }
    assert_eq!(device.read(&chan(File::Ctl(0)), u64::MAX, &mut [0; 9]), Ok(0));
}

/// A partition reads and writes its own sectors and none beside them.
#[test]
fn a_partition_is_its_sectors() {
    let _guard = setup();
    static DISKS: [OnceLock<Memory>; 2] = [const { OnceLock::new() }; 2];
    for (disk, sector_size) in DISKS.iter().zip([512, 4096]) {
        let disk = disk.get_or_init(|| Memory::new(16, sector_size));
        let device = Disks::new();
        device.register(disk).unwrap();
        check_sectors(&device, disk, sector_size);
    }
}

/// Look at the partition of the sectors 3 and 4 of `device`, which has `disk`.
fn check_sectors(device: &Disks, disk: &Memory, sector_size: usize) {
    let (start, len) = (3 * sector_size, 2 * sector_size);
    tell(device, "part fs 3 5").unwrap();
    let fs = chan(part(device, "fs").unwrap());
    assert_eq!(device.length(&fs), Ok(len as u64));
    let mut want = disk.bytes.lock().unwrap().clone();
    assert_eq!(device.write(&fs, len as u64 - 24, &[0xaa; 100]), Ok(24));
    assert_eq!(device.write(&fs, len as u64, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&fs, u64::MAX, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&fs, u64::MAX, b""), Ok(0));
    want[start + len - 24..start + len].fill(0xaa);
    assert!(*disk.bytes.lock().unwrap() == want);
    let mut buf = vec![0; len + 900];
    assert_eq!(device.read(&fs, 0, &mut buf), Ok(len));
    assert!(buf[..len] == want[start..start + len] && buf[len..] == [0; 900]);
    assert_eq!(device.read(&fs, len as u64, &mut buf), Ok(0));
    assert_eq!(device.read(&fs, u64::MAX, &mut buf), Ok(0));
}

/// A sector has one writer, whatever the partitions that it is opened by.
#[test]
fn partitions_that_overlap_have_one_writer() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    for message in ["part a 2 8", "part b 8 16", "part c 7 9"] {
        tell(&device, message).unwrap();
    }
    let open = |name, mode| device.open(chan(part(&device, name).unwrap()), mode);
    let a = open("a", ORDWR).unwrap();
    let b = open("b", OWRITE).unwrap();
    for name in ["a", "b", "c", "data"] {
        assert_eq!(open(name, OWRITE).err(), Some(ERR_INUSE), "{name}");
        device.close(&open(name, OREAD).unwrap()).unwrap();
    }
    device.close(&a).unwrap();
    assert_eq!(open("c", OWRITE).err(), Some(ERR_INUSE));
    device.close(&b).unwrap();
    let data = open("data", OWRITE).unwrap();
    assert_eq!(open("a", OWRITE).err(), Some(ERR_INUSE));
    device.close(&data).unwrap();
    device.close(&open("c", OWRITE).unwrap()).unwrap();
    for message in ["delpart a", "delpart b", "delpart c"] {
        assert_eq!(tell(&device, message), Ok(()), "a refused open is no open");
    }
}

#[test]
fn an_open_partition_stays() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    tell(&device, "part fs 8 16").unwrap();
    let open = |mode| device.open(chan(part(&device, "fs").unwrap()), mode).unwrap();
    let (reader, writer) = (open(OREAD), open(OWRITE));
    device.close(&writer).unwrap();
    assert_eq!(tell(&device, "delpart fs"), Err(ERR_INUSE));
    device.close(&reader).unwrap();
    assert_eq!(tell(&device, "delpart fs"), Ok(()));
}

/// Another writer is let in only when the whole write is done: wherever another process
/// can run in the middle of a write of two pieces, the turn is taken.
#[test]
fn a_writer_has_its_turn() {
    let mut in_the_middle = 0;
    for after in 0.. {
        let _guard = setup();
        let (device, disk) = one_disk(false);
        let device = Arc::new(device);
        disk.asked();
        let is_in_the_middle = Arc::new(Mutex::new(false));
        let other = {
            let (device, is_in_the_middle) = (Arc::clone(&device), Arc::clone(&is_in_the_middle));
            move || {
                let asked = disk.asked.lock().unwrap().len();
                *is_in_the_middle.lock().unwrap() = (1..4).contains(&asked);
                assert!(asked % 4 == 0 || device.0[0].writing.is_held(), "after {asked}");
            }
        };
        let write = || device.write(&chan(File::Part(0, DATA)), 100, &[1; 6000]);
        let (wrote, was_cut) = crate::arch::preempt_after(after, other, write);
        assert_eq!((wrote, disk.asked().len()), (Ok(6000), 4));
        in_the_middle += usize::from(*is_in_the_middle.lock().unwrap());
        if !was_cut {
            break;
        }
    }
    assert!(in_the_middle >= 3, "the write was hardly cut");
}

#[test]
fn a_wait_for_the_turn_ends_with_a_kill() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    device.0[0].writing.hold_for_test();
    crate::proc::kill_for_test(crate::proc::up().unwrap());
    let data = chan(File::Part(0, DATA));
    assert_eq!(device.write(&data, 0, b"x"), Err(dev::ERR_INTERRUPTED));
    assert_eq!(device.read(&data, 0, &mut [0; 4]), Ok(4));
    device.0[0].writing.release_for_test();
    assert_eq!(device.write(&data, 0, b"x"), Ok(1));
}

#[test]
fn there_is_room_for_four() {
    let device = Disks::new();
    let (_, disk) = one_disk(false);
    for n in 0..NDISKS {
        assert_eq!(device.register(disk), Ok(n));
    }
    assert_eq!(device.register(disk), Err(ERR_NOMEM));
}
