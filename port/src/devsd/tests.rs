use super::*;
use crate::proc::{kproc, lock_for_test, reset_for_test};
use std::sync::{Mutex, MutexGuard};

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
    assert_eq!(walk(File::Disk(0), b"data"), Ok(File::Data(0)));
    assert_eq!(walk(File::Disk(0), b"ctl"), Ok(File::Ctl(0)));
    assert_eq!(walk(File::Disk(0), b"sd0"), Err(ERR_NOENT));
    assert_eq!(walk(File::Data(0), b"data"), Err(ERR_NOENT));

    let mut record = [0; dev::RECORD_MAX];
    for (file, name, len) in [
        (File::Root, "x", 0),
        (File::Disk(0), "sd0", 0),
        (File::Data(0), "data", 8192),
        (File::Ctl(0), "ctl", 0),
    ] {
        let n = device.stat(&chan(file), &mut record).unwrap();
        let stat = ninep::Stat::decode(&record[..n]).unwrap();
        assert_eq!((stat.name, stat.length, stat.qid), (name, len, file.qid()));
    }
    assert_eq!(device.length(&chan(File::Data(0))), Ok(8192));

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
    assert_eq!(names, ["sd0", "data", "ctl"]);
}

#[test]
fn files_are_known_by_their_qids() {
    for n in 0..NDISKS {
        for file in [File::Root, File::Disk(n), File::Data(n), File::Ctl(n)] {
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
    assert_eq!(&buf[..n], b"geometry 16 512\n");
    disk.asked();
    assert_eq!(device.write(&chan(File::Ctl(0)), 0, b"flush\n"), Ok(6));
    assert_eq!(disk.asked(), [(true, 0, 0)]);
    assert_eq!(device.write(&chan(File::Ctl(0)), 0, b"part"), Err(ERR_BADARG));
}

#[test]
fn a_write_past_the_end_fails() {
    let _guard = setup();
    let (device, _) = one_disk(false);
    let data = chan(File::Data(0));
    assert_eq!(device.write(&data, 8192, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&data, u64::MAX, b"x"), Err(ERR_PAST_END));
    assert_eq!(device.write(&data, 8190, b"four"), Ok(2));
    assert_eq!(device.write(&data, 9000, b""), Ok(0));
}

#[test]
fn a_read_only_disk_is_not_written() {
    let _guard = setup();
    let (device, _) = one_disk(true);
    assert!(device.open(chan(File::Data(0)), OREAD).is_ok());
    assert_eq!(device.open(chan(File::Data(0)), ORDWR).err(), Some(ERR_PERM));
    assert_eq!(device.write(&chan(File::Data(0)), 0, b"x"), Err(ERR_PERM));
    assert_eq!(device.perm(File::Data(0).qid()), 0o440);
}

/// One Chan at a time has a disk open for writing, and readers don't count.
#[test]
fn a_disk_is_open_for_writing_once() {
    let _guard = setup();
    let (device, disk) = one_disk(false);
    assert_eq!(device.register(disk), Ok(1));
    let open = |file, mode| device.open(chan(file), mode);
    let reader = open(File::Data(0), OREAD).unwrap();
    let writer = open(File::Data(0), ORDWR).unwrap();
    for mode in [OWRITE, ORDWR, OWRITE | OTRUNC] {
        assert_eq!(open(File::Data(0), mode).err(), Some(ERR_INUSE));
    }
    let others =
        [open(File::Data(0), OREAD), open(File::Ctl(0), ORDWR), open(File::Data(1), OWRITE)];
    for other in others {
        device.close(&other.unwrap()).unwrap();
    }
    device.close(&reader).unwrap();
    assert_eq!(open(File::Data(0), OWRITE).err(), Some(ERR_INUSE));
    device.close(&writer).unwrap();
    assert!(open(File::Data(0), OWRITE).is_ok());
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
        let write = || device.write(&chan(File::Data(0)), 100, &[1; 6000]);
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
    let data = chan(File::Data(0));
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
