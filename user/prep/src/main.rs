//! Plan 9's `prep`, without its editor: the partitions of a disk, such as `/dev/sd0/data`, or
//! of any other file, which has sectors of 512 bytes.
//!
//! `prep -p file` reads the partition table and prints a line for each partition.  Each is
//! a message to the disk's `ctl`, which makes the partition: `prep -p data >ctl`.  Without a
//! table nothing is printed.  A partition whose place has changed must be deleted first, with
//! `echo delpart name >ctl`.
//!
//! `prep -w file name size ...` writes a table with these partitions, one after another in the
//! order given.  A size is in bytes, or with a K, M or G, and `-` is all that is left.  What was
//! in the partitions stays where it was on the disk.  The kernel is not told.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};

use disktable::{SECTOR, SECTOR_LEN, Table};
use libr9::{Error, File, path};

const ERR_PART: &str = "not a whole disk";
const ERR_GEOMETRY: &str = "bad geometry";
const ERR_SIZE: &str = "bad size";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut is_write = None;
    while let Some(flag) = flags.next_flag() {
        match (flag, is_write) {
            ('p', None) => is_write = Some(false),
            ('w', None) => is_write = Some(true),
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    let (Some(is_write), Some(name)) = (is_write, operands.next()) else { usage() };
    let sizes: Vec<&str> = operands.collect();
    if is_write == sizes.is_empty() || sizes.len() % 2 != 0 {
        usage();
    }
    let done = if is_write { write(name, &sizes) } else { print(name) };
    done.unwrap_or_else(|err| libr9::fail(name, err));
}

fn usage() -> ! {
    libr9::usage("prep -p file | prep -w file name size ...")
}

/// A disk or another file.
struct Disk {
    file: File,
    control: Option<String>,
    sectors: u64,
    sector_size: u64,
}

impl Disk {
    fn open(name: &str, mode: u64) -> Result<Disk, Error> {
        let file = File::open(name, mode)?;
        let path = file.path()?;
        let Some(dir) = path::disk_dir(&path) else {
            let sector_size = SECTOR_LEN as u64;
            let sectors = file.stat()?.length / sector_size;
            return Ok(Disk { file, control: None, sectors, sector_size });
        };
        if path::base_name(&path) != disktable::WHOLE {
            return Err(ERR_PART.into());
        }
        let control = format!("{dir}/ctl");
        let (sectors, sector_size) = geometry(&control)?;
        Ok(Disk { file, control: Some(control), sectors, sector_size })
    }

    /// Where the table is, in bytes.
    fn table_at(&self) -> i64 {
        (SECTOR * self.sector_size) as i64
    }
}

/// The sectors of the disk of the file `control`, and the bytes of one.
fn geometry(control: &str) -> Result<(u64, u64), Error> {
    let mut buf = [0; 64];
    let file = File::open(control, libr9::OREAD)?;
    let len = libr9::pread(file.fd(), &mut buf, 0).ok_or_else(libr9::last_error)?;
    let line = buf[..len].split(|&byte| byte == b'\n').next().unwrap_or(&[]);
    let mut words = core::str::from_utf8(line).unwrap_or("").split(' ');
    let is_geometry = words.next() == Some("geometry");
    let mut number = || words.next()?.parse::<u64>().ok();
    match (number(), number()) {
        (Some(sectors), Some(size)) if is_geometry && size > 0 => Ok((sectors, size)),
        _ => Err(ERR_GEOMETRY.into()),
    }
}

/// Print the messages that make the partitions of the table on the disk `name`.
fn print(name: &str) -> Result<(), Error> {
    let disk = Disk::open(name, libr9::OREAD)?;
    let mut sector = [0; SECTOR_LEN];
    let mut len = 0;
    while len < SECTOR_LEN {
        match libr9::pread(disk.file.fd(), &mut sector[len..], disk.table_at() + len as i64) {
            Some(0) => break,
            Some(more) => len += more,
            None => return Err(libr9::last_error()),
        }
    }
    for partition in Table::decode(&sector[..len], disk.sectors)?.partitions() {
        libr9::println!("{partition}");
    }
    Ok(())
}

/// Write a table to the disk `name`, with a partition for each name and size in `sizes`.
fn write(name: &str, sizes: &[&str]) -> Result<(), Error> {
    let disk = Disk::open(name, libr9::ORDWR)?;
    let mut table = Table::new(disk.sectors);
    for &[name, size] in sizes.as_chunks().0 {
        let count = match size {
            "-" => None,
            size => match disktable::parse_size(size) {
                Some(size) if size % disk.sector_size == 0 => Some(size / disk.sector_size),
                _ => return Err(ERR_SIZE.into()),
            },
        };
        table.append(name, count)?;
    }
    disk.file.write_at(&table.encode()?, disk.table_at())?;
    match disk.control {
        Some(control) => File::open(&control, libr9::OWRITE)?.write(b"flush"),
        None => Ok(()),
    }
}
