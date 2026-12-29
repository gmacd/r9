//! A new FAT32 file system with some files in its root directory, for firmware that reads its
//! files from one.  From Microsoft's "FAT File System Specification", 2000.

use crate::Result;

const SECTOR: usize = 512;

/// The fewest sectors before the first table: the boot sector, the count of what is free, and
/// their copies from [`BACKUP`] on.
const RESERVED: usize = 32;
const INFO: usize = 1;
const BACKUP: usize = 6;

/// What the first sector of a file is a multiple of, within the file system.
const ALIGN: usize = 8;

/// What the count of what is free says in place of the first free cluster when there is none.
const UNKNOWN: u32 = 0xffff_ffff;

/// The tables, which are copies.
const TABLES: usize = 2;

/// The fewest clusters, which are sectors here, that make a file system FAT32.
const CLUSTERS_MIN: usize = 65525;

/// The clusters that a table numbers but the file system hasn't, and the root's first cluster.
const FIRST_CLUSTER: usize = 2;

const END: u32 = 0x0fff_ffff;
const MEDIA: u8 = 0xf8;
const VOLUME: u8 = 0x08;
const ARCHIVE: u8 = 0x20;
const LONG_NAME: u8 = 0x0f;

/// The first day there is, 1980-01-01, which every file has: the same files make the same bytes.
const DATE: u16 = 1 << 5 | 1;

const ENTRY: usize = 32;

/// The characters of a long name in one entry, and where they are.
const LONG_PART: usize = 13;
const LONG_PLACES: [usize; LONG_PART] = [1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30];

/// The start of a file system of `sectors` that has `files`, each a name and its bytes.  What is
/// after it is all zeros.  The file system is `start` sectors into its disk.
pub fn format(sectors: u32, start: u32, files: &[(&str, &[u8])]) -> Result<Vec<u8>> {
    let total = sectors as usize;
    let per_table = SECTOR / 4;
    let table = (total.saturating_sub(RESERVED) + FIRST_CLUSTER).div_ceil(per_table + TABLES);
    let first = (RESERVED + TABLES * table).next_multiple_of(ALIGN);
    let reserved = first - TABLES * table;
    let clusters = total.saturating_sub(first);
    if clusters < CLUSTERS_MIN {
        return Err("too small for FAT32".into());
    }

    let mut root = entry(b"R9 BOOT    ", VOLUME, 0, 0).to_vec();
    let root_len: usize =
        files.iter().map(|(name, _)| (name.len().div_ceil(LONG_PART) + 1) * ENTRY).sum();
    let root_clusters = (root.len() + root_len).div_ceil(SECTOR);
    let mut chains = vec![root_clusters];
    let mut next = FIRST_CLUSTER + root_clusters;
    let mut shorts = Vec::new();
    for (name, data) in files {
        if files.iter().filter(|(other, _)| other.eq_ignore_ascii_case(name)).count() > 1 {
            return Err(format!("{name}: there twice").into());
        }
        let short = short_name(name, &shorts)?;
        shorts.push(short);
        let count = data.len().div_ceil(SECTOR);
        let size = u32::try_from(data.len())?;
        root.extend(long_entries(name, &short));
        root.extend(entry(&short, ARCHIVE, if count == 0 { 0 } else { next }, size));
        chains.push(count);
        next += count;
    }
    let used = next - FIRST_CLUSTER;
    if used > clusters {
        return Err("the files don't fit the boot partition".into());
    }

    let mut out = vec![0; (first + used) * SECTOR];
    for at in [0, BACKUP] {
        put(&mut out, at * SECTOR, &boot_sector(sectors, start, reserved, table));
        put(&mut out, (at + INFO) * SECTOR, &info_sector(clusters - used, next));
    }
    let mut numbers = vec![0x0fff_ff00 | u32::from(MEDIA), END];
    for count in chains {
        let from = numbers.len() as u32;
        numbers.extend((1..count as u32).map(|n| from + n));
        numbers.extend((count > 0).then_some(END));
    }
    let numbers: Vec<u8> = numbers.into_iter().flat_map(u32::to_le_bytes).collect();
    for copy in 0..TABLES {
        put(&mut out, (reserved + copy * table) * SECTOR, &numbers);
    }
    let mut cluster = 0;
    for data in [&root[..]].into_iter().chain(files.iter().map(|(_, data)| *data)) {
        put(&mut out, (first + cluster) * SECTOR, data);
        cluster += data.len().div_ceil(SECTOR);
    }
    Ok(out)
}

fn put(out: &mut [u8], at: usize, bytes: &[u8]) {
    out[at..at + bytes.len()].copy_from_slice(bytes);
}

/// The first sector.  Its clusters have one sector, and the 63 and 255 are a disk's shape, which
/// nothing uses.
fn boot_sector(sectors: u32, start: u32, reserved: usize, table: usize) -> [u8; SECTOR] {
    let mut out = [0; SECTOR];
    put(&mut out, 0, &[0xeb, 0x58, 0x90]);
    put(&mut out, 3, b"R9      ");
    put(&mut out, 11, &(SECTOR as u16).to_le_bytes());
    out[13] = 1;
    put(&mut out, 14, &(reserved as u16).to_le_bytes());
    out[16] = TABLES as u8;
    out[21] = MEDIA;
    put(&mut out, 24, &63u16.to_le_bytes());
    put(&mut out, 26, &255u16.to_le_bytes());
    put(&mut out, 28, &start.to_le_bytes());
    put(&mut out, 32, &sectors.to_le_bytes());
    put(&mut out, 36, &(table as u32).to_le_bytes());
    put(&mut out, 44, &(FIRST_CLUSTER as u32).to_le_bytes());
    put(&mut out, 48, &(INFO as u16).to_le_bytes());
    put(&mut out, 50, &(BACKUP as u16).to_le_bytes());
    out[64] = 0x80;
    out[66] = 0x29;
    put(&mut out, 67, b"r9r9");
    put(&mut out, 71, b"R9 BOOT    ");
    put(&mut out, 82, b"FAT32   ");
    put(&mut out, 510, &[0x55, 0xaa]);
    out
}

/// The sector that says how many clusters are free, and the first that is.
fn info_sector(free: usize, next: usize) -> [u8; SECTOR] {
    let next = if free == 0 { UNKNOWN } else { next as u32 };
    let mut out = [0; SECTOR];
    put(&mut out, 0, b"RRaA");
    put(&mut out, 484, b"rrAa");
    put(&mut out, 488, &(free as u32).to_le_bytes());
    put(&mut out, 492, &next.to_le_bytes());
    put(&mut out, 510, &[0x55, 0xaa]);
    out
}

fn entry(name: &[u8; 11], kind: u8, cluster: usize, size: u32) -> [u8; ENTRY] {
    let mut out = [0; ENTRY];
    let cluster = (cluster as u32).to_le_bytes();
    put(&mut out, 0, name);
    out[11] = kind;
    for at in [16, 18, 24] {
        put(&mut out, at, &DATE.to_le_bytes());
    }
    put(&mut out, 20, &cluster[2..]);
    put(&mut out, 26, &cluster[..2]);
    put(&mut out, 28, &size.to_le_bytes());
    out
}

/// A short name for `name` that isn't among `taken`: its own where that is one but for its case,
/// and else its start and a number.
fn short_name(name: &str, taken: &[[u8; 11]]) -> Result<[u8; 11]> {
    let is_plain = |byte: u8| byte.is_ascii_alphanumeric() || b"_-".contains(&byte);
    let (stem, extension) = name.rsplit_once('.').unwrap_or((name, ""));
    let is_right = |part: &str| part.bytes().all(|byte| is_plain(byte) || byte == b'.');
    if stem.is_empty() || stem.starts_with('.') || !is_right(name) || name.ends_with('.') {
        return Err(format!("{name}: not a name for the boot partition").into());
    }
    if name.len() > 255 {
        return Err(format!("{name}: name too long").into());
    }
    let plain: Vec<u8> = stem.bytes().filter(|&byte| byte != b'.').collect();
    let make = |stem: &[u8]| {
        let mut out = [b' '; 11];
        put(&mut out, 0, stem);
        put(&mut out, 8, &extension.as_bytes()[..extension.len().min(3)]);
        out.make_ascii_uppercase();
        out
    };
    if plain.len() == stem.len() && stem.len() <= 8 && extension.len() <= 3 {
        let short = make(&plain);
        if !taken.contains(&short) {
            return Ok(short);
        }
    }
    (1..=9)
        .map(|n| make(&[&plain[..plain.len().min(6)], format!("~{n}").as_bytes()].concat()))
        .find(|short| !taken.contains(short))
        .ok_or_else(|| format!("{name}: too many names like it").into())
}

/// The entries that hold the long name of the file that has the entry `short` after them.
fn long_entries(name: &str, short: &[u8; 11]) -> Vec<u8> {
    let sum = short.iter().fold(0u8, |sum, &byte| sum.rotate_right(1).wrapping_add(byte));
    let count = name.len().div_ceil(LONG_PART);
    let mut out = Vec::new();
    for part in (0..count).rev() {
        let mut long = [0; ENTRY];
        let last = if part + 1 == count { 0x40 } else { 0 };
        long[0] = last | (part as u8 + 1);
        long[11] = LONG_NAME;
        long[13] = sum;
        for (place, at) in LONG_PLACES.into_iter().zip(part * LONG_PART..) {
            let unit = match name.as_bytes().get(at) {
                Some(&byte) => u16::from(byte),
                None if at == name.len() => 0,
                None => 0xffff,
            };
            put(&mut long, place, &unit.to_le_bytes());
        }
        out.extend(long);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const SECTORS: u32 = 64 << 11;

    fn number(bytes: &[u8], at: usize) -> usize {
        u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
    }

    #[test]
    fn a_file_is_found_by_its_chain() {
        let long: Vec<u8> = (0..1500).map(|n| (n % 251) as u8).collect();
        let files = [("config.txt", &b"a=b\n"[..]), ("empty", b""), ("kernel_2712.img", &long)];
        let disk = format(SECTORS, 2048, &files).unwrap();
        assert_eq!(disk[..SECTOR], disk[BACKUP * SECTOR..][..SECTOR]);
        assert_eq!(number(&disk, 28), 2048);
        let table = number(&disk, 36) * SECTOR;
        let reserved = usize::from(u16::from_le_bytes([disk[14], disk[15]])) * SECTOR;
        let numbers = &disk[reserved..][..table];
        assert_eq!(numbers, &disk[reserved + table..][..table]);
        let first = reserved + TABLES * table;
        assert!(first.is_multiple_of(ALIGN * SECTOR));
        let next = number(&disk, SECTOR + 492);
        assert_eq!((number(numbers, (next - 1) * 4), number(numbers, next * 4)), (END as usize, 0));
        let last = &disk[first..first + SECTOR]
            .chunks(ENTRY)
            .find(|entry| entry.starts_with(b"KERNEL~1IMG"))
            .unwrap();
        let mut cluster = usize::from(u16::from_le_bytes([last[26], last[27]]));
        let mut data: Vec<u8> = Vec::new();
        while cluster != END as usize {
            data.extend(&disk[first + (cluster - FIRST_CLUSTER) * SECTOR..][..SECTOR]);
            cluster = number(numbers, cluster * 4);
        }
        assert_eq!(data.len(), 3 * SECTOR);
        assert_eq!(data[..number(last, 28)], long);
    }

    #[test]
    fn a_long_name_gets_a_short_one() {
        let mut taken = Vec::new();
        for (name, short) in [
            ("config.txt", b"CONFIG  TXT"),
            ("bcm2712-rpi-500.dtb", b"BCM271~1DTB"),
            ("bcm2712-rpi-5-b.dtb", b"BCM271~2DTB"),
            ("a.b.c", b"AB~1    C  "),
            ("README", b"README     "),
        ] {
            let made = short_name(name, &taken).unwrap();
            assert_eq!(made, *short, "{name}");
            taken.push(made);
        }
        for name in ["", ".x", "a/b", "a b", "a.", "é"] {
            assert!(short_name(name, &[]).is_err(), "{name}");
        }
    }

    #[test]
    fn what_does_not_fit_is_refused() {
        assert!(format(65536, 0, &[]).is_err());
        let empty = format(SECTORS, 0, &[]).unwrap();
        let free = number(&empty, SECTOR + 488);
        let large = vec![0; free * SECTOR + 1];
        assert!(format(SECTORS, 0, &[("a", &large)]).is_err());
        let full = format(SECTORS, 0, &[("a", &large[1..])]).unwrap();
        assert_eq!(full.len(), SECTORS as usize * SECTOR);
        assert_eq!(full[SECTOR + 488..][..8], [0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]);
        assert!(format(SECTORS, 0, &[("a", b""), ("A", b"")]).is_err());
    }
}
