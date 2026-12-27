/// The boot archive: a fixed set of files packed into one image the
/// kernel embeds, served under `/boot` by the root device.  The format
/// is defined once here and included by both sides: `xtask` (the writer
/// that packs the image) and `port` (the reader that serves it).
///
/// The image is a header, then one fixed-size record per entry, then
/// the file data:
///
/// - The header is 8 bytes: the magic `r9b\x01` (little-endian `u32`)
///   then the entry count (little-endian `u32`).
/// - Each record holds a `u32` path length (little-endian), that many
///   path bytes, then the data's `u64` offset and `u64` length, both
///   little-endian.  A path is relative to `/`, holds no NUL bytes, no
///   leading or trailing slash and no empty, `.` or `..` components,
///   and it is at most 64 bytes.  Records follow the header in no
///   particular order, with no padding between them.
/// - The data follows the records; each file's bytes start at an
///   8-byte aligned offset from the image's start, and each block is
///   padded to a multiple of 8 bytes.
///
/// The reader never trusts the image: every count, length and offset
/// is checked, arithmetic is checked, and a record that does not fit
/// the image is rejected, so a corrupted image reads as a missing
/// entry instead of a panic.
///
/// This file is included into a module on both sides and compiled
/// there; it uses neither `std` nor `alloc`, so it builds in the
/// kernel and in the task runner alike.
///
/// The archive's magic, the bytes `r9b\x01` read little-endian.
pub const BOOTFS_MAGIC: u32 = 0x0162_3972;

/// The header's size in bytes: the magic and the entry count.
pub const BOOTFS_HEADER: usize = 8;

/// The most path bytes an entry may hold.
pub const BOOTFS_PATH_MAX: usize = 64;

/// Why [`Writer::build`] refused an image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootfsError {
    /// A path is empty, too long, or holds a NUL byte, a leading or
    /// trailing slash, or an empty, `.` or `..` component.
    BadPath,
    /// The image does not hold every entry.
    Full,
}

/// The archive writer: packs `(path, data)` pairs into an image in a
/// caller-provided buffer.  The pairs are written in order, with no
/// ordering imposed on them beyond the format's.
pub struct Writer<'a> {
    out: &'a mut [u8],
    entries: &'a [(&'a str, &'a [u8])],
}

impl<'a> Writer<'a> {
    /// Take the output buffer and the entries to pack.  Nothing is
    /// written until [`build`](Writer::build) runs.
    pub fn new(out: &'a mut [u8], entries: &'a [(&'a str, &'a [u8])]) -> Self {
        Self { out, entries }
    }

    /// Lay out and write the image, returning its size in bytes.  The
    /// layout: the header, then the records, then the data blocks,
    /// each file's bytes starting at an 8-byte aligned offset and each
    /// block padded to a multiple of 8 bytes.  The buffer must hold
    /// all of it.
    pub fn build(&mut self) -> Result<usize, BootfsError> {
        let count = u32::try_from(self.entries.len()).map_err(|_| BootfsError::Full)?;
        let mut records_end = BOOTFS_HEADER;
        let mut data_span = 0usize;
        for (path, data) in self.entries {
            if valid_path(path).is_none() {
                return Err(BootfsError::BadPath);
            }
            records_end = records_end.checked_add(4 + path.len() + 16).ok_or(BootfsError::Full)?;
            data_span = data_span.checked_add(align8(data.len())).ok_or(BootfsError::Full)?;
        }
        let total = align8(records_end).checked_add(data_span).ok_or(BootfsError::Full)?;
        if total > self.out.len() {
            return Err(BootfsError::Full);
        }
        self.out[..4].copy_from_slice(&BOOTFS_MAGIC.to_le_bytes());
        self.out[4..8].copy_from_slice(&count.to_le_bytes());
        let mut pos = BOOTFS_HEADER;
        let mut at = align8(records_end);
        for (path, data) in self.entries {
            let bytes = path.as_bytes();
            let len = u32::try_from(bytes.len()).map_err(|_| BootfsError::Full)?;
            self.out[pos..pos + 4].copy_from_slice(&len.to_le_bytes());
            pos += 4;
            self.out[pos..pos + bytes.len()].copy_from_slice(bytes);
            pos += bytes.len();
            self.out[pos..pos + 8].copy_from_slice(&(at as u64).to_le_bytes());
            pos += 8;
            self.out[pos..pos + 8].copy_from_slice(&(data.len() as u64).to_le_bytes());
            pos += 8;
            self.out[at..at + data.len()].copy_from_slice(data);
            at = align8(at + data.len());
        }
        Ok(at)
    }
}

/// The size a record holds with an empty path: the path length field
/// and the offset and length fields.  A record's real size is this
/// plus its path bytes.
const RECORD_MIN: usize = 4 + 8 + 8;

/// Round `n` up to the next multiple of 8.
const fn align8(n: usize) -> usize {
    (n + 7) & !7
}

/// Check that `path` is a valid entry path, returning it when it is.
fn valid_path(path: &str) -> Option<&str> {
    if path.is_empty() || path.len() > BOOTFS_PATH_MAX || path.as_bytes().contains(&0) {
        return None;
    }
    if path.starts_with('/') || path.ends_with('/') {
        return None;
    }
    for part in path.split('/') {
        if part.is_empty() || part == "." || part == ".." {
            return None;
        }
    }
    Some(path)
}

/// The number of entries in `image`, or `None` when the image is not a
/// readable archive: too short, wrong magic, or a count the header
/// cannot hold records for.
pub fn count(image: &[u8]) -> Option<usize> {
    if image.len() < BOOTFS_HEADER {
        return None;
    }
    let magic = u32::from_le_bytes(image[0..4].try_into().ok()?);
    if magic != BOOTFS_MAGIC {
        return None;
    }
    let count = u32::from_le_bytes(image[4..8].try_into().ok()?);
    let count = usize::try_from(count).ok()?;
    let records = count.checked_mul(RECORD_MIN)?;
    if records.checked_add(BOOTFS_HEADER)? > image.len() {
        return None;
    }
    Some(count)
}

/// The `index`th entry of `image` — its path bytes and its data — or
/// `None` when the image holds no such entry or the entry does not
/// fit: the image is not an archive, the index is out of range, a
/// record runs past the image's end, or a record's data does not.
/// The image is never trusted beyond these checks.
pub fn entry(image: &[u8], index: usize) -> Option<(&[u8], &[u8])> {
    let count = count(image)?;
    if index >= count {
        return None;
    }
    let mut at = BOOTFS_HEADER;
    for _ in 0..index {
        at = skip_record(image, at)?;
    }
    let path_len = read_u32(image, at)?;
    if path_len == 0 || path_len > BOOTFS_PATH_MAX {
        return None;
    }
    let path = image.get(at.checked_add(4)?..at.checked_add(4)?.checked_add(path_len)?)?;
    let rec = at.checked_add(4)?.checked_add(path_len)?;
    let offset = read_u64(image, rec)?;
    let length = read_u64(image, rec.checked_add(8)?)?;
    if offset < BOOTFS_HEADER || offset % 8 != 0 || offset.checked_add(length)? > image.len() {
        return None;
    }
    Some((path, &image[offset..offset.checked_add(length)?]))
}

/// The size of the record starting at `at`, moving `at` past it.
fn skip_record(image: &[u8], at: usize) -> Option<usize> {
    let path_len = read_u32(image, at)?;
    let rec = at.checked_add(4)?.checked_add(path_len)?;
    rec.checked_add(16)
}

/// Read the little-endian `u32` at `at` as a `usize`, or `None` when
/// the four bytes do not fit the image.
fn read_u32(image: &[u8], at: usize) -> Option<usize> {
    let bytes: [u8; 4] = image.get(at..at.checked_add(4)?)?.try_into().ok()?;
    usize::try_from(u32::from_le_bytes(bytes)).ok()
}

/// Read the little-endian `u64` at `at` as a `usize`, or `None` when
/// the eight bytes do not fit the image.
fn read_u64(image: &[u8], at: usize) -> Option<usize> {
    let bytes: [u8; 8] = image.get(at..at.checked_add(8)?)?.try_into().ok()?;
    usize::try_from(u64::from_le_bytes(bytes)).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build(entries: &[(&str, &[u8])]) -> Vec<u8> {
        let mut out = vec![0u8; 4096];
        let size = Writer::new(&mut out, entries).build().expect("the image packs");
        out.truncate(size);
        out
    }

    #[test]
    fn empty_archive_reads_as_empty() {
        let image = build(&[]);
        assert_eq!(count(&image), Some(0));
        assert_eq!(entry(&image, 0), None);
    }

    #[test]
    fn one_entry_round_trips() {
        let image = build(&[("bin/halt", b"\x7fELF data")]);
        assert_eq!(count(&image), Some(1));
        assert_eq!(
            entry(&image, 0),
            Some((&b"bin/halt"[..], &b"\x7fELF data"[..]))
        );
        assert_eq!(entry(&image, 1), None);
    }

    #[test]
    fn entries_round_trip_in_order() {
        let entries: [(&str, &[u8]); 3] = [
            ("bin/init", b"init bytes"),
            ("lib/motd", b"message of the day\n"),
            ("bin/halt", b""),
        ];
        let image = build(&entries);
        assert_eq!(count(&image), Some(entries.len()));
        for (i, (path, data)) in entries.iter().enumerate() {
            assert_eq!(entry(&image, i), Some((path.as_bytes(), *data)));
        }
    }

    #[test]
    fn data_starts_aligned() {
        let image = build(&[("a", b"x"), ("b", b"yz")]);
        let rec = BOOTFS_HEADER;
        let path_len = u32::from_le_bytes(image[rec..rec + 4].try_into().unwrap()) as usize;
        let offset_at = rec + 4 + path_len;
        let offset = u64::from_le_bytes(image[offset_at..offset_at + 8].try_into().unwrap());
        assert!(offset >= BOOTFS_HEADER as u64);
        assert_eq!(offset % 8, 0);
    }

    #[test]
    fn bad_images_read_as_no_entries() {
        let good = build(&[("bin/init", b"bytes")]);
        let mut truncated = good.clone();
        truncated.truncate(BOOTFS_HEADER + 5);
        assert_eq!(count(&truncated), None);

        let mut wrong_magic = good.clone();
        wrong_magic[0] ^= 0xff;
        assert_eq!(count(&wrong_magic), None);

        let mut huge_count = good.clone();
        huge_count[4..].fill(0xff);
        assert_eq!(count(&huge_count), None);

        assert_eq!(count(&[]), None);
        assert_eq!(count(&[0, 1, 2, 3, 4, 5, 6, 7]), None);
    }

    #[test]
    fn corrupt_records_are_rejected() {
        let mut image = build(&[("bin/init", b"bytes")]);
        image[BOOTFS_HEADER] = 0;
        assert_eq!(entry(&image, 0), None);

        let mut image = build(&[("bin/init", b"bytes")]);
        let length_at = BOOTFS_HEADER + 4 + 8 + 8;
        image[length_at..length_at + 8].fill(0xff);
        assert_eq!(entry(&image, 0), None);

        let mut image = build(&[("bin/init", b"bytes")]);
        let offset_at = BOOTFS_HEADER + 4 + 8;
        image[offset_at] = 3;
        assert_eq!(entry(&image, 0), None);
    }

    #[test]
    fn writer_refuses_bad_paths() {
        let mut out = vec![0u8; 4096];
        for path in ["", "/boot", "boot/", "a//b", ".", "..", "a/./b", "a/../b"] {
            assert_eq!(
                Writer::new(&mut out, &[(path, b"x")]).build(),
                Err(BootfsError::BadPath),
                "path {path:?} must be refused"
            );
        }
        let long = ["a"; BOOTFS_PATH_MAX + 1].join("/");
        assert_eq!(
            Writer::new(&mut out, &[(&long, b"x")]).build(),
            Err(BootfsError::BadPath)
        );
    }

    #[test]
    fn writer_refuses_a_full_image() {
        let mut out = [0u8; 16];
        assert_eq!(
            Writer::new(&mut out, &[("bin/init", &[0u8; 4096])]).build(),
            Err(BootfsError::Full)
        );
    }
}
