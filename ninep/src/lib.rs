//! The 9P2000 stat record: the [`Qid`] a device gives a file and the
//! [`Stat`] that describes it, with the [`encode`](Stat::encode) and
//! [`decode`](Stat::decode) that carry a record over the wire.  A record
//! is a fixed little-endian header — size, type, dev, qid, mode, atime,
//! mtime, length — followed by the name, uid, gid and muid as
//! null-terminated strings, and the size counts every byte of the record
//! including itself.  Both directions check every length: a buffer too
//! small to encode into is refused, and a record that is cut short of the
//! size it names, too short for its header, carries a type wider than the
//! byte the encode writes, or holds a string that is not text is refused
//! by the decode.

#![no_std]

/// The bit of a [`Qid`]'s type that marks a directory.
pub const QTDIR: u8 = 1 << 7;

/// The bit of a [`Stat`]'s mode that marks a directory.
pub const DMDIR: u32 = 1 << 31;

/// The error for a buffer too small to encode the record into.
pub const ERR_SHORT: &str = "buffer too short";

/// The error for a record too long for the size field, one whose size
/// field is too small for the header, or one whose type is wider than
/// the byte the encode writes.
pub const ERR_BADLEN: &str = "bad record length";

/// The error for a record cut short of the size it names, or a string in
/// one without its terminator.
pub const ERR_TRUNCATED: &str = "truncated record";

/// The error for a string in a record that is not valid text.
pub const ERR_BADSTR: &str = "bad string";

/// The identity of a file a device gives: the device's path number for
/// the file, a version that changes when the file changes, and a type
/// with [`QTDIR`] for a directory.  The path number is the device's own:
/// two devices may give the same number to two different files.  On the
/// wire the qid goes type, version, path, each little-endian.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Qid {
    /// The device's path number for the file.
    pub path: u64,
    /// The version of the file, which changes when the file changes.
    pub version: u32,
    /// The type of the file, with [`QTDIR`] for a directory.
    pub ty: u8,
}

impl Qid {
    /// Whether the qid names a directory.
    pub fn is_dir(&self) -> bool {
        self.ty & QTDIR != 0
    }
}

/// The stat of a file: the 9P2000 record that describes it.  The type,
/// dev, qid, mode, atime, mtime and length are numbers; the name, uid,
/// gid and muid are borrowed strings, the owner's name for now.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stat<'a> {
    /// The type of the file, as the qid's type.
    pub ty: u8,
    /// The device the file is on, its number in the device table.
    pub dev: u32,
    /// The device's identity for the file.
    pub qid: Qid,
    /// The file's mode, with [`DMDIR`] for a directory.
    pub mode: u32,
    /// The time the file was last read, zero until there is a clock.
    pub atime: u32,
    /// The time the file was last written, zero until there is a clock.
    pub mtime: u32,
    /// The length of the file in bytes.
    pub length: u64,
    /// The name of the file's owner.
    pub name: &'a str,
    /// The owner's user id.
    pub uid: &'a str,
    /// The owner's group id.
    pub gid: &'a str,
    /// The member user id of the file's owner.
    pub muid: &'a str,
}

/// The bytes of a record ahead of the strings: size, type, dev, qid,
/// mode, atime, mtime and length.
pub const HEADER_LEN: usize = 41;

impl Stat<'_> {
    /// Write the record into `buf`, returning its length, or an error
    /// when the record is too long for the size field or the buffer is
    /// too small to hold it: nothing is written then.
    pub fn encode(&self, buf: &mut [u8]) -> Result<usize, &'static str> {
        let mut size = HEADER_LEN;
        for s in [self.name, self.uid, self.gid, self.muid] {
            size += s.len() + 1;
        }
        if size > u16::MAX as usize {
            return Err(ERR_BADLEN);
        }
        if buf.len() < size {
            return Err(ERR_SHORT);
        }
        put_u16(&mut buf[0..2], size as u16);
        put_u16(&mut buf[2..4], self.ty as u16);
        put_u32(&mut buf[4..8], self.dev);
        buf[8] = self.qid.ty;
        put_u32(&mut buf[9..13], self.qid.version);
        put_u64(&mut buf[13..21], self.qid.path);
        put_u32(&mut buf[21..25], self.mode);
        put_u32(&mut buf[25..29], self.atime);
        put_u32(&mut buf[29..33], self.mtime);
        put_u64(&mut buf[33..41], self.length);
        let mut at = HEADER_LEN;
        for s in [self.name, self.uid, self.gid, self.muid] {
            buf[at..at + s.len()].copy_from_slice(s.as_bytes());
            buf[at + s.len()] = 0;
            at += s.len() + 1;
        }
        Ok(size)
    }

    /// Read the record at the start of `buf`, returning the [`Stat`] it
    /// holds with its strings borrowed from `buf`, or an error when the
    /// record is cut short of the size it names, too short for its
    /// header, carries a type wider than the byte the encode writes, or
    /// holds a string that is not text.  Bytes past the size the record
    /// names are left alone.
    pub fn decode(buf: &[u8]) -> Result<Stat<'_>, &'static str> {
        if buf.len() < 2 {
            return Err(ERR_TRUNCATED);
        }
        let size = get_u16(&buf[0..2]) as usize;
        if size < HEADER_LEN {
            return Err(ERR_BADLEN);
        }
        if size > buf.len() {
            return Err(ERR_TRUNCATED);
        }
        let ty = u8::try_from(get_u16(&buf[2..4])).map_err(|_| ERR_BADLEN)?;
        let dev = get_u32(&buf[4..8]);
        let qid = Qid { ty: buf[8], version: get_u32(&buf[9..13]), path: get_u64(&buf[13..21]) };
        let mode = get_u32(&buf[21..25]);
        let atime = get_u32(&buf[25..29]);
        let mtime = get_u32(&buf[29..33]);
        let length = get_u64(&buf[33..41]);
        let (name, rest) = take_str(&buf[HEADER_LEN..size])?;
        let (uid, rest) = take_str(rest)?;
        let (gid, rest) = take_str(rest)?;
        let (muid, _) = take_str(rest)?;
        Ok(Stat { ty, dev, qid, mode, atime, mtime, length, name, uid, gid, muid })
    }
}

/// Split off the first null-terminated string of `bytes`, returning it
/// and the rest after the terminator, or an error when there is no
/// terminator or the bytes before it are not text.
fn take_str(bytes: &[u8]) -> Result<(&str, &[u8]), &'static str> {
    let end = bytes.iter().position(|&b| b == 0).ok_or(ERR_TRUNCATED)?;
    let text = core::str::from_utf8(&bytes[..end]).map_err(|_| ERR_BADSTR)?;
    Ok((text, &bytes[end + 1..]))
}

fn put_u16(bytes: &mut [u8], value: u16) {
    bytes.copy_from_slice(&value.to_le_bytes());
}

fn put_u32(bytes: &mut [u8], value: u32) {
    bytes.copy_from_slice(&value.to_le_bytes());
}

fn put_u64(bytes: &mut [u8], value: u64) {
    bytes.copy_from_slice(&value.to_le_bytes());
}

fn get_u16(bytes: &[u8]) -> u16 {
    u16::from_le_bytes([bytes[0], bytes[1]])
}

fn get_u32(bytes: &[u8]) -> u32 {
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

fn get_u64(bytes: &[u8]) -> u64 {
    u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A stat with the fields the tests carry: a file of the root
    /// device, qid 7 version 2, owned by `r9`.
    fn sample() -> Stat<'static> {
        Stat {
            ty: 0,
            dev: 0,
            qid: Qid { path: 7, version: 2, ty: 0 },
            mode: 0,
            atime: 0,
            mtime: 0,
            length: 1234,
            name: "r9",
            uid: "r9",
            gid: "r9",
            muid: "r9",
        }
    }

    /// A record round trips through encode and decode: every field
    /// comes back as it went, and the size counts every byte, the
    /// header's 41 plus the four strings with their terminators.
    #[test]
    fn a_record_round_trips() {
        let stat = sample();
        let mut buf = [0xffu8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        assert_eq!(n, 53);
        assert_eq!(&buf[53..], &[0xff; 11]);
        let decoded = Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(decoded, stat);
    }

    /// A directory record carries the directory bits: the qid's type and
    /// the mode's.
    #[test]
    fn a_directory_record_carries_the_directory_bits() {
        let stat = Stat {
            ty: QTDIR,
            dev: 1,
            qid: Qid { path: 1, version: 0, ty: QTDIR },
            mode: DMDIR,
            atime: 0,
            mtime: 0,
            length: 0,
            name: "r9",
            uid: "r9",
            gid: "r9",
            muid: "r9",
        };
        let mut buf = [0u8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        let decoded = Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(decoded, stat);
        assert_eq!(decoded.qid.ty & QTDIR, QTDIR);
        assert_eq!(decoded.mode & DMDIR, DMDIR);
    }

    /// A buffer too small for the record refuses the encode: nothing is
    /// written, and one byte more holds it.
    #[test]
    fn a_buffer_too_short_refuses_the_encode() {
        let stat = sample();
        let mut buf = [0xa5u8; 53];
        assert_eq!(stat.encode(&mut buf[..52]), Err(ERR_SHORT));
        assert!(buf.iter().all(|&b| b == 0xa5));
        assert!(stat.encode(&mut buf).is_ok());
    }

    /// A record too long for the size field refuses the encode, however
    /// large the buffer: the size counts the record in two bytes.
    #[test]
    fn a_record_too_long_for_the_size_field_refuses_the_encode() {
        static LONG: [u8; 65_500] = [b'x'; 65_500];
        let long = core::str::from_utf8(&LONG).unwrap();
        let stat = Stat { name: long, ..sample() };
        let mut buf = [0u8; 65_600];
        assert_eq!(stat.encode(&mut buf), Err(ERR_BADLEN));
    }

    /// A record cut short of the size it names refuses the decode, by a
    /// byte or a page.
    #[test]
    fn a_truncated_record_refuses_the_decode() {
        let stat = sample();
        let mut buf = [0u8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        assert_eq!(Stat::decode(&buf[..n - 1]), Err(ERR_TRUNCATED));
        assert_eq!(Stat::decode(&buf[..1]), Err(ERR_TRUNCATED));
        assert_eq!(Stat::decode(&[]), Err(ERR_TRUNCATED));
    }

    /// A record whose size field is too small for the header refuses the
    /// decode: the fields have nowhere to sit.
    #[test]
    fn a_record_too_short_for_its_header_refuses_the_decode() {
        let stat = sample();
        let mut buf = [0u8; 64];
        stat.encode(&mut buf).expect("the buffer holds the record");
        put_u16(&mut buf[0..2], HEADER_LEN as u16 - 1);
        assert_eq!(Stat::decode(&buf), Err(ERR_BADLEN));
    }

    /// A string in a record without its terminator, or one that is not
    /// text, refuses the decode.
    #[test]
    fn a_string_that_is_not_a_string_refuses_the_decode() {
        let stat = sample();
        let mut buf = [0u8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        buf[n - 1] = b'x';
        assert_eq!(Stat::decode(&buf[..n]), Err(ERR_TRUNCATED));

        let mut buf = [0u8; 64];
        stat.encode(&mut buf).expect("the buffer holds the record");
        buf[HEADER_LEN] = 0xff;
        assert_eq!(Stat::decode(&buf[..n]), Err(ERR_BADSTR));
    }

    /// Bytes past the record the size names are left alone: an oversized
    /// buffer still decodes the record at its start.
    #[test]
    fn bytes_past_the_record_are_left_alone() {
        let stat = sample();
        let mut buf = [0u8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        buf[n..].fill(0x5a);
        assert_eq!(Stat::decode(&buf).expect("the record decodes"), stat);
    }
}
