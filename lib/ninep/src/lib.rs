//! The 9P2000 wire format.  The messages a client and a server exchange are
//! in [`msg`].  Here are the [`Qid`] a device gives a file and the [`Stat`]
//! that describes it, with the [`encode`](Stat::encode) and
//! [`decode`](Stat::decode) that carry a stat record over the wire.  A
//! record is, with every number little-endian and its width in bytes in
//! brackets:
//!
//! ```text
//! size[2] type[2] dev[4] qid.type[1] qid.vers[4] qid.path[8] mode[4]
//! atime[4] mtime[4] length[8] name[s] uid[s] gid[s] muid[s]
//! ```
//!
//! where `[s]` is a two-byte length and then that many bytes of UTF-8
//! text, with no terminator and no NUL in it.  The size counts the bytes
//! after itself, so the whole record, whose length [`record_len`] gives, is
//! two bytes longer, and at most [`RECORD_MAX`].  Both directions check
//! every length and string: a buffer too small to encode into is refused,
//! and the decode refuses a record cut short of the size it names, one whose
//! size is not exactly what its fields and strings take, and one that holds
//! a string that is not text or has a NUL in it.

#![no_std]

pub mod msg;

/// The bit of a [`Qid`]'s type that marks a directory.  A qid's type is the
/// top byte of the file's mode.
pub const QTDIR: u8 = 0x80;

/// The bit of a [`Qid`]'s type that marks an append-only file.
pub const QTAPPEND: u8 = 0x40;

/// The bit of a [`Qid`]'s type that marks a file one fid at a time may open.
pub const QTEXCL: u8 = 0x20;

/// The bit of a [`Qid`]'s type that marks an authentication file.
pub const QTAUTH: u8 = 0x08;

/// The bit of a [`Qid`]'s type that marks a temporary file.
pub const QTTMP: u8 = 0x04;

/// The type of a [`Qid`] with none of the bits: a plain file.
pub const QTFILE: u8 = 0;

/// The bit of a [`Stat`]'s mode that marks a directory.
pub const DMDIR: u32 = 0x8000_0000;

/// The bit of a [`Stat`]'s mode that marks an append-only file.
pub const DMAPPEND: u32 = 0x4000_0000;

/// The bit of a [`Stat`]'s mode that marks a file one fid at a time may open.
pub const DMEXCL: u32 = 0x2000_0000;

/// The bit of a [`Stat`]'s mode that marks the connection of a file server.  Here it is that of a
/// posted file that is only for mounts.
pub const DMMOUNT: u32 = 0x1000_0000;

/// The bit of a [`Stat`]'s mode that marks an authentication file.
pub const DMAUTH: u32 = 0x0800_0000;

/// The bit of a [`Stat`]'s mode that marks a temporary file.
pub const DMTMP: u32 = 0x0400_0000;

/// The error for a buffer too small to encode the record or message into.
pub const ERR_SHORT: &str = "buffer too short";

/// The error for a record, message or string too long for the field that
/// gives its length, or for a record or message whose size is not exactly
/// what its fields take.
pub const ERR_BADLEN: &str = "bad length";

/// The error for a buffer that does not hold the whole record or message
/// yet: more bytes may complete it.
pub const ERR_TRUNCATED: &str = "truncated";

/// The error for a string that is not valid text or has a NUL in it.
pub const ERR_BADSTR: &str = "bad string";

/// The identity of a file a device gives: the device's path number for
/// the file, a version that changes when the file changes, and a type
/// with [`QTDIR`] for a directory.  The path number is the device's own:
/// two devices may give the same number to two different files.  On the
/// wire the qid goes type, version, path, each little-endian.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Qid {
    /// The device's path number for the file.
    pub path: u64,
    /// The version of the file, which changes when the file changes.
    pub version: u32,
    /// The type of the file, of the `QT` bits: [`QTDIR`] for a directory.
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
    /// The type of the device the file is on, for the kernel's own use: a
    /// file of r9's own carries its qid's type, and one of a mounted server `M`.
    pub ty: u16,
    /// The device the file is on, its number in the device table.
    pub dev: u32,
    /// The device's identity for the file.
    pub qid: Qid,
    /// The file's permissions and `DM` bits: [`DMDIR`] for a directory.
    pub mode: u32,
    /// The time the file was last read, zero until there is a clock.
    pub atime: u32,
    /// The time the file was last written, zero until there is a clock.
    pub mtime: u32,
    /// The length of the file in bytes.
    pub length: u64,
    /// The name of the file.
    pub name: &'a str,
    /// The owner's user id.
    pub uid: &'a str,
    /// The owner's group id.
    pub gid: &'a str,
    /// The user id of the last to modify the file.
    pub muid: &'a str,
}

/// The bytes of a record's size field, which the size does not count.
const SIZE_LEN: usize = 2;

/// The bytes of a record ahead of the strings: size, type, dev, qid,
/// mode, atime, mtime and length.  The size field's own two bytes are
/// among them.
pub const HEADER_LEN: usize = 41;

/// The bytes of the length ahead of the text of each string.
pub const STR_HEADER_LEN: usize = 2;

/// The most bytes of a whole record, its size field included: a stat message
/// gives that length in two bytes.
pub const RECORD_MAX: usize = u16::MAX as usize;

/// The whole length of the record at the front of `buf`, its size field
/// included, which is how far on the next record starts.  Only the size
/// field is read: the record may run past the end of `buf`.  Fails when
/// `buf` is too short to hold the field.
pub fn record_len(buf: &[u8]) -> Result<usize, &'static str> {
    let size = buf.get(..SIZE_LEN).ok_or(ERR_TRUNCATED)?;
    Ok(SIZE_LEN + get_u16(size) as usize)
}

impl Stat<'_> {
    /// The record that asks a wstat to change nothing: every number all ones
    /// and every string empty.  A wstat sets the fields to change over it.
    pub const fn unchanged() -> Stat<'static> {
        Stat {
            ty: u16::MAX,
            dev: u32::MAX,
            qid: Qid { path: u64::MAX, version: u32::MAX, ty: u8::MAX },
            mode: u32::MAX,
            atime: u32::MAX,
            mtime: u32::MAX,
            length: u64::MAX,
            name: "",
            uid: "",
            gid: "",
            muid: "",
        }
    }

    /// Whether the file is a directory.
    pub fn is_dir(&self) -> bool {
        self.qid.is_dir()
    }

    /// The whole length of the record on the wire, its size field included,
    /// or an error when that is over [`RECORD_MAX`] or a string has a NUL in
    /// it.
    pub fn encoded_len(&self) -> Result<usize, &'static str> {
        let mut len = HEADER_LEN;
        for s in [self.name, self.uid, self.gid, self.muid] {
            len += str_len(s)?;
        }
        if len > RECORD_MAX { Err(ERR_BADLEN) } else { Ok(len) }
    }

    /// Write the record into `buf`, returning its whole length, or an error
    /// when [`encoded_len`](Stat::encoded_len) refuses the record or the
    /// buffer is too small to hold it: nothing is written then.
    pub fn encode(&self, buf: &mut [u8]) -> Result<usize, &'static str> {
        let len = self.encoded_len()?;
        if buf.len() < len {
            return Err(ERR_SHORT);
        }
        put_u16(&mut buf[0..2], (len - SIZE_LEN) as u16);
        put_u16(&mut buf[2..4], self.ty);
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
            let text = at + STR_HEADER_LEN;
            put_u16(&mut buf[at..text], s.len() as u16);
            at = text + s.len();
            buf[text..at].copy_from_slice(s.as_bytes());
        }
        Ok(len)
    }

    /// Read the record at the start of `buf`, returning the [`Stat`] it
    /// holds with its strings borrowed from `buf`, or an error when the
    /// record is cut short of the size it names, names a size that is over
    /// [`RECORD_MAX`] or not exactly what its fields and strings take, or
    /// holds a string that is not text or has a NUL in it.  Bytes past the
    /// end of the record are left alone.
    pub fn decode(buf: &[u8]) -> Result<Stat<'_>, &'static str> {
        let len = record_len(buf)?;
        if !(HEADER_LEN..=RECORD_MAX).contains(&len) {
            return Err(ERR_BADLEN);
        }
        let buf = buf.get(..len).ok_or(ERR_TRUNCATED)?;
        let ty = get_u16(&buf[2..4]);
        let dev = get_u32(&buf[4..8]);
        let qid = Qid { ty: buf[8], version: get_u32(&buf[9..13]), path: get_u64(&buf[13..21]) };
        let mode = get_u32(&buf[21..25]);
        let atime = get_u32(&buf[25..29]);
        let mtime = get_u32(&buf[29..33]);
        let length = get_u64(&buf[33..41]);
        let (name, rest) = take_str(&buf[HEADER_LEN..])?;
        let (uid, rest) = take_str(rest)?;
        let (gid, rest) = take_str(rest)?;
        let (muid, rest) = take_str(rest)?;
        if !rest.is_empty() {
            return Err(ERR_BADLEN);
        }
        Ok(Stat { ty, dev, qid, mode, atime, mtime, length, name, uid, gid, muid })
    }
}

/// The bytes the string `text` takes on the wire, its length included, or
/// an error when it is too long for that length or has a NUL in it.
pub(crate) fn str_len(text: &str) -> Result<usize, &'static str> {
    if text.len() > u16::MAX as usize {
        return Err(ERR_BADLEN);
    }
    if text.as_bytes().contains(&0) {
        return Err(ERR_BADSTR);
    }
    Ok(STR_HEADER_LEN + text.len())
}

/// Split off the string at the front of `bytes`, the rest of a record or
/// message, returning its text and what follows it, or an error when the
/// bytes end before the string does or the string is not text or has a NUL
/// in it.
pub(crate) fn take_str(bytes: &[u8]) -> Result<(&str, &[u8]), &'static str> {
    let (len, rest) = bytes.split_at_checked(STR_HEADER_LEN).ok_or(ERR_BADLEN)?;
    let (text, rest) = rest.split_at_checked(get_u16(len) as usize).ok_or(ERR_BADLEN)?;
    if text.contains(&0) {
        return Err(ERR_BADSTR);
    }
    Ok((core::str::from_utf8(text).map_err(|_| ERR_BADSTR)?, rest))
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

pub(crate) fn get_u16(bytes: &[u8]) -> u16 {
    u16::from_le_bytes([bytes[0], bytes[1]])
}

pub(crate) fn get_u32(bytes: &[u8]) -> u32 {
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

pub(crate) fn get_u64(bytes: &[u8]) -> u64 {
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
    /// comes back as it went, and the length is the header's 41 bytes plus
    /// the four strings with their lengths.
    #[test]
    fn a_record_round_trips() {
        let stat = sample();
        let mut buf = [0xffu8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        assert_eq!(n, 57);
        assert_eq!(record_len(&buf), Ok(57));
        assert_eq!(&buf[57..], &[0xff; 7]);
        let decoded = Stat::decode(&buf[..n]).expect("the record decodes");
        assert_eq!(decoded, stat);
    }

    /// A directory record carries the directory bits: the qid's type and
    /// the mode's.
    #[test]
    fn a_directory_record_carries_the_directory_bits() {
        let stat = Stat {
            ty: QTDIR as u16,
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
        assert!(stat.is_dir() && !sample().is_dir());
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
        let mut buf = [0xa5u8; 57];
        assert_eq!(stat.encode(&mut buf[..56]), Err(ERR_SHORT));
        assert!(buf.iter().all(|&b| b == 0xa5));
        assert!(stat.encode(&mut buf).is_ok());
    }

    /// A record over 65535 bytes in all refuses both directions, however large
    /// the buffer, though its size field could hold two bytes more.
    #[test]
    fn a_record_too_long_refuses_both_directions() {
        static LONG: [u8; 65_600] = [b'x'; 65_600];
        let long = core::str::from_utf8(&LONG).unwrap();
        let named = |len| Stat { name: &long[..len], ..sample() };
        let mut buf = [0u8; 65_700];
        let most = 65_535 - 55;
        assert_eq!(named(most).encode(&mut buf), Ok(65_535));
        assert_eq!(buf[..2], [0xfd, 0xff]);
        assert_eq!(Stat::decode(&buf), Ok(named(most)));
        assert_eq!(named(most + 1).encoded_len(), Err(ERR_BADLEN));
        assert_eq!(named(most + 1).encode(&mut buf), Err(ERR_BADLEN));
        assert_eq!(named(long.len()).encode(&mut buf), Err(ERR_BADLEN));
        for (total, fits) in [(65_535usize, true), (65_536, false), (65_537, false)] {
            let mut buf = [0u8; 65_700];
            let name = total - 49;
            put_u16(&mut buf[..2], (total - 2) as u16);
            put_u16(&mut buf[41..43], name as u16);
            buf[43..43 + name].fill(b'x');
            let decoded = Stat::decode(&buf).map(|stat| stat.name.len());
            assert_eq!(decoded, if fits { Ok(name) } else { Err(ERR_BADLEN) }, "{total}");
        }
    }

    /// A record cut short of the size it names refuses the decode, wherever
    /// the cut is.
    #[test]
    fn a_truncated_record_refuses_the_decode() {
        let mut buf = [0u8; 64];
        let n = sample().encode(&mut buf).expect("the buffer holds the record");
        for cut in 0..n {
            assert_eq!(Stat::decode(&buf[..cut]), Err(ERR_TRUNCATED));
        }
        assert_eq!(record_len(&buf[..1]), Err(ERR_TRUNCATED));
        assert_eq!(record_len(&buf[..2]), Ok(n));
    }

    /// A record whose size is not what its fields and strings take refuses
    /// the decode, whether the size is too small, down to nothing, or too
    /// large with the bytes there to fill it.
    #[test]
    fn a_size_that_disagrees_refuses_the_decode() {
        let mut buf = [0u8; 80];
        let n = sample().encode(&mut buf).expect("the buffer holds the record");
        let right = n - 2;
        for size in (0..=buf.len() - 2).filter(|&size| size != right) {
            put_u16(&mut buf[0..2], size as u16);
            assert_eq!(Stat::decode(&buf), Err(ERR_BADLEN), "size {size}");
        }
        put_u16(&mut buf[0..2], right as u16);
        assert_eq!(Stat::decode(&buf), Ok(sample()));
    }

    /// A string whose length does not agree with the record's size, in
    /// either direction, or one that is not text, refuses the decode.
    #[test]
    fn a_string_that_is_not_a_string_refuses_the_decode() {
        let mut good = [0u8; 64];
        let n = sample().encode(&mut good).expect("the buffer holds the record");
        for len in [0, 1, 3, 0xffff] {
            let mut buf = good;
            put_u16(&mut buf[n - 4..n - 2], len);
            assert_eq!(Stat::decode(&buf), Err(ERR_BADLEN));
        }
        let mut buf = good;
        buf[HEADER_LEN + STR_HEADER_LEN] = 0xff;
        assert_eq!(Stat::decode(&buf), Err(ERR_BADSTR));
    }

    /// A record is the bytes the protocol says, written out here by hand
    /// from its layout, in both directions.
    #[test]
    fn a_record_is_the_bytes_of_the_protocol() {
        let stat = Stat {
            ty: 0x0102,
            dev: 0x0304_0506,
            qid: Qid { path: 0x1112_1314_1516_1718, version: 0x0708_090a, ty: 0x80 },
            mode: 0x8000_01ed,
            atime: 0x2122_2324,
            mtime: 0x3132_3334,
            length: 0x4142_4344_4546_4748,
            name: "motd",
            uid: "glenda",
            gid: "",
            muid: "\u{e9}",
        };
        #[rustfmt::skip]
        let bytes = [
            0x3b, 0x00,
            0x02, 0x01,
            0x06, 0x05, 0x04, 0x03,
            0x80,
            0x0a, 0x09, 0x08, 0x07,
            0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11,
            0xed, 0x01, 0x00, 0x80,
            0x24, 0x23, 0x22, 0x21,
            0x34, 0x33, 0x32, 0x31,
            0x48, 0x47, 0x46, 0x45, 0x44, 0x43, 0x42, 0x41,
            0x04, 0x00, b'm', b'o', b't', b'd',
            0x06, 0x00, b'g', b'l', b'e', b'n', b'd', b'a',
            0x00, 0x00,
            0x02, 0x00, 0xc3, 0xa9,
        ];
        let mut buf = [0xffu8; 64];
        let n = stat.encode(&mut buf).expect("the buffer holds the record");
        assert_eq!(buf[..n], bytes);
        assert_eq!(Stat::decode(&bytes), Ok(stat));
    }

    /// The qid and mode bits are the protocol's numbers.
    #[test]
    fn the_type_and_mode_bits_are_the_protocols() {
        assert_eq!(
            [QTDIR, QTAPPEND, QTEXCL, QTAUTH, QTTMP, QTFILE],
            [0x80, 0x40, 0x20, 0x08, 0x04, 0x00]
        );
        assert_eq!(
            [DMDIR, DMAPPEND, DMEXCL, DMAUTH, DMTMP],
            [0x8000_0000, 0x4000_0000, 0x2000_0000, 0x0800_0000, 0x0400_0000]
        );
    }

    /// A NUL in any of the four strings refuses both directions, and the
    /// encode writes nothing.
    #[test]
    fn a_nul_in_a_string_refuses_both_directions() {
        for at in 0..4 {
            let with = |text| {
                let mut strings = ["r9"; 4];
                strings[at] = text;
                let [name, uid, gid, muid] = strings;
                Stat { name, uid, gid, muid, ..sample() }
            };
            let mut buf = [0xa5u8; 64];
            assert_eq!(with("a\0").encoded_len(), Err(ERR_BADSTR));
            assert_eq!(with("a\0").encode(&mut buf), Err(ERR_BADSTR));
            assert!(buf.iter().all(|&b| b == 0xa5));
            let n = with("aZ").encode(&mut buf).expect("the buffer holds the record");
            let nul = buf[..n].iter().position(|&b| b == b'Z').expect("the marker");
            buf[nul] = 0;
            assert_eq!(Stat::decode(&buf[..n]), Err(ERR_BADSTR));
        }
    }

    /// The record that changes nothing is all ones and four empty strings.
    #[test]
    fn the_unchanged_record_is_all_ones_and_empty_strings() {
        let mut bytes = [0xffu8; 49];
        bytes[..2].copy_from_slice(&[0x2f, 0x00]);
        bytes[41..].fill(0);
        let mut buf = [0u8; 49];
        assert_eq!(Stat::unchanged().encoded_len(), Ok(49));
        assert_eq!(Stat::unchanged().encode(&mut buf), Ok(49));
        assert_eq!(buf, bytes);
        assert_eq!(Stat::decode(&bytes), Ok(Stat::unchanged()));
    }

    /// Bytes past the end of the record are left alone: an oversized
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
