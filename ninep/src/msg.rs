//! The 9P2000 messages: [`T`], what a client sends, and [`R`], what a
//! server sends back, with the [`encode`](T::encode) and
//! [`decode`](T::decode) that carry one message at a time.  A message is,
//! with every number little-endian and its width in bytes in brackets:
//!
//! ```text
//! size[4] type[1] tag[2] body
//! ```
//!
//! where the size counts the whole message, its own four bytes included, so
//! a message is at least seven bytes.  Strings and data borrow from the
//! buffer they were decoded from: the codec allocates nothing.  The decode
//! says [`ERR_TRUNCATED`] only when the buffer does not hold the whole
//! message yet, and refuses for good a size under seven, an unknown type, a
//! body cut short or with bytes left over, a walk of more than [`MAXWELEM`]
//! names or qids, a count that is not the bytes present, and a string that is
//! not UTF-8 or has a NUL in it.  [`message_len`] says how long the message
//! at the front of a buffer is, for a reader that has only part of one.
//!
//! There is no authentication: [`T::Auth`] decodes so that a server can
//! answer it with [`R::Error`], and an attach carries [`NOFID`] as its afid.
//! Rauth has its number, [`RAUTH`], but no variant of [`R`], since no server
//! here grants a Tauth and no client here sends one: it decodes as an unknown
//! type.

use crate::{
    ERR_BADLEN, ERR_SHORT, ERR_TRUNCATED, Qid, Stat, get_u16, get_u32, get_u64, str_len, take_str,
};

/// The type of Tversion, the first message of a connection.
pub const TVERSION: u8 = 100;
/// The type of Rversion.
pub const RVERSION: u8 = 101;
/// The type of Tauth, which a server answers with [`R::Error`].
pub const TAUTH: u8 = 102;
/// The type of Rauth, which has no variant of [`R`].
pub const RAUTH: u8 = 103;
/// The type of Tattach.
pub const TATTACH: u8 = 104;
/// The type of Rattach.
pub const RATTACH: u8 = 105;
/// The type of Rerror.
pub const RERROR: u8 = 107;
/// The type of Tflush.
pub const TFLUSH: u8 = 108;
/// The type of Rflush.
pub const RFLUSH: u8 = 109;
/// The type of Twalk.
pub const TWALK: u8 = 110;
/// The type of Rwalk.
pub const RWALK: u8 = 111;
/// The type of Topen.
pub const TOPEN: u8 = 112;
/// The type of Ropen.
pub const ROPEN: u8 = 113;
/// The type of Tcreate.
pub const TCREATE: u8 = 114;
/// The type of Rcreate.
pub const RCREATE: u8 = 115;
/// The type of Tread.
pub const TREAD: u8 = 116;
/// The type of Rread.
pub const RREAD: u8 = 117;
/// The type of Twrite.
pub const TWRITE: u8 = 118;
/// The type of Rwrite.
pub const RWRITE: u8 = 119;
/// The type of Tclunk.
pub const TCLUNK: u8 = 120;
/// The type of Rclunk.
pub const RCLUNK: u8 = 121;
/// The type of Tremove.
pub const TREMOVE: u8 = 122;
/// The type of Rremove.
pub const RREMOVE: u8 = 123;
/// The type of Tstat.
pub const TSTAT: u8 = 124;
/// The type of Rstat.
pub const RSTAT: u8 = 125;
/// The type of Twstat.
pub const TWSTAT: u8 = 126;
/// The type of Rwstat.
pub const RWSTAT: u8 = 127;

/// The tag of a Tversion, which no other message uses; its reply carries it
/// back.
pub const NOTAG: u16 = 0xffff;

/// The fid that means no fid: the afid of an attach that needs no auth.
pub const NOFID: u32 = 0xffff_ffff;

/// The most names a walk carries and the most qids a reply to a walk
/// carries.
pub const MAXWELEM: usize = 16;

/// The bytes of a message to leave for all but the data of a read or a write,
/// enough for either: [`max_data`] takes them off an msize.
pub const IOHDRSZ: u32 = 24;

/// The version string of the protocol.
pub const VERSION: &str = "9P2000";

/// The open mode for reading.  One of this, [`OWRITE`], [`ORDWR`] and
/// [`OEXEC`] is the mode of a [`T::Open`] or [`T::Create`], with [`OTRUNC`]
/// and [`ORCLOSE`] or-ed in; the other bits are zero.
pub const OREAD: u8 = 0;
/// The open mode for writing.
pub const OWRITE: u8 = 1;
/// The open mode for reading and writing.
pub const ORDWR: u8 = 2;
/// The open mode for execution.
pub const OEXEC: u8 = 3;
/// The bit of an open mode that truncates the file.
pub const OTRUNC: u8 = 0x10;
/// The bit of an open mode that removes the file when the fid is clunked.
pub const ORCLOSE: u8 = 0x40;

/// The error for a message whose type is not one of the module's.
pub const ERR_BADTYPE: &str = "bad message type";

/// The error for a walk of more than [`MAXWELEM`] names or a reply to a
/// walk of more than [`MAXWELEM`] qids.
pub const ERR_TOOMANY: &str = "too many names or qids";

/// The bytes of a message ahead of its body: size, type and tag.
const HEADER: usize = 7;

/// The bytes of a qid: type, version and path.
const QID_LEN: usize = 13;

/// The bytes of the count ahead of the elements of a walk or of a stat record.
const COUNT_LEN: usize = 2;

/// The names of a [`T::Walk`].
pub type Names<'a> = Elems<&'a str>;

/// The qids of an [`R::Walk`].
pub type Qids = Elems<Qid>;

/// The elements of a walk, names or qids, in order: never more than
/// [`MAXWELEM`].
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Elems<E> {
    count: usize,
    all: [E; MAXWELEM],
}

impl<E: Copy + Default> Elems<E> {
    /// The elements `elems`, or an error when there are more than
    /// [`MAXWELEM`].
    pub fn new(elems: &[E]) -> Result<Elems<E>, &'static str> {
        let mut new = Elems { count: elems.len(), ..Elems::default() };
        new.all.get_mut(..elems.len()).ok_or(ERR_TOOMANY)?.copy_from_slice(elems);
        Ok(new)
    }

    /// The elements.
    pub fn as_slice(&self) -> &[E] {
        &self.all[..self.count]
    }
}

/// A message a client sends: its type is one of the `T` constants and its
/// strings and data borrow from the buffer it was decoded from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum T<'a> {
    /// The first message, sent with [`NOTAG`]: the largest message and the
    /// version the client proposes.  It resets the connection and clunks
    /// every fid.
    Version {
        /// The most bytes of a message either side may send, its size field
        /// included.
        msize: u32,
        /// The version string, [`VERSION`] for this protocol.
        version: &'a str,
    },
    /// A request to authenticate, which a server answers with
    /// [`R::Error`]: the fid to authenticate on and the two names.
    Auth {
        /// The fid to authenticate on.
        afid: u32,
        /// The user's name.
        uname: &'a str,
        /// The account to authenticate as.
        aname: &'a str,
    },
    /// The message that opens a fid: the fids, the user's name and the
    /// file name to attach to.
    Attach {
        /// The fid to attach.
        fid: u32,
        /// The fid to authenticate on, [`NOFID`] when there is none.
        afid: u32,
        /// The user's name.
        uname: &'a str,
        /// The name to attach to.
        aname: &'a str,
    },
    /// A request to cancel an earlier message: its tag.
    Flush {
        /// The tag of the message to cancel.
        oldtag: u16,
    },
    /// A walk: the fid to walk from, the fid to walk to, and the names to
    /// walk, at most [`MAXWELEM`] of them.
    Walk {
        /// The fid to walk from.
        fid: u32,
        /// The fid the walk lands on.
        newfid: u32,
        /// The names to walk, in order.  None makes `newfid` the same file
        /// as `fid`.
        names: Names<'a>,
    },
    /// An open: the fid to open and the mode to open it with.
    Open {
        /// The fid to open.
        fid: u32,
        /// The mode: [`OREAD`], [`OWRITE`], [`ORDWR`] or [`OEXEC`], with
        /// [`OTRUNC`] and [`ORCLOSE`] or-ed in.
        mode: u8,
    },
    /// A create: the directory's fid, which becomes the new file's, and the
    /// new file's name, permissions and open mode.
    Create {
        /// The fid of the directory, then of the new file.
        fid: u32,
        /// The name of the new file.
        name: &'a str,
        /// The permissions of the new file, with [`DMDIR`](crate::DMDIR) for
        /// a directory.
        perm: u32,
        /// The mode to open the new file with, as in [`T::Open`].
        mode: u8,
    },
    /// A read: the fid, the offset and the most bytes to read.
    Read {
        /// The fid to read.
        fid: u32,
        /// The offset to read from.
        offset: u64,
        /// The most bytes to read.
        count: u32,
    },
    /// A write: the fid, the offset and the bytes to write, whose length
    /// is the count the wire carries.
    Write {
        /// The fid to write.
        fid: u32,
        /// The offset to write at.
        offset: u64,
        /// The bytes to write.
        data: &'a [u8],
    },
    /// A clunk: the fid to close.
    Clunk {
        /// The fid to close.
        fid: u32,
    },
    /// A remove: the fid whose file goes away.  The fid is clunked whether
    /// or not the remove succeeds.
    Remove {
        /// The fid of the file to remove.
        fid: u32,
    },
    /// A stat: the fid whose file the reply describes.
    Stat {
        /// The fid to stat.
        fid: u32,
    },
    /// A wstat: the fid and the record of what to change, made over
    /// [`Stat::unchanged`].  A record over [`RECORD_MAX`](crate::RECORD_MAX)
    /// bytes cannot be carried.
    Wstat {
        /// The fid to change.
        fid: u32,
        /// The record of what to change.
        stat: Stat<'a>,
    },
}

/// A message a server sends back: its type is one of the `R` constants
/// and its strings and data borrow from the buffer it was decoded from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum R<'a> {
    /// The reply to [`T::Version`]: the largest message and the version of
    /// the connection.
    Version {
        /// The most bytes of a message either side may send, its size field
        /// included: no more than the client proposed.
        msize: u32,
        /// The version string, [`VERSION`] for this protocol or `unknown`
        /// when the server does not know the client's.
        version: &'a str,
    },
    /// The reply to [`T::Attach`]: the identity of the attached file.
    Attach {
        /// The qid of the attached file.
        qid: Qid,
    },
    /// The error a failed message gets in place of its reply: the error
    /// string.
    Error {
        /// The error string.
        name: &'a str,
    },
    /// The reply to [`T::Flush`], which carries nothing.  A flush is never
    /// answered with [`R::Error`].
    Flush,
    /// The reply to [`T::Walk`]: the qids of the names walked.  Fewer qids
    /// than names mean that a name after the first failed and `newfid` was
    /// not made; when the first name fails the reply is [`R::Error`].
    Walk {
        /// The qids of the names walked, in order.
        qids: Qids,
    },
    /// The reply to [`T::Open`]: the identity of the file and the most
    /// bytes of one read or write.
    Open {
        /// The qid of the file.
        qid: Qid,
        /// The most bytes of one read or write, or zero when the server does
        /// not say.
        iounit: u32,
    },
    /// The reply to [`T::Create`]: the identity of the new file and the
    /// most bytes of one read or write.
    Create {
        /// The qid of the new file.
        qid: Qid,
        /// The most bytes of one read or write, or zero when the server does
        /// not say.
        iounit: u32,
    },
    /// The reply to [`T::Read`]: the bytes read, whose length is the
    /// count the wire carries.
    Read {
        /// The bytes read.
        data: &'a [u8],
    },
    /// The reply to [`T::Write`]: the number of bytes written.
    Write {
        /// The number of bytes written.
        count: u32,
    },
    /// The reply to [`T::Clunk`], which carries nothing.
    Clunk,
    /// The reply to [`T::Remove`], which carries nothing.
    Remove,
    /// The reply to [`T::Stat`]: the record of the file.
    Stat {
        /// The record of the file.
        stat: Stat<'a>,
    },
    /// The reply to [`T::Wstat`], which carries nothing.
    Wstat,
}

/// The most bytes of data one read or write carries when no message may be
/// over `msize` bytes: none when `msize` is under [`IOHDRSZ`].
pub const fn max_data(msize: u32) -> u32 {
    msize.saturating_sub(IOHDRSZ)
}

/// The whole length of the message at the front of `buf`, its size field
/// included, which is how far on the next message starts.  Only the size
/// field is read: the message may run past the end of `buf`, and the length
/// is whatever the sender wrote, so the caller must check it against the
/// connection's msize before waiting for that many bytes.  Fails when `buf`
/// is too short to hold the field, or the size is under the seven bytes of
/// the smallest message.
pub fn message_len(buf: &[u8]) -> Result<usize, &'static str> {
    let len = get_u32(buf.get(..4).ok_or(ERR_TRUNCATED)?) as usize;
    if len < HEADER { Err(ERR_BADLEN) } else { Ok(len) }
}

/// The bytes of a message still to decode.  Each method takes one field off
/// the front, and fails with [`ERR_BADLEN`] when the message ends before the
/// field does.
struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    /// The type, tag and body of the message at the front of `buf`.
    fn open(buf: &'a [u8]) -> Result<(u8, u16, Fields<'a>), &'static str> {
        let message = buf.get(..message_len(buf)?).ok_or(ERR_TRUNCATED)?;
        Ok((message[4], get_u16(&message[5..HEADER]), Fields(&message[HEADER..])))
    }

    fn bytes(&mut self, len: usize) -> Result<&'a [u8], &'static str> {
        let (bytes, rest) = self.0.split_at_checked(len).ok_or(ERR_BADLEN)?;
        self.0 = rest;
        Ok(bytes)
    }

    fn u8(&mut self) -> Result<u8, &'static str> {
        Ok(self.bytes(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, &'static str> {
        Ok(get_u16(self.bytes(2)?))
    }

    fn u32(&mut self) -> Result<u32, &'static str> {
        Ok(get_u32(self.bytes(4)?))
    }

    fn u64(&mut self) -> Result<u64, &'static str> {
        Ok(get_u64(self.bytes(8)?))
    }

    fn text(&mut self) -> Result<&'a str, &'static str> {
        let (text, rest) = take_str(self.0)?;
        self.0 = rest;
        Ok(text)
    }

    fn qid(&mut self) -> Result<Qid, &'static str> {
        Ok(Qid { ty: self.u8()?, version: self.u32()?, path: self.u64()? })
    }

    /// The data of a read or a write, after its four-byte count.
    fn data(&mut self) -> Result<&'a [u8], &'static str> {
        let count = self.u32()? as usize;
        self.bytes(count)
    }

    /// A stat record, after the two-byte count that must be its whole length.
    fn stat(&mut self) -> Result<Stat<'a>, &'static str> {
        let count = self.u16()? as usize;
        let record = self.bytes(count)?;
        if crate::record_len(record) != Ok(count) {
            return Err(ERR_BADLEN);
        }
        Stat::decode(record)
    }

    /// The elements of a walk, each read by `elem`, after their two-byte
    /// count.
    fn elems<E: Copy + Default>(
        &mut self,
        elem: fn(&mut Self) -> Result<E, &'static str>,
    ) -> Result<Elems<E>, &'static str> {
        let mut elems = Elems { count: self.u16()? as usize, ..Elems::default() };
        for slot in elems.all.get_mut(..elems.count).ok_or(ERR_TOOMANY)? {
            *slot = elem(self)?;
        }
        Ok(elems)
    }

    /// Fail when the message has bytes left over.
    fn end(self) -> Result<(), &'static str> {
        if self.0.is_empty() { Ok(()) } else { Err(ERR_BADLEN) }
    }
}

/// A message being encoded: each method puts one field after the last.  The
/// buffer is known to hold the whole message.
struct Out<'a> {
    buf: &'a mut [u8],
    at: usize,
}

impl<'a> Out<'a> {
    /// Start the message of `len` bytes in `buf` with its size, type and tag,
    /// or fail, with nothing written, when its length does not fit the size
    /// field or the buffer.
    fn open(buf: &'a mut [u8], len: usize, ty: u8, tag: u16) -> Result<Out<'a>, &'static str> {
        let size = u32::try_from(len).map_err(|_| ERR_BADLEN)?;
        let mut out = Out { buf: buf.get_mut(..len).ok_or(ERR_SHORT)?, at: 0 };
        out.u32(size);
        out.u8(ty);
        out.u16(tag);
        Ok(out)
    }

    fn bytes(&mut self, bytes: &[u8]) {
        let end = self.at + bytes.len();
        self.buf[self.at..end].copy_from_slice(bytes);
        self.at = end;
    }

    fn u8(&mut self, value: u8) {
        self.bytes(&[value]);
    }

    fn u16(&mut self, value: u16) {
        self.bytes(&value.to_le_bytes());
    }

    fn u32(&mut self, value: u32) {
        self.bytes(&value.to_le_bytes());
    }

    fn u64(&mut self, value: u64) {
        self.bytes(&value.to_le_bytes());
    }

    fn text(&mut self, text: &str) {
        self.u16(text.len() as u16);
        self.bytes(text.as_bytes());
    }

    fn qid(&mut self, qid: &Qid) {
        self.u8(qid.ty);
        self.u32(qid.version);
        self.u64(qid.path);
    }

    /// The data of a read or a write, after its four-byte count.
    fn data(&mut self, data: &[u8]) {
        self.u32(data.len() as u32);
        self.bytes(data);
    }

    /// A stat record, after the two-byte count that is its whole length.
    fn stat(&mut self, stat: &Stat<'_>) -> Result<(), &'static str> {
        let record = self.at + COUNT_LEN;
        let len = stat.encode(&mut self.buf[record..])?;
        self.u16(len as u16);
        self.at += len;
        Ok(())
    }
}

impl T<'_> {
    /// Write the message into `buf`, returning its whole length, or an error
    /// when a string or stat record in it cannot be carried, the message is
    /// too long for the size field, or the buffer is too small to hold it:
    /// nothing is written then.
    pub fn encode(&self, tag: u16, buf: &mut [u8]) -> Result<usize, &'static str> {
        let len = self.encoded_len()?;
        self.write_body(&mut Out::open(buf, len, self.type_(), tag)?)?;
        Ok(len)
    }

    /// Read the message at the start of `buf`, returning its tag and the
    /// message with its strings and data borrowed from `buf`.  Fails with
    /// [`ERR_TRUNCATED`] when `buf` does not hold the whole message yet, with
    /// [`ERR_BADTYPE`] when it is not one a client sends, and otherwise as the
    /// module says.  Bytes past the end of the message are left alone.
    pub fn decode(buf: &[u8]) -> Result<(u16, T<'_>), &'static str> {
        let (ty, tag, mut body) = Fields::open(buf)?;
        let msg = match ty {
            TVERSION => T::Version { msize: body.u32()?, version: body.text()? },
            TAUTH => T::Auth { afid: body.u32()?, uname: body.text()?, aname: body.text()? },
            TATTACH => T::Attach {
                fid: body.u32()?,
                afid: body.u32()?,
                uname: body.text()?,
                aname: body.text()?,
            },
            TFLUSH => T::Flush { oldtag: body.u16()? },
            TWALK => {
                T::Walk { fid: body.u32()?, newfid: body.u32()?, names: body.elems(Fields::text)? }
            }
            TOPEN => T::Open { fid: body.u32()?, mode: body.u8()? },
            TCREATE => T::Create {
                fid: body.u32()?,
                name: body.text()?,
                perm: body.u32()?,
                mode: body.u8()?,
            },
            TREAD => T::Read { fid: body.u32()?, offset: body.u64()?, count: body.u32()? },
            TWRITE => T::Write { fid: body.u32()?, offset: body.u64()?, data: body.data()? },
            TCLUNK => T::Clunk { fid: body.u32()? },
            TREMOVE => T::Remove { fid: body.u32()? },
            TSTAT => T::Stat { fid: body.u32()? },
            TWSTAT => T::Wstat { fid: body.u32()?, stat: body.stat()? },
            _ => return Err(ERR_BADTYPE),
        };
        body.end()?;
        Ok((tag, msg))
    }

    /// The whole length of the message, its size field included, or an error
    /// when a string or stat record in it cannot be carried.
    pub fn encoded_len(&self) -> Result<usize, &'static str> {
        let body = match self {
            T::Version { version, .. } => 4 + str_len(version)?,
            T::Auth { uname, aname, .. } => 4 + str_len(uname)? + str_len(aname)?,
            T::Attach { uname, aname, .. } => 8 + str_len(uname)? + str_len(aname)?,
            T::Flush { .. } => 2,
            T::Walk { names, .. } => {
                let mut len = 8 + COUNT_LEN;
                for name in names.as_slice() {
                    len += str_len(name)?;
                }
                len
            }
            T::Open { .. } => 5,
            T::Create { name, .. } => 9 + str_len(name)?,
            T::Read { .. } => 16,
            T::Write { data, .. } => 16 + data.len(),
            T::Clunk { .. } | T::Remove { .. } | T::Stat { .. } => 4,
            T::Wstat { stat, .. } => 4 + COUNT_LEN + stat.encoded_len()?,
        };
        Ok(HEADER + body)
    }

    /// The type number of the message.
    fn type_(&self) -> u8 {
        match self {
            T::Version { .. } => TVERSION,
            T::Auth { .. } => TAUTH,
            T::Attach { .. } => TATTACH,
            T::Flush { .. } => TFLUSH,
            T::Walk { .. } => TWALK,
            T::Open { .. } => TOPEN,
            T::Create { .. } => TCREATE,
            T::Read { .. } => TREAD,
            T::Write { .. } => TWRITE,
            T::Clunk { .. } => TCLUNK,
            T::Remove { .. } => TREMOVE,
            T::Stat { .. } => TSTAT,
            T::Wstat { .. } => TWSTAT,
        }
    }

    /// Put the fields after the tag into `out`.
    fn write_body(&self, out: &mut Out<'_>) -> Result<(), &'static str> {
        match self {
            T::Version { msize, version } => {
                out.u32(*msize);
                out.text(version);
            }
            T::Auth { afid, uname, aname } => {
                out.u32(*afid);
                out.text(uname);
                out.text(aname);
            }
            T::Attach { fid, afid, uname, aname } => {
                out.u32(*fid);
                out.u32(*afid);
                out.text(uname);
                out.text(aname);
            }
            T::Flush { oldtag } => out.u16(*oldtag),
            T::Walk { fid, newfid, names } => {
                out.u32(*fid);
                out.u32(*newfid);
                out.u16(names.count as u16);
                for name in names.as_slice() {
                    out.text(name);
                }
            }
            T::Open { fid, mode } => {
                out.u32(*fid);
                out.u8(*mode);
            }
            T::Create { fid, name, perm, mode } => {
                out.u32(*fid);
                out.text(name);
                out.u32(*perm);
                out.u8(*mode);
            }
            T::Read { fid, offset, count } => {
                out.u32(*fid);
                out.u64(*offset);
                out.u32(*count);
            }
            T::Write { fid, offset, data } => {
                out.u32(*fid);
                out.u64(*offset);
                out.data(data);
            }
            T::Clunk { fid } | T::Remove { fid } | T::Stat { fid } => out.u32(*fid),
            T::Wstat { fid, stat } => {
                out.u32(*fid);
                out.stat(stat)?;
            }
        }
        Ok(())
    }
}

impl R<'_> {
    /// Write the message into `buf`, returning its whole length, or an error
    /// when a string or stat record in it cannot be carried, the message is
    /// too long for the size field, or the buffer is too small to hold it:
    /// nothing is written then.
    pub fn encode(&self, tag: u16, buf: &mut [u8]) -> Result<usize, &'static str> {
        let len = self.encoded_len()?;
        self.write_body(&mut Out::open(buf, len, self.type_(), tag)?)?;
        Ok(len)
    }

    /// Read the message at the start of `buf`, returning its tag and the
    /// message with its strings and data borrowed from `buf`.  Fails with
    /// [`ERR_TRUNCATED`] when `buf` does not hold the whole message yet, with
    /// [`ERR_BADTYPE`] when it is not one a server sends, and otherwise as the
    /// module says.  Bytes past the end of the message are left alone.
    pub fn decode(buf: &[u8]) -> Result<(u16, R<'_>), &'static str> {
        let (ty, tag, mut body) = Fields::open(buf)?;
        let msg = match ty {
            RVERSION => R::Version { msize: body.u32()?, version: body.text()? },
            RATTACH => R::Attach { qid: body.qid()? },
            RERROR => R::Error { name: body.text()? },
            RFLUSH => R::Flush,
            RWALK => R::Walk { qids: body.elems(Fields::qid)? },
            ROPEN => R::Open { qid: body.qid()?, iounit: body.u32()? },
            RCREATE => R::Create { qid: body.qid()?, iounit: body.u32()? },
            RREAD => R::Read { data: body.data()? },
            RWRITE => R::Write { count: body.u32()? },
            RCLUNK => R::Clunk,
            RREMOVE => R::Remove,
            RSTAT => R::Stat { stat: body.stat()? },
            RWSTAT => R::Wstat,
            _ => return Err(ERR_BADTYPE),
        };
        body.end()?;
        Ok((tag, msg))
    }

    /// The whole length of the message, its size field included, or an error
    /// when a string or stat record in it cannot be carried.
    fn encoded_len(&self) -> Result<usize, &'static str> {
        let body = match self {
            R::Version { version, .. } => 4 + str_len(version)?,
            R::Attach { .. } => QID_LEN,
            R::Error { name } => str_len(name)?,
            R::Flush | R::Clunk | R::Remove | R::Wstat => 0,
            R::Walk { qids } => COUNT_LEN + QID_LEN * qids.count,
            R::Open { .. } | R::Create { .. } => QID_LEN + 4,
            R::Read { data } => 4 + data.len(),
            R::Write { .. } => 4,
            R::Stat { stat } => COUNT_LEN + stat.encoded_len()?,
        };
        Ok(HEADER + body)
    }

    /// The type number of the message.
    fn type_(&self) -> u8 {
        match self {
            R::Version { .. } => RVERSION,
            R::Attach { .. } => RATTACH,
            R::Error { .. } => RERROR,
            R::Flush => RFLUSH,
            R::Walk { .. } => RWALK,
            R::Open { .. } => ROPEN,
            R::Create { .. } => RCREATE,
            R::Read { .. } => RREAD,
            R::Write { .. } => RWRITE,
            R::Clunk => RCLUNK,
            R::Remove => RREMOVE,
            R::Stat { .. } => RSTAT,
            R::Wstat => RWSTAT,
        }
    }

    /// Put the fields after the tag into `out`.
    fn write_body(&self, out: &mut Out<'_>) -> Result<(), &'static str> {
        match self {
            R::Version { msize, version } => {
                out.u32(*msize);
                out.text(version);
            }
            R::Attach { qid } => out.qid(qid),
            R::Error { name } => out.text(name),
            R::Flush | R::Clunk | R::Remove | R::Wstat => {}
            R::Walk { qids } => {
                out.u16(qids.count as u16);
                for qid in qids.as_slice() {
                    out.qid(qid);
                }
            }
            R::Open { qid, iounit } | R::Create { qid, iounit } => {
                out.qid(qid);
                out.u32(*iounit);
            }
            R::Read { data } => out.data(data),
            R::Write { count } => out.u32(*count),
            R::Stat { stat } => out.stat(stat)?,
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DMDIR, ERR_BADSTR, QTDIR};

    /// The qid of the byte tests, each of its bytes a different one.
    const QID: Qid = Qid { ty: 0x80, version: 0x0a0b_0c0d, path: 0x0102_0304_0506_0708 };

    /// The stat record of the byte tests, 51 bytes on the wire.
    const STAT: Stat<'static> = Stat {
        ty: 0x0304,
        dev: 0x0506_0708,
        qid: Qid { ty: 0x80, version: 0x090a_0b0c, path: 0x1112_1314_1516_1718 },
        mode: 0x8000_01ed,
        atime: 0x2122_2324,
        mtime: 0x3132_3334,
        length: 0x4142_4344_4546_4748,
        name: "r9",
        uid: "",
        gid: "",
        muid: "",
    };

    fn names<'a>(names: &[&'a str]) -> Names<'a> {
        Names::new(names).expect("few enough names")
    }

    fn qids(qids: &[Qid]) -> Qids {
        Qids::new(qids).expect("few enough qids")
    }

    /// A stat record for the messages that carry one: a directory with qid 7
    /// version 2, owned by `r9`.
    fn sample_stat() -> Stat<'static> {
        Stat {
            ty: 0,
            dev: 0,
            qid: Qid { path: 7, version: 2, ty: QTDIR },
            mode: DMDIR,
            atime: 0,
            mtime: 0,
            length: 1234,
            name: "r9",
            uid: "r9",
            gid: "r9",
            muid: "r9",
        }
    }

    /// Every message a client sends, for the round trips and the refusals.
    fn t_messages() -> [T<'static>; 23] {
        [
            T::Version { msize: 8192, version: VERSION },
            T::Version { msize: 0, version: "" },
            T::Auth { afid: 4, uname: "r9", aname: "" },
            T::Attach { fid: 1, afid: NOFID, uname: "r9", aname: "sys" },
            T::Attach { fid: 0, afid: 3, uname: "", aname: "" },
            T::Flush { oldtag: 7 },
            T::Flush { oldtag: 0xffff },
            T::Walk { fid: 0, newfid: 1, names: names(&[]) },
            T::Walk { fid: 1, newfid: 2, names: names(&["sys", "motd"]) },
            T::Walk { fid: 0, newfid: 1, names: names(&["a"; MAXWELEM]) },
            T::Open { fid: 1, mode: OREAD },
            T::Open { fid: 0, mode: ORDWR | OTRUNC },
            T::Create { fid: 2, name: "new", perm: 0o644, mode: OWRITE },
            T::Create { fid: 3, name: "", perm: 0, mode: OREAD },
            T::Read { fid: 1, offset: u64::MAX, count: 512 },
            T::Read { fid: 0, offset: 0, count: 0 },
            T::Write { fid: 1, offset: 1 << 32, data: b"hello" },
            T::Write { fid: 0, offset: 0, data: b"" },
            T::Clunk { fid: 1 },
            T::Remove { fid: 2 },
            T::Stat { fid: 3 },
            T::Wstat { fid: 1, stat: sample_stat() },
            T::Wstat { fid: 1, stat: Stat::unchanged() },
        ]
    }

    /// Every message a server sends back, for the round trips and the
    /// refusals.
    fn r_messages() -> [R<'static>; 20] {
        let qid = Qid { path: 7, version: 2, ty: QTDIR };
        [
            R::Version { msize: 8192, version: VERSION },
            R::Version { msize: 0, version: "" },
            R::Attach { qid },
            R::Attach { qid: Qid::default() },
            R::Error { name: "file not found" },
            R::Error { name: "" },
            R::Flush,
            R::Walk { qids: qids(&[]) },
            R::Walk { qids: qids(&[qid, Qid { path: 8, version: 1, ty: 0 }]) },
            R::Walk { qids: qids(&[qid; MAXWELEM]) },
            R::Open { qid, iounit: 0 },
            R::Create { qid, iounit: 1024 },
            R::Read { data: b"hello" },
            R::Read { data: b"" },
            R::Write { count: 5 },
            R::Write { count: 0 },
            R::Clunk,
            R::Remove,
            R::Stat { stat: sample_stat() },
            R::Wstat,
        ]
    }

    /// Check that `msg` encodes to exactly `bytes` and that `bytes` decode to
    /// it.
    fn t_is(tag: u16, msg: T<'_>, bytes: &[u8]) {
        let mut buf = [0xa5u8; 128];
        let n = msg.encode(tag, &mut buf).expect("the buffer holds the message");
        assert_eq!(&buf[..n], bytes);
        assert_eq!(T::decode(bytes), Ok((tag, msg)));
        assert_eq!(R::decode(bytes), Err(ERR_BADTYPE));
    }

    /// [`t_is`] for a message a server sends.
    fn r_is(tag: u16, msg: R<'_>, bytes: &[u8]) {
        let mut buf = [0xa5u8; 128];
        let n = msg.encode(tag, &mut buf).expect("the buffer holds the message");
        assert_eq!(&buf[..n], bytes);
        assert_eq!(R::decode(bytes), Ok((tag, msg)));
        assert_eq!(T::decode(bytes), Err(ERR_BADTYPE));
    }

    /// Every type number is the protocol's.
    #[test]
    fn the_type_numbers_are_the_protocols() {
        assert_eq!([TVERSION, RVERSION, TAUTH, RAUTH], [100, 101, 102, 103]);
        assert_eq!([TATTACH, RATTACH, RERROR], [104, 105, 107]);
        assert_eq!([TFLUSH, RFLUSH, TWALK, RWALK], [108, 109, 110, 111]);
        assert_eq!([TOPEN, ROPEN, TCREATE, RCREATE], [112, 113, 114, 115]);
        assert_eq!([TREAD, RREAD, TWRITE, RWRITE], [116, 117, 118, 119]);
        assert_eq!([TCLUNK, RCLUNK, TREMOVE, RREMOVE], [120, 121, 122, 123]);
        assert_eq!([TSTAT, RSTAT, TWSTAT, RWSTAT], [124, 125, 126, 127]);
    }

    /// The open modes and the other constants are the protocol's.
    #[test]
    fn the_modes_and_limits_are_the_protocols() {
        assert_eq!([OREAD, OWRITE, ORDWR, OEXEC], [0, 1, 2, 3]);
        assert_eq!([OTRUNC, ORCLOSE], [0x10, 0x40]);
        assert_eq!((NOTAG, NOFID), (0xffff, 0xffff_ffff));
        assert_eq!((MAXWELEM, IOHDRSZ, VERSION), (16, 24, "9P2000"));
    }

    #[test]
    #[rustfmt::skip]
    fn a_tversion_is_the_bytes_of_the_protocol() {
        t_is(NOTAG, T::Version { msize: 0x0102_0304, version: "9P2000" }, &[
            0x13, 0x00, 0x00, 0x00,
            100,
            0xff, 0xff,
            0x04, 0x03, 0x02, 0x01,
            0x06, 0x00, b'9', b'P', b'2', b'0', b'0', b'0',
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rversion_is_the_bytes_of_the_protocol() {
        r_is(NOTAG, R::Version { msize: 0x2000, version: "unknown" }, &[
            0x14, 0x00, 0x00, 0x00,
            101,
            0xff, 0xff,
            0x00, 0x20, 0x00, 0x00,
            0x07, 0x00, b'u', b'n', b'k', b'n', b'o', b'w', b'n',
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tauth_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Auth { afid: 0x1112_1314, uname: "glenda", aname: "" }, &[
            0x15, 0x00, 0x00, 0x00,
            102,
            0x01, 0x02,
            0x14, 0x13, 0x12, 0x11,
            0x06, 0x00, b'g', b'l', b'e', b'n', b'd', b'a',
            0x00, 0x00,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tattach_is_the_bytes_of_the_protocol() {
        let msg = T::Attach { fid: 0x2122_2324, afid: NOFID, uname: "r9", aname: "main" };
        t_is(0x0201, msg, &[
            0x19, 0x00, 0x00, 0x00,
            104,
            0x01, 0x02,
            0x24, 0x23, 0x22, 0x21,
            0xff, 0xff, 0xff, 0xff,
            0x02, 0x00, b'r', b'9',
            0x04, 0x00, b'm', b'a', b'i', b'n',
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rattach_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Attach { qid: QID }, &[
            0x14, 0x00, 0x00, 0x00,
            105,
            0x01, 0x02,
            0x80,
            0x0d, 0x0c, 0x0b, 0x0a,
            0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rerror_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Error { name: "no file" }, &[
            0x10, 0x00, 0x00, 0x00,
            107,
            0x01, 0x02,
            0x07, 0x00, b'n', b'o', b' ', b'f', b'i', b'l', b'e',
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tflush_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Flush { oldtag: 0x3132 }, &[
            0x09, 0x00, 0x00, 0x00,
            108,
            0x01, 0x02,
            0x32, 0x31,
        ]);
    }

    #[test]
    fn an_rflush_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Flush, &[0x07, 0x00, 0x00, 0x00, 109, 0x01, 0x02]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_twalk_is_the_bytes_of_the_protocol() {
        let (fid, newfid) = (0x4142_4344, 0x4546_4748);
        t_is(0x0201, T::Walk { fid, newfid, names: names(&["sys", "motd"]) }, &[
            0x1c, 0x00, 0x00, 0x00,
            110,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x48, 0x47, 0x46, 0x45,
            0x02, 0x00,
            0x03, 0x00, b's', b'y', b's',
            0x04, 0x00, b'm', b'o', b't', b'd',
        ]);
        t_is(0x0201, T::Walk { fid, newfid, names: names(&[]) }, &[
            0x11, 0x00, 0x00, 0x00,
            110,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x48, 0x47, 0x46, 0x45,
            0x00, 0x00,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rwalk_is_the_bytes_of_the_protocol() {
        let second = Qid { ty: 0, version: 1, path: 9 };
        r_is(0x0201, R::Walk { qids: qids(&[QID, second]) }, &[
            0x23, 0x00, 0x00, 0x00,
            111,
            0x01, 0x02,
            0x02, 0x00,
            0x80,
            0x0d, 0x0c, 0x0b, 0x0a,
            0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01,
            0x00,
            0x01, 0x00, 0x00, 0x00,
            0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_topen_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Open { fid: 0x4142_4344, mode: OWRITE | OTRUNC }, &[
            0x0c, 0x00, 0x00, 0x00,
            112,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x11,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_ropen_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Open { qid: QID, iounit: 0x5152_5354 }, &[
            0x18, 0x00, 0x00, 0x00,
            113,
            0x01, 0x02,
            0x80,
            0x0d, 0x0c, 0x0b, 0x0a,
            0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01,
            0x54, 0x53, 0x52, 0x51,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tcreate_is_the_bytes_of_the_protocol() {
        let (fid, perm) = (0x4142_4344, DMDIR | 0o755);
        t_is(0x0201, T::Create { fid, name: "new", perm, mode: ORDWR | ORCLOSE }, &[
            0x15, 0x00, 0x00, 0x00,
            114,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x03, 0x00, b'n', b'e', b'w',
            0xed, 0x01, 0x00, 0x80,
            0x42,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rcreate_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Create { qid: QID, iounit: 0x5152_5354 }, &[
            0x18, 0x00, 0x00, 0x00,
            115,
            0x01, 0x02,
            0x80,
            0x0d, 0x0c, 0x0b, 0x0a,
            0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01,
            0x54, 0x53, 0x52, 0x51,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tread_is_the_bytes_of_the_protocol() {
        let offset = 0x5152_5354_5556_5758;
        t_is(0x0201, T::Read { fid: 0x4142_4344, offset, count: 0x6162_6364 }, &[
            0x17, 0x00, 0x00, 0x00,
            116,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x58, 0x57, 0x56, 0x55, 0x54, 0x53, 0x52, 0x51,
            0x64, 0x63, 0x62, 0x61,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rread_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Read { data: &[0xde, 0xad, 0x00, 0xef] }, &[
            0x0f, 0x00, 0x00, 0x00,
            117,
            0x01, 0x02,
            0x04, 0x00, 0x00, 0x00,
            0xde, 0xad, 0x00, 0xef,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_twrite_is_the_bytes_of_the_protocol() {
        let offset = 0x5152_5354_5556_5758;
        t_is(0x0201, T::Write { fid: 0x4142_4344, offset, data: b"hello" }, &[
            0x1c, 0x00, 0x00, 0x00,
            118,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x58, 0x57, 0x56, 0x55, 0x54, 0x53, 0x52, 0x51,
            0x05, 0x00, 0x00, 0x00,
            b'h', b'e', b'l', b'l', b'o',
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rwrite_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Write { count: 0x6162_6364 }, &[
            0x0b, 0x00, 0x00, 0x00,
            119,
            0x01, 0x02,
            0x64, 0x63, 0x62, 0x61,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tclunk_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Clunk { fid: 0x4142_4344 }, &[
            0x0b, 0x00, 0x00, 0x00,
            120,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
        ]);
    }

    #[test]
    fn an_rclunk_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Clunk, &[0x07, 0x00, 0x00, 0x00, 121, 0x01, 0x02]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tremove_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Remove { fid: 0x4142_4344 }, &[
            0x0b, 0x00, 0x00, 0x00,
            122,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
        ]);
    }

    #[test]
    fn an_rremove_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Remove, &[0x07, 0x00, 0x00, 0x00, 123, 0x01, 0x02]);
    }

    #[test]
    #[rustfmt::skip]
    fn a_tstat_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Stat { fid: 0x4142_4344 }, &[
            0x0b, 0x00, 0x00, 0x00,
            124,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
        ]);
    }

    #[test]
    #[rustfmt::skip]
    fn an_rstat_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Stat { stat: STAT }, &[
            0x3c, 0x00, 0x00, 0x00,
            125,
            0x01, 0x02,
            0x33, 0x00,
            0x31, 0x00,
            0x04, 0x03,
            0x08, 0x07, 0x06, 0x05,
            0x80,
            0x0c, 0x0b, 0x0a, 0x09,
            0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11,
            0xed, 0x01, 0x00, 0x80,
            0x24, 0x23, 0x22, 0x21,
            0x34, 0x33, 0x32, 0x31,
            0x48, 0x47, 0x46, 0x45, 0x44, 0x43, 0x42, 0x41,
            0x02, 0x00, b'r', b'9',
            0x00, 0x00,
            0x00, 0x00,
            0x00, 0x00,
        ]);
    }

    /// The second is a rename: a record that changes nothing but the name.
    #[test]
    #[rustfmt::skip]
    fn a_twstat_is_the_bytes_of_the_protocol() {
        t_is(0x0201, T::Wstat { fid: 0x4142_4344, stat: STAT }, &[
            0x40, 0x00, 0x00, 0x00,
            126,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x33, 0x00,
            0x31, 0x00,
            0x04, 0x03,
            0x08, 0x07, 0x06, 0x05,
            0x80,
            0x0c, 0x0b, 0x0a, 0x09,
            0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11,
            0xed, 0x01, 0x00, 0x80,
            0x24, 0x23, 0x22, 0x21,
            0x34, 0x33, 0x32, 0x31,
            0x48, 0x47, 0x46, 0x45, 0x44, 0x43, 0x42, 0x41,
            0x02, 0x00, b'r', b'9',
            0x00, 0x00,
            0x00, 0x00,
            0x00, 0x00,
        ]);
        let stat = Stat { name: "new", ..Stat::unchanged() };
        t_is(0x0201, T::Wstat { fid: 0x4142_4344, stat }, &[
            0x41, 0x00, 0x00, 0x00,
            126,
            0x01, 0x02,
            0x44, 0x43, 0x42, 0x41,
            0x34, 0x00,
            0x32, 0x00,
            0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
            0xff,
            0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0x03, 0x00, b'n', b'e', b'w',
            0x00, 0x00,
            0x00, 0x00,
            0x00, 0x00,
        ]);
    }

    #[test]
    fn an_rwstat_is_the_bytes_of_the_protocol() {
        r_is(0x0201, R::Wstat, &[0x07, 0x00, 0x00, 0x00, 127, 0x01, 0x02]);
    }

    /// Run `check` on every message, encoded at the front of a buffer that
    /// is 0xa5 beyond it, with the message's length and its own decode as a
    /// function that gives the error.
    fn each_encoded(check: impl Fn(&mut [u8; 512], usize, fn(&[u8]) -> Result<(), &'static str>)) {
        for msg in t_messages() {
            let mut buf = [0xa5u8; 512];
            let n = msg.encode(3, &mut buf).expect("the buffer holds the message");
            check(&mut buf, n, |buf| T::decode(buf).map(|_| ()));
        }
        for msg in r_messages() {
            let mut buf = [0xa5u8; 512];
            let n = msg.encode(3, &mut buf).expect("the buffer holds the message");
            check(&mut buf, n, |buf| R::decode(buf).map(|_| ()));
        }
    }

    /// Every message round trips through encode and decode, and what is past
    /// it in the buffer is neither written nor read.
    #[test]
    fn every_message_round_trips() {
        for (i, msg) in t_messages().iter().enumerate() {
            let mut buf = [0xa5u8; 512];
            let n = msg.encode(i as u16, &mut buf).expect("the buffer holds the message");
            assert_eq!(T::decode(&buf), Ok((i as u16, *msg)));
            assert_eq!(T::decode(&buf[..n]), Ok((i as u16, *msg)));
        }
        for (i, msg) in r_messages().iter().enumerate() {
            let mut buf = [0xa5u8; 512];
            let n = msg.encode(i as u16, &mut buf).expect("the buffer holds the message");
            assert_eq!(R::decode(&buf), Ok((i as u16, *msg)));
            assert_eq!(R::decode(&buf[..n]), Ok((i as u16, *msg)));
        }
        each_encoded(|buf, n, _| {
            assert_eq!(message_len(buf), Ok(n));
            assert!(buf[n..].iter().all(|&b| b == 0xa5));
        });
    }

    /// A size under seven, the smallest message, refuses the decode.
    #[test]
    fn a_size_under_seven_refuses_the_decode() {
        for size in 0..7 {
            let buf = [size, 0, 0, 0, RCLUNK, 1, 0, 0, 0, 0, 0, 0];
            assert_eq!(message_len(&buf), Err(ERR_BADLEN), "size {size}");
            assert_eq!(T::decode(&buf), Err(ERR_BADLEN), "size {size}");
            assert_eq!(R::decode(&buf), Err(ERR_BADLEN), "size {size}");
        }
        assert_eq!(R::decode(&[7, 0, 0, 0, RCLUNK, 1, 0]), Ok((1, R::Clunk)));
    }

    /// A size over the buffer, up to the largest there is, means that the
    /// message is not all there yet.
    #[test]
    fn a_size_over_the_buffer_is_truncated() {
        for size in [8u32, 1000, u32::MAX - 3, u32::MAX] {
            let mut buf = [0, 0, 0, 0, RCLUNK, 1, 0];
            buf[..4].copy_from_slice(&size.to_le_bytes());
            assert_eq!(message_len(&buf), Ok(size as usize));
            assert_eq!(T::decode(&buf), Err(ERR_TRUNCATED));
            assert_eq!(R::decode(&buf), Err(ERR_TRUNCATED));
        }
    }

    /// A type that is not a message's refuses the decode, the illegal Terror
    /// and the Rauth no variant carries among them.
    #[test]
    fn an_unknown_type_refuses_the_decode() {
        for ty in [0, 99, 103, 106, 128, 255] {
            let buf = [7, 0, 0, 0, ty, 1, 0];
            assert_eq!(T::decode(&buf), Err(ERR_BADTYPE), "type {ty}");
            assert_eq!(R::decode(&buf), Err(ERR_BADTYPE), "type {ty}");
        }
    }

    /// Every prefix of a message is one that is not all there yet.
    #[test]
    fn a_prefix_of_a_message_is_truncated() {
        each_encoded(|buf, n, decode| {
            for cut in 0..n {
                assert_eq!(decode(&buf[..cut]), Err(ERR_TRUNCATED), "{:x?} at {cut}", &buf[..n]);
            }
        });
    }

    /// Every prefix of a message whose size says that it is the whole message
    /// is malformed, wherever in the body the cut is.
    #[test]
    fn a_body_cut_short_refuses_the_decode() {
        each_encoded(|buf, n, decode| {
            for cut in 4..n {
                buf[..4].copy_from_slice(&(cut as u32).to_le_bytes());
                assert_eq!(decode(&buf[..cut]), Err(ERR_BADLEN), "{:x?} at {cut}", &buf[..n]);
                assert_eq!(decode(&buf[..]), Err(ERR_BADLEN), "{:x?} at {cut}", &buf[..n]);
            }
        });
    }

    /// A message whose size takes in bytes past its fields is malformed.
    #[test]
    fn a_body_with_leftovers_refuses_the_decode() {
        each_encoded(|buf, n, decode| {
            for extra in [1, 2, 13] {
                for fill in [0x00, 0xa5] {
                    buf[n..n + extra].fill(fill);
                    buf[..4].copy_from_slice(&((n + extra) as u32).to_le_bytes());
                    assert_eq!(decode(&buf[..n + extra]), Err(ERR_BADLEN), "{:x?}", &buf[..n]);
                }
            }
        });
    }

    /// A walk holds [`MAXWELEM`] elements and no more, in the constructor and
    /// on the wire.
    #[test]
    fn a_walk_of_too_many_refuses_both_directions() {
        assert_eq!(Names::new(&["a"; MAXWELEM]).unwrap().as_slice(), ["a"; MAXWELEM]);
        assert_eq!(Names::new(&["a"; MAXWELEM + 1]), Err(ERR_TOOMANY));
        assert_eq!(Qids::new(&[QID; MAXWELEM]).unwrap().as_slice(), [QID; MAXWELEM]);
        assert_eq!(Qids::new(&[QID; MAXWELEM + 1]), Err(ERR_TOOMANY));
        for count in [17u16, 0xffff] {
            let [low, high] = count.to_le_bytes();
            let mut walk = [0u8; 17 + 2 * 17];
            walk[..5].copy_from_slice(&[51, 0, 0, 0, TWALK]);
            walk[15..17].copy_from_slice(&[low, high]);
            assert_eq!(T::decode(&walk), Err(ERR_TOOMANY));
            let mut reply = [0u8; 9 + 13 * 17];
            reply[..5].copy_from_slice(&[230, 0, 0, 0, RWALK]);
            reply[7..9].copy_from_slice(&[low, high]);
            assert_eq!(R::decode(&reply), Err(ERR_TOOMANY));
        }
    }

    /// A count that is not the bytes present refuses the decode, in a write
    /// and in a read reply alike.
    #[test]
    fn a_count_that_disagrees_refuses_the_decode() {
        for count in [0u32, 4, 6, 100, u32::MAX] {
            let mut buf = [0u8; 32];
            let n = T::Write { fid: 1, offset: 0, data: b"hello" }.encode(1, &mut buf).unwrap();
            buf[19..23].copy_from_slice(&count.to_le_bytes());
            assert_eq!(T::decode(&buf[..n]), Err(ERR_BADLEN), "count {count}");
            let n = R::Read { data: b"hello" }.encode(1, &mut buf).unwrap();
            buf[7..11].copy_from_slice(&count.to_le_bytes());
            assert_eq!(R::decode(&buf[..n]), Err(ERR_BADLEN), "count {count}");
        }
    }

    /// The count ahead of a stat record must be both the bytes left in the
    /// message and the record's own length.
    #[test]
    fn a_stat_count_that_disagrees_refuses_the_decode() {
        let mut wstat = [0u8; 80];
        let t = T::Wstat { fid: 1, stat: STAT }.encode(1, &mut wstat).unwrap();
        let mut reply = [0u8; 80];
        let r = R::Stat { stat: STAT }.encode(1, &mut reply).unwrap();
        let sizes = [0u16, 1, 2, 0x30, 0x31, 0x32, 0x33, 0x34, 0xffff];
        for (n, inner) in sizes.iter().flat_map(|&n| sizes.map(|inner| (n, inner))) {
            wstat[11..13].copy_from_slice(&n.to_le_bytes());
            wstat[13..15].copy_from_slice(&inner.to_le_bytes());
            reply[7..9].copy_from_slice(&n.to_le_bytes());
            reply[9..11].copy_from_slice(&inner.to_le_bytes());
            let right = (n, inner) == (0x33, 0x31);
            let t = T::decode(&wstat[..t]).map(|_| ());
            let r = R::decode(&reply[..r]).map(|_| ());
            let want = if right { Ok(()) } else { Err(ERR_BADLEN) };
            assert_eq!((t, r), (want, want), "count {n}, size {inner}");
        }
    }

    /// The messages that carry `text`, one for each string of each message.
    fn t_with(text: &str) -> [T<'_>; 11] {
        let stat = sample_stat();
        [
            T::Version { msize: 0, version: text },
            T::Auth { afid: 0, uname: text, aname: "" },
            T::Auth { afid: 0, uname: "", aname: text },
            T::Attach { fid: 0, afid: 0, uname: text, aname: "" },
            T::Attach { fid: 0, afid: 0, uname: "", aname: text },
            T::Walk { fid: 0, newfid: 0, names: names(&["a", text]) },
            T::Create { fid: 0, name: text, perm: 0, mode: 0 },
            T::Wstat { fid: 0, stat: Stat { name: text, ..stat } },
            T::Wstat { fid: 0, stat: Stat { uid: text, ..stat } },
            T::Wstat { fid: 0, stat: Stat { gid: text, ..stat } },
            T::Wstat { fid: 0, stat: Stat { muid: text, ..stat } },
        ]
    }

    /// [`t_with`] for the messages a server sends.
    fn r_with(text: &str) -> [R<'_>; 6] {
        let stat = sample_stat();
        [
            R::Version { msize: 0, version: text },
            R::Error { name: text },
            R::Stat { stat: Stat { name: text, ..stat } },
            R::Stat { stat: Stat { uid: text, ..stat } },
            R::Stat { stat: Stat { gid: text, ..stat } },
            R::Stat { stat: Stat { muid: text, ..stat } },
        ]
    }

    /// A string with a NUL in it, in any place a message has a string,
    /// refuses the encode and writes nothing.
    #[test]
    fn a_nul_in_a_string_refuses_the_encode() {
        for text in ["\0", "a\0", "a\0b"] {
            let mut buf = [0xa5u8; 512];
            for msg in t_with(text) {
                assert_eq!(msg.encode(1, &mut buf), Err(ERR_BADSTR), "{msg:?}");
            }
            for msg in r_with(text) {
                assert_eq!(msg.encode(1, &mut buf), Err(ERR_BADSTR), "{msg:?}");
            }
            assert!(buf.iter().all(|&b| b == 0xa5));
        }
    }

    /// A string that is not text or has a NUL in it, in any place a message
    /// has a string, refuses the decode.
    #[test]
    fn a_bad_string_refuses_the_decode() {
        for bad in [0x00, 0xff] {
            for msg in t_with("aZb") {
                let mut buf = [0u8; 512];
                let n = msg.encode(1, &mut buf).expect("the buffer holds the message");
                let at = buf.iter().position(|&b| b == b'Z').expect("the marker");
                buf[at] = bad;
                assert_eq!(T::decode(&buf[..n]), Err(ERR_BADSTR), "{msg:?}");
            }
            for msg in r_with("aZb") {
                let mut buf = [0u8; 512];
                let n = msg.encode(1, &mut buf).expect("the buffer holds the message");
                let at = buf.iter().position(|&b| b == b'Z').expect("the marker");
                buf[at] = bad;
                assert_eq!(R::decode(&buf[..n]), Err(ERR_BADSTR), "{msg:?}");
            }
        }
    }

    /// A message with any single byte altered never panics the decode: the
    /// decode refuses what it cannot carry and carries what it can.
    #[test]
    fn a_single_byte_altered_never_panics_the_decode() {
        each_encoded(|buf, n, decode| {
            for at in 0..n {
                for value in (0..=0xff).step_by(if cfg!(miri) { 255 } else { 1 }) {
                    let mut altered = *buf;
                    altered[at] = value;
                    let _ = decode(&altered[..n]);
                    let _ = decode(&altered);
                }
            }
        });
    }

    /// Every buffer shorter than the message refuses the encode and is left
    /// as it was.
    #[test]
    fn a_buffer_too_short_refuses_the_encode() {
        fn check(encode: impl Fn(&mut [u8]) -> Result<usize, &'static str>) {
            let n = encode(&mut [0u8; 512]).expect("the buffer holds the message");
            for len in 0..n {
                let mut buf = [0xa5u8; 512];
                assert_eq!(encode(&mut buf[..len]), Err(ERR_SHORT), "{len} of {n}");
                assert!(buf.iter().all(|&b| b == 0xa5), "{len} of {n}");
            }
            assert_eq!(encode(&mut [0u8; 512][..n]), Ok(n));
        }
        for msg in t_messages() {
            check(|buf| msg.encode(1, buf));
        }
        for msg in r_messages() {
            check(|buf| msg.encode(1, buf));
        }
    }

    /// A string over 65535 bytes, or a stat record over 65535 bytes in all,
    /// cannot be carried: the encode refuses it and writes nothing.
    #[test]
    fn what_is_too_long_for_its_length_refuses_the_encode() {
        static LONG: [u8; 65_600] = [b'x'; 65_600];
        let long = core::str::from_utf8(&LONG).unwrap();
        let mut buf = [0xa5u8; 65_800];
        let error = |len| R::Error { name: &long[..len] };
        let stat = |len| Stat { name: &long[..len], ..sample_stat() };
        assert_eq!(error(65_536).encode(1, &mut buf), Err(ERR_BADLEN));
        for len in [65_481, 65_483, 65_536] {
            let wstat = T::Wstat { fid: 1, stat: stat(len) };
            assert_eq!(wstat.encode(1, &mut buf), Err(ERR_BADLEN));
            assert_eq!(R::Stat { stat: stat(len) }.encode(1, &mut buf), Err(ERR_BADLEN));
        }
        assert!(buf.iter().all(|&b| b == 0xa5));
        assert_eq!(error(65_535).encode(1, &mut buf), Ok(7 + 2 + 65_535));
        assert_eq!(R::decode(&buf), Ok((1, error(65_535))));
        let most = R::Stat { stat: stat(65_480) };
        assert_eq!(most.encode(1, &mut buf), Ok(7 + 2 + 65_535));
        assert_eq!(buf[7..11], [0xff, 0xff, 0xfd, 0xff]);
        assert_eq!(R::decode(&buf), Ok((1, most)));
        let most = T::Wstat { fid: 1, stat: stat(65_480) };
        assert_eq!(most.encode(1, &mut buf), Ok(7 + 4 + 2 + 65_535));
        assert_eq!(T::decode(&buf), Ok((1, most)));
    }

    /// [`message_len`] is the size field itself, read from its four bytes
    /// alone.
    #[test]
    fn the_message_len_comes_from_the_size_field_alone() {
        assert_eq!(message_len(&[]), Err(ERR_TRUNCATED));
        assert_eq!(message_len(&[0x13, 0, 0]), Err(ERR_TRUNCATED));
        assert_eq!(message_len(&[0x13, 0, 0, 0]), Ok(19));
        assert_eq!(message_len(&[0x13, 0, 0, 0, 0xff, 0xff]), Ok(19));
        assert_eq!(message_len(&[0x04, 0x03, 0x02, 0x01]), Ok(0x0102_0304));
    }

    /// Data of [`max_data`] bytes fits the msize in a write and in a read
    /// reply, and an msize too small for any gives none.
    #[test]
    fn the_most_data_fits_the_msize() {
        assert_eq!([0, 23, 24, 25].map(max_data), [0, 0, 0, 1]);
        assert_eq!((max_data(8192), max_data(u32::MAX)), (8168, u32::MAX - 24));
        let data = &[0u8; 512][..max_data(256) as usize];
        let mut buf = [0u8; 256];
        assert!(T::Write { fid: 1, offset: 0, data }.encode(1, &mut buf).is_ok());
        assert!(R::Read { data }.encode(1, &mut buf).is_ok());
    }
}
