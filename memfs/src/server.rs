//! The fids of a connection, and the reply to each request.

use alloc::collections::BTreeMap;
use core::mem;

use ninep::msg::{
    MAXWELEM, NOFID, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{DMDIR, Qid};

use crate::tree::{ERR_ISDIR, Id, ROOT, Tree};

/// The largest message the server takes or sends.
pub const MSIZE: usize = 8192;

/// The smallest limit on messages a client may ask for: the stat of a file with
/// the longest name fits.
pub const MSIZE_MIN: usize = 512;

/// The most fids at once.
pub const NFID: usize = 4096;

pub(crate) const ERR_MSIZE: &str = "message size too small";
pub(crate) const ERR_NOVERSION: &str = "no version agreed";
pub(crate) const ERR_NOAUTH: &str = "authentication not required";
pub(crate) const ERR_NOTREE: &str = "no such tree";
pub(crate) const ERR_NOFID: &str = "unknown fid";
pub(crate) const ERR_FIDUSED: &str = "fid in use";
pub(crate) const ERR_TOOMANY: &str = "too many fids";
pub(crate) const ERR_OPEN: &str = "fid already open";
pub(crate) const ERR_ACCESS: &str = "fid not open for that";
pub(crate) const ERR_OPENMODE: &str = "bad open mode";
pub(crate) const ERR_DIROFFSET: &str = "bad offset in directory";
pub(crate) const ERR_COUNT: &str = "count too small for a directory entry";

/// The version of a reply to a version the server does not know.
const UNKNOWN: &str = "unknown";

/// The size, type and tag of a message.
const HEADER: usize = 7;

/// What the client calls a fid: a file, and how it is open when it is.
struct Fid {
    file: Id,
    open: Option<Open>,
}

/// An open fid: its mode, and for a directory the offset its last read ended at
/// and the last file that read gave.
#[derive(Clone, Copy)]
struct Open {
    mode: u8,
    offset: u64,
    last: Id,
}

impl Open {
    fn new(mode: u8) -> Open {
        Open { mode, offset: 0, last: 0 }
    }
}

/// The server of one connection and its tree.  The tree outlives the fids: a
/// client that starts again with a Tversion finds the files as they were.
pub struct Server {
    tree: Tree,
    fids: BTreeMap<u32, Fid>,
    msize: usize,
    has_version: bool,
}

impl Default for Server {
    fn default() -> Server {
        Server::new()
    }
}

impl Server {
    /// A server of an empty tree.
    pub fn new() -> Server {
        Server { tree: Tree::new(), fids: BTreeMap::new(), msize: MSIZE, has_version: false }
    }

    /// The most bytes of the next message, either way.
    pub fn msize(&self) -> usize {
        self.msize
    }

    /// Answer the request `message` into `out`, which has room for
    /// [`msize`](Server::msize) bytes, and give the length of the reply.  A
    /// request that cannot be granted or makes no sense is answered with its
    /// error.  Fails only when `message` is not the length it says.
    pub fn reply(&mut self, message: &[u8], out: &mut [u8]) -> Result<usize, &'static str> {
        if message_len(message)? != message.len() {
            return Err(ninep::ERR_BADLEN);
        }
        let tag = u16::from_le_bytes([message[HEADER - 2], message[HEADER - 1]]);
        let mut records = [0; MSIZE];
        let out = &mut out[..self.msize];
        T::decode(message)
            .and_then(|(_, request)| self.answer(&request, &mut records))
            .and_then(|reply| reply.encode(tag, out))
            .or_else(|name| R::Error { name }.encode(tag, out))
    }

    /// The reply to `request`.  A read of a directory puts its records in
    /// `records`.
    fn answer<'a>(
        &'a mut self,
        request: &T<'_>,
        records: &'a mut [u8; MSIZE],
    ) -> Result<R<'a>, &'static str> {
        match *request {
            T::Version { msize, version } => self.version(msize, version),
            T::Auth { .. } => Err(ERR_NOAUTH),
            T::Attach { fid, afid, aname, .. } => self.attach(fid, afid, aname),
            T::Flush { .. } => Ok(R::Flush),
            T::Walk { fid, newfid, ref names } => self.walk(fid, newfid, names.as_slice()),
            T::Open { fid, mode } => self.open(fid, mode),
            T::Create { fid, name, perm, mode } => self.create(fid, name, perm, mode),
            T::Read { fid, offset, count } => self.read(fid, offset, count, records),
            T::Write { fid, offset, data } => self.write(fid, offset, data),
            T::Clunk { fid } => {
                let fid = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
                self.close(fid);
                Ok(R::Clunk)
            }
            T::Remove { fid } => {
                let fid = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
                let removed = self.tree.remove(fid.file);
                self.close(fid);
                removed.map(|()| R::Remove)
            }
            T::Stat { fid } => Ok(R::Stat { stat: self.tree.stat(self.fid(fid)?.file)? }),
            T::Wstat { fid, ref stat } => {
                self.tree.wstat(self.fid(fid)?.file, stat)?;
                Ok(R::Wstat)
            }
        }
    }

    fn fid(&self, fid: u32) -> Result<&Fid, &'static str> {
        self.fids.get(&fid).ok_or(ERR_NOFID)
    }

    /// The file of `fid`, which must not be open.
    fn closed_fid(&self, fid: u32) -> Result<Id, &'static str> {
        let fid = self.fid(fid)?;
        if fid.open.is_some() { Err(ERR_OPEN) } else { Ok(fid.file) }
    }

    /// How `fid` is open, and its file.
    fn open_fid(&self, fid: u32) -> Result<(Open, Id), &'static str> {
        let fid = self.fid(fid)?;
        Ok((fid.open.ok_or(ERR_ACCESS)?, fid.file))
    }

    /// Fail unless `fid` can be a new one.
    fn check_new_fid(&self, fid: u32) -> Result<(), &'static str> {
        if fid == NOFID || self.fids.contains_key(&fid) {
            return Err(ERR_FIDUSED);
        }
        if self.fids.len() >= NFID { Err(ERR_TOOMANY) } else { Ok(()) }
    }

    /// Let go of the file of a fid that is no more, and remove it when it was
    /// opened with [`ORCLOSE`].
    fn close(&mut self, fid: Fid) {
        if let Some(open) = fid.open {
            if open.mode & ORCLOSE != 0 {
                let _ = self.tree.remove(fid.file);
            }
            self.tree.close(fid.file);
        }
    }

    /// Start the connection again, with no fids.
    fn version(&mut self, msize: u32, version: &str) -> Result<R<'static>, &'static str> {
        for fid in mem::take(&mut self.fids).into_values() {
            self.close(fid);
        }
        self.has_version = false;
        self.msize = MSIZE;
        let msize = MSIZE.min(msize as usize);
        if version != VERSION {
            return Ok(R::Version { msize: msize as u32, version: UNKNOWN });
        }
        if msize < MSIZE_MIN {
            return Err(ERR_MSIZE);
        }
        self.has_version = true;
        self.msize = msize;
        Ok(R::Version { msize: msize as u32, version: VERSION })
    }

    fn attach(&mut self, fid: u32, afid: u32, aname: &str) -> Result<R<'static>, &'static str> {
        if !self.has_version {
            return Err(ERR_NOVERSION);
        }
        if afid != NOFID {
            return Err(ERR_NOAUTH);
        }
        if !aname.is_empty() {
            return Err(ERR_NOTREE);
        }
        self.check_new_fid(fid)?;
        self.fids.insert(fid, Fid { file: ROOT, open: None });
        Ok(R::Attach { qid: self.tree.qid(ROOT)? })
    }

    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Result<R<'static>, &'static str> {
        let mut file = self.closed_fid(fid)?;
        self.tree.parent(file)?;
        if newfid != fid {
            self.check_new_fid(newfid)?;
        }
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            match self.tree.walk(file, name) {
                Ok(next) => file = next,
                Err(err) if walked == 0 => return Err(err),
                Err(_) => break,
            }
            qids[walked] = self.tree.qid(file)?;
            walked += 1;
        }
        if walked == names.len() {
            self.fids.insert(newfid, Fid { file, open: None });
        }
        Ok(R::Walk { qids: Qids::new(&qids[..walked])? })
    }

    fn open(&mut self, fid: u32, mode: u8) -> Result<R<'static>, &'static str> {
        let file = self.closed_fid(fid)?;
        check_open_mode(mode, self.tree.is_dir(file)?)?;
        self.tree.open(file)?;
        self.fids.insert(fid, Fid { file, open: Some(Open::new(mode)) });
        if mode & OTRUNC != 0 {
            self.tree.set_len(file, 0)?;
        }
        Ok(R::Open { qid: self.tree.qid(file)?, iounit: self.max_data() })
    }

    fn create(
        &mut self,
        fid: u32,
        name: &str,
        perm: u32,
        mode: u8,
    ) -> Result<R<'static>, &'static str> {
        let dir = self.closed_fid(fid)?;
        check_open_mode(mode, perm & DMDIR != 0)?;
        let file = self.tree.create(dir, name, perm)?;
        self.tree.open(file)?;
        self.fids.insert(fid, Fid { file, open: Some(Open::new(mode)) });
        Ok(R::Create { qid: self.tree.qid(file)?, iounit: self.max_data() })
    }

    /// The most bytes of one read or write.
    fn max_data(&self) -> u32 {
        max_data(self.msize as u32)
    }

    fn read<'a>(
        &'a mut self,
        fid: u32,
        offset: u64,
        count: u32,
        records: &'a mut [u8; MSIZE],
    ) -> Result<R<'a>, &'static str> {
        let (open, file) = self.open_fid(fid)?;
        if open.mode & 3 == OWRITE {
            return Err(ERR_ACCESS);
        }
        let count = count.min(self.max_data()) as usize;
        if !self.tree.is_dir(file)? {
            return Ok(R::Read { data: self.tree.read(file, offset, count)? });
        }
        let len = self.read_dir(fid, offset, &mut records[..count])?;
        Ok(R::Read { data: &records[..len] })
    }

    /// Fill `buf` with whole records of the directory `fid` from `offset`, which
    /// is 0 or where the last read ended, and give their length.
    fn read_dir(&mut self, fid: u32, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let (mut open, dir) = self.open_fid(fid)?;
        if offset == 0 {
            open = Open::new(open.mode);
        }
        if offset != open.offset {
            return Err(ERR_DIROFFSET);
        }
        let mut len = 0;
        for file in self.tree.files_after(dir, open.last)? {
            match self.tree.stat(file)?.encode(&mut buf[len..]) {
                Ok(n) => len += n,
                Err(_) if len > 0 => break,
                Err(_) => return Err(ERR_COUNT),
            }
            open.last = file;
        }
        open.offset += len as u64;
        self.fids.insert(fid, Fid { file: dir, open: Some(open) });
        Ok(len)
    }

    fn write(&mut self, fid: u32, offset: u64, data: &[u8]) -> Result<R<'static>, &'static str> {
        let (open, file) = self.open_fid(fid)?;
        if !matches!(open.mode & 3, OWRITE | ORDWR) {
            return Err(ERR_ACCESS);
        }
        self.tree.write(file, offset, data)?;
        Ok(R::Write { count: data.len() as u32 })
    }

    /// The number of fids, of files, and of bytes the contents of the files take.
    #[cfg(test)]
    pub(crate) fn usage(&self) -> (usize, usize, usize) {
        let (files, bytes) = self.tree.usage();
        (self.fids.len(), files, bytes)
    }
}

/// Fail unless a file, or a directory, can be opened with `mode`.  A directory
/// is only read.
fn check_open_mode(mode: u8, is_dir: bool) -> Result<(), &'static str> {
    if mode & !(3 | OTRUNC | ORCLOSE) != 0 {
        return Err(ERR_OPENMODE);
    }
    if is_dir && mode != OREAD { Err(ERR_ISDIR) } else { Ok(()) }
}
