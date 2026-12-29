//! The fids of a connection, and the reply to each request.

use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{DMAPPEND, DMDIR, DMEXCL, Qid, Stat};

use crate::table::Table;
use crate::tree::{By, ERR_GONE, Id, Tree, new_mode};

/// The largest message the server takes or sends.
pub const MSIZE: usize = 8192;

/// The smallest limit on messages a client may ask for: the stat of a file with
/// the longest name fits.
pub const MSIZE_MIN: usize = 512;

/// The most fids at once.
pub const NFID: usize = 4096;

/// The most bytes in the name of a user.
pub const USER_MAX: usize = 27;

/// The most users that attach between one version and the next.
pub const NUSER: usize = 8;

/// The most bytes a fid costs of memory: its place in the table, a quarter used at the
/// least.
pub const FID_COST: usize = 256;

const _: () = assert!(4 * size_of::<(u32, Fid)>() <= FID_COST);

pub const ERR_TAG: &str = "bad tag";
pub const ERR_MSIZE: &str = "message size too small";
pub const ERR_NOVERSION: &str = "no version agreed";
pub const ERR_NOAUTH: &str = "authentication not required";
pub const ERR_NOTREE: &str = "no such tree";
pub const ERR_NOFID: &str = "unknown fid";
pub const ERR_FIDUSED: &str = "fid in use";
pub const ERR_TOOMANY: &str = "too many fids";
pub const ERR_OPEN: &str = "fid already open";
pub const ERR_ACCESS: &str = "fid not open for that";
pub const ERR_OPENMODE: &str = "bad open mode";
pub const ERR_DIROFFSET: &str = "bad offset in directory";
pub const ERR_ISDIR: &str = "is a directory";
pub const ERR_EXCL: &str = "file is open for exclusive use";
pub const ERR_BADUSER: &str = "bad user name";
pub const ERR_MANYUSERS: &str = "too many users";

/// The version of a reply to a version the server does not know.
const UNKNOWN: &str = "unknown";

/// The size, type and tag of a message.
const HEADER: usize = 7;

/// The latest time a file can have: the next stands for no change in a wstat.
const TIME_MAX: u32 = u32::MAX - 1;

/// What the client calls a fid: a file, how it is open when it is, and which of the users
/// it is for.
struct Fid {
    file: Id,
    open: Option<Open>,
    user: u8,
}

/// An open fid: its mode, whether it has been read, and for a directory the offset its
/// last read ended at and the tree's place for that.
#[derive(Clone, Copy)]
struct Open {
    mode: u8,
    has_read: bool,
    offset: u64,
    place: u64,
}

impl Open {
    fn new(mode: u8) -> Open {
        Open { mode, has_read: false, offset: 0, place: 0 }
    }
}

/// The name of a user.
#[derive(Clone, Copy)]
struct User {
    len: u8,
    bytes: [u8; USER_MAX],
}

impl User {
    fn new(name: &str) -> Result<User, &'static str> {
        let mut bytes = [0; USER_MAX];
        bytes.get_mut(..name.len()).ok_or(ERR_BADUSER)?.copy_from_slice(name.as_bytes());
        Ok(User { len: name.len() as u8, bytes })
    }

    fn name(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.len as usize]).unwrap_or("")
    }
}

/// The server of one connection and its tree, with a clock that gives the seconds since
/// 1970.  The tree outlives the fids: a client that starts again with a Tversion finds the
/// files as they were.
pub struct Server<F, C> {
    tree: F,
    now: C,
    fids: Table<u32, Fid>,
    users: [User; NUSER],
    user_count: usize,
    msize: usize,
    has_version: bool,
}

impl<F: Tree, C: FnMut() -> u32> Server<F, C> {
    /// A server of `tree`, which asks `now` for the time of each change.
    pub fn new(tree: F, now: C) -> Server<F, C> {
        Server {
            tree,
            now,
            fids: Table::new(),
            users: [User { len: 0, bytes: [0; USER_MAX] }; NUSER],
            user_count: 0,
            msize: MSIZE,
            has_version: false,
        }
    }

    pub fn tree(&self) -> &F {
        &self.tree
    }

    /// The tree, to look at or change between two requests.
    pub fn tree_mut(&mut self) -> &mut F {
        &mut self.tree
    }

    pub fn into_tree(self) -> F {
        self.tree
    }

    /// How many fids there are.
    pub fn fid_count(&self) -> usize {
        self.fids.len()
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
            .and_then(|(tag, request)| self.answer(tag, &request, &mut records))
            .and_then(|reply| reply.encode(tag, out))
            .or_else(|name| R::Error { name }.encode(tag, out))
    }

    /// The reply to `request`.  What a read or a stat gives is put in
    /// `records`.  Only a version may have [`NOTAG`].
    fn answer<'a>(
        &'a mut self,
        tag: u16,
        request: &T<'_>,
        records: &'a mut [u8; MSIZE],
    ) -> Result<R<'a>, &'static str> {
        if tag == NOTAG && !matches!(request, T::Version { .. }) {
            return Err(ERR_TAG);
        }
        match *request {
            T::Version { msize, version } => self.version(msize, version),
            T::Auth { .. } => Err(ERR_NOAUTH),
            T::Attach { fid, afid, uname, aname } => self.attach(fid, afid, uname, aname),
            T::Flush { .. } => Ok(R::Flush),
            T::Walk { fid, newfid, ref names } => self.walk(fid, newfid, names.as_slice()),
            T::Open { fid, mode } => self.open(fid, mode),
            T::Create { fid, name, perm, mode } => self.create(fid, name, perm, mode),
            T::Read { fid, offset, count } => self.read(fid, offset, count, records),
            T::Write { fid, offset, data } => self.write(fid, offset, data),
            T::Clunk { fid } => {
                let fid = self.take_fid(fid)?;
                self.close(fid).map(|()| R::Clunk)
            }
            T::Remove { fid } => {
                let fid = self.take_fid(fid)?;
                let removed = self.change(fid.user, |tree, by| tree.remove(fid.file, by));
                let closed = self.close(fid);
                removed.and(closed).map(|()| R::Remove)
            }
            T::Stat { fid } => {
                let file = self.fid(fid)?.file;
                let len = self.tree.stat(file, records)?;
                Ok(R::Stat { stat: Stat::decode(&records[..len])? })
            }
            T::Wstat { fid, ref stat } => {
                let &Fid { file, user, .. } = self.fid(fid)?;
                self.change(user, |tree, by| tree.wstat(file, stat, by)).map(|()| R::Wstat)
            }
        }
    }

    /// Have `f` change the tree in the name of the user `user`, now.
    fn change<U>(&mut self, user: u8, f: impl FnOnce(&mut F, By<'_>) -> U) -> U {
        let time = (self.now)().min(TIME_MAX);
        f(&mut self.tree, By { uid: self.users[user as usize].name(), time })
    }

    fn fid(&self, fid: u32) -> Result<&Fid, &'static str> {
        self.fids.get(fid).ok_or(ERR_NOFID)
    }

    /// The file and the user of `fid`, which must not be open.
    fn closed_fid(&self, fid: u32) -> Result<(Id, u8), &'static str> {
        let fid = self.fid(fid)?;
        if fid.open.is_some() { Err(ERR_OPEN) } else { Ok((fid.file, fid.user)) }
    }

    /// How `fid` is open, and its file.
    fn open_fid(&self, fid: u32) -> Result<(Open, Id), &'static str> {
        let fid = self.fid(fid)?;
        Ok((fid.open.ok_or(ERR_ACCESS)?, fid.file))
    }

    /// Fail unless `fid` can be a new one.
    fn check_new_fid(&self, fid: u32) -> Result<(), &'static str> {
        if fid == NOFID || self.fids.get(fid).is_some() {
            return Err(ERR_FIDUSED);
        }
        if self.fids.len() >= NFID { Err(ERR_TOOMANY) } else { Ok(()) }
    }

    /// Make `fid` stand for `file`, not open, in place of what it did if it is not
    /// new.
    fn put_fid(&mut self, fid: u32, file: Id, user: u8) -> Result<(), &'static str> {
        if self.fids.get(fid).is_none() {
            self.fids.reserve()?;
            self.tree.take_fid()?;
        }
        self.fids.insert(fid, Fid { file, open: None, user });
        Ok(())
    }

    /// Note that `fid` is open as `open` says.
    fn set_open(&mut self, fid: u32, open: Open) -> Result<(), &'static str> {
        self.fids.get_mut(fid).ok_or(ERR_NOFID)?.open = Some(open);
        Ok(())
    }

    /// Take `fid` out of the table.
    fn take_fid(&mut self, fid: u32) -> Result<Fid, &'static str> {
        let taken = self.fids.remove(fid).ok_or(ERR_NOFID)?;
        self.tree.give_fid();
        Ok(taken)
    }

    /// Let go of the file of a fid that is no more, and remove it when it was
    /// opened with [`ORCLOSE`].  When the time it was read cannot be set, nothing is lost
    /// that the client asked for, so that is no error.
    fn close(&mut self, fid: Fid) -> Result<(), &'static str> {
        let Some(open) = fid.open else { return Ok(()) };
        let mut removed = Ok(());
        if open.mode & ORCLOSE != 0 {
            removed = self.change(fid.user, |tree, by| tree.remove(fid.file, by));
            removed = if removed == Err(ERR_GONE) { Ok(()) } else { removed };
        } else if open.has_read && self.tree.check_there(fid.file).is_ok() {
            let _ = self.change(fid.user, |tree, by| tree.set_atime(fid.file, by.time));
        }
        removed.and(self.tree.close(fid.file))
    }

    /// Clunk every fid, as a new version and the end of the connection do.  Gives the first
    /// error.
    pub fn clunk_all(&mut self) -> Result<(), &'static str> {
        let mut result = Ok(());
        while let Some(fid) = self.fids.pop() {
            self.tree.give_fid();
            result = result.and(self.close(fid));
        }
        result
    }

    /// Start the connection again, with no fids.
    fn version(&mut self, msize: u32, version: &str) -> Result<R<'static>, &'static str> {
        let _ = self.clunk_all();
        self.user_count = 0;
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

    /// The number of the user `name`, who is noted if new.  A name must be one that a file's
    /// owner can have.
    fn user(&mut self, name: &str) -> Result<u8, &'static str> {
        if name.is_empty() || name.bytes().any(|byte| byte.is_ascii_control()) {
            return Err(ERR_BADUSER);
        }
        let known = self.users[..self.user_count].iter().position(|user| user.name() == name);
        let at = known.unwrap_or(self.user_count);
        if known.is_none() {
            *self.users.get_mut(at).ok_or(ERR_MANYUSERS)? = User::new(name)?;
            self.user_count += 1;
        }
        Ok(at as u8)
    }

    fn attach(
        &mut self,
        fid: u32,
        afid: u32,
        uname: &str,
        aname: &str,
    ) -> Result<R<'static>, &'static str> {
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
        let root = self.tree.root();
        let qid = self.tree.qid(root)?;
        let user = self.user(uname)?;
        self.put_fid(fid, root, user)?;
        Ok(R::Attach { qid })
    }

    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Result<R<'static>, &'static str> {
        let (mut file, user) = self.closed_fid(fid)?;
        self.tree.check_there(file)?;
        if newfid != fid {
            self.check_new_fid(newfid)?;
        }
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            let next = self.tree.walk(file, name).and_then(|next| Ok((next, self.tree.qid(next)?)));
            match next {
                Ok(next) => (file, qids[walked]) = next,
                Err(err) if walked == 0 => return Err(err),
                Err(_) => break,
            }
            walked += 1;
        }
        if walked == names.len() {
            self.put_fid(newfid, file, user)?;
        }
        Ok(R::Walk { qids: Qids::new(&qids[..walked])? })
    }

    fn open(&mut self, fid: u32, mode: u8) -> Result<R<'static>, &'static str> {
        let (file, user) = self.closed_fid(fid)?;
        let file_mode = self.tree.mode(file)?;
        check_open_mode(mode, file_mode & DMDIR != 0)?;
        if file_mode & DMEXCL != 0
            && self.fids.values().any(|fid| fid.file == file && fid.open.is_some())
        {
            return Err(ERR_EXCL);
        }
        self.tree.open(file)?;
        let is_emptied = mode & OTRUNC != 0 && file_mode & DMAPPEND == 0;
        let emptied = match is_emptied {
            true => self.change(user, |tree, by| tree.empty(file, by)),
            false => Ok(()),
        };
        let qid = self.finish_open(fid, file, mode, emptied)?;
        Ok(R::Open { qid, iounit: self.max_data() })
    }

    fn create(
        &mut self,
        fid: u32,
        name: &str,
        perm: u32,
        mode: u8,
    ) -> Result<R<'static>, &'static str> {
        let (dir, user) = self.closed_fid(fid)?;
        check_open_mode(mode, perm & DMDIR != 0)?;
        let perm = new_mode(perm, self.tree.mode(dir)?);
        self.tree.check_open_room()?;
        let file = self.change(user, |tree, by| tree.create(dir, name, perm, by))?;
        if let Err(err) = self.tree.open(file) {
            let _ = self.change(user, |tree, by| tree.remove(file, by));
            return Err(err);
        }
        let qid = self.finish_open(fid, file, mode, Ok(()))?;
        Ok(R::Create { qid, iounit: self.max_data() })
    }

    /// Have `fid` be the file `file`, which the tree has opened, with the mode `mode`, and
    /// give the qid.  When that fails, or `done` is an error, the file is closed again and
    /// `fid` stays as it is.
    fn finish_open(
        &mut self,
        fid: u32,
        file: Id,
        mode: u8,
        done: Result<(), &'static str>,
    ) -> Result<Qid, &'static str> {
        let opened = done.and_then(|()| {
            let qid = self.tree.qid(file)?;
            let fid = self.fids.get_mut(fid).ok_or(ERR_NOFID)?;
            fid.file = file;
            fid.open = Some(Open::new(mode));
            Ok(qid)
        });
        if opened.is_err() {
            let _ = self.tree.close(file);
        }
        opened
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
        let buf = &mut records[..count];
        let len = if self.tree.mode(file)? & DMDIR != 0 {
            self.read_dir(fid, offset, buf)?
        } else {
            let len = self.tree.read(file, offset, buf)?;
            self.set_open(fid, Open { has_read: true, ..open })?;
            len
        };
        Ok(R::Read { data: &records[..len] })
    }

    /// Fill `buf` with whole records of the directory `fid` from `offset`, which
    /// is 0 or where the last read ended, and give their length.
    fn read_dir(&mut self, fid: u32, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let (mut open, dir) = self.open_fid(fid)?;
        if offset == 0 {
            (open.offset, open.place) = (0, 0);
        }
        if offset != open.offset {
            return Err(ERR_DIROFFSET);
        }
        let (len, place) = self.tree.read_dir(dir, open.place, buf)?;
        self.set_open(fid, Open { has_read: true, offset: offset + len as u64, place, ..open })?;
        Ok(len)
    }

    fn write(&mut self, fid: u32, offset: u64, data: &[u8]) -> Result<R<'static>, &'static str> {
        let (open, file) = self.open_fid(fid)?;
        if !matches!(open.mode & 3, OWRITE | ORDWR) {
            return Err(ERR_ACCESS);
        }
        let user = self.fid(fid)?.user;
        self.change(user, |tree, by| tree.write(file, offset, data, by))?;
        Ok(R::Write { count: data.len() as u32 })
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
