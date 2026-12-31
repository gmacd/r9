//! The fids of a connection, and the reply to each request.

use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{DMAPPEND, DMDIR, DMEXCL, Qid, Stat};

use crate::access::{
    Attributes, ERR_BADUSER, ERR_PERM, EXECUTE, Groups, KEEPER, Name, READ, WRITE,
};
use crate::table::Table;
use crate::tree::{By, ERR_GONE, Id, Tree, new_mode};

/// The largest message the server takes or sends.
pub const MSIZE: usize = 8192;

/// The smallest limit on messages a client may ask for: the stat of a file with
/// the longest name fits.
pub const MSIZE_MIN: usize = 512;

/// The most fids at once.
pub const NFID: usize = 4096;

/// The most users that attach between one version and the next.
pub const NUSER: usize = 64;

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
pub const ERR_MANYOPEN: &str = "too many open files";
pub const ERR_OPEN: &str = "fid already open";
pub const ERR_ACCESS: &str = "fid not open for that";
pub const ERR_OPENMODE: &str = "bad open mode";
pub const ERR_DIROFFSET: &str = "bad offset in directory";
pub const ERR_ISDIR: &str = "is a directory";
pub const ERR_EXCL: &str = "file is open for exclusive use";
pub const ERR_MANYUSERS: &str = "too many users";
pub const ERR_FIXED: &str = "qid and atime cannot change";
pub const ERR_APPEND: &str = "file is only for appending";

/// The version of a reply to a version the server does not know.
pub(crate) const UNKNOWN: &str = "unknown";

/// The size, type and tag of a message.
pub(crate) const HEADER: usize = 7;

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

/// How many fids a user has, and how many of them are open.
#[derive(Clone, Copy, Default)]
struct Held {
    fids: usize,
    opens: usize,
}

/// The server of one connection and its tree, with a clock that gives the seconds since
/// 1970.  The tree outlives the fids: a client that starts again with a Tversion finds the
/// files as they were.
///
/// It grants a request only to a user who has the permissions for it, unless it is told
/// otherwise by [`set_checks`](Server::set_checks).  Then a user may also have only half of the fids and open
/// files that there is room for, and all users together three quarters.  The rest is for [`KEEPER`] and the owner
/// of the root, so that nobody keeps them from the files.
pub struct Server<F, C> {
    tree: F,
    now: C,
    fids: Table<u32, Fid>,
    users: [Name; NUSER],
    user_count: usize,
    /// What each of the users has.
    held: [Held; NUSER],
    groups: Groups,
    has_checks: bool,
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
            users: [Name::EMPTY; NUSER],
            user_count: 0,
            held: [Held::default(); NUSER],
            groups: Groups::default(),
            has_checks: true,
            msize: MSIZE,
            has_version: false,
        }
    }

    /// Ask for permissions, or for none: then everybody may do what somebody may, and also set
    /// the owner of a file and who changed it last.
    pub fn set_checks(&mut self, has_checks: bool) {
        self.has_checks = has_checks;
    }

    /// Go by `groups` from the next request on.  A fid that is open stays so.
    pub fn set_groups(&mut self, groups: Groups) {
        self.groups = groups;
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
                let has_right = fid.open.is_some_and(|open| open.mode & ORCLOSE != 0);
                let checked = if has_right { Ok(()) } else { self.check_above(fid.file, fid.user) };
                let removed = checked
                    .and_then(|()| self.change(fid.user, |tree, by| tree.remove(fid.file, by)));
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
                self.wstat(file, user, stat, records).map(|()| R::Wstat)
            }
        }
    }

    /// Have `f` change the tree in the name of the user `user`, now.
    fn change<U>(&mut self, user: u8, f: impl FnOnce(&mut F, By<'_>) -> U) -> U {
        let time = (self.now)().min(TIME_MAX);
        f(&mut self.tree, By { uid: self.users[user as usize].as_str(), time })
    }

    /// Fail unless `user` has the permissions `wanted` for `file`.
    fn check(&self, file: &Attributes, user: u8, wanted: u32) -> Result<(), &'static str> {
        let user = &self.users[user as usize];
        let is_allowed = !self.has_checks || self.groups.allow(file, user.as_str(), wanted);
        if is_allowed { Ok(()) } else { Err(ERR_PERM) }
    }

    /// Fail unless `user` may change the directory that the file `id` is in.
    fn check_above(&mut self, id: Id, user: u8) -> Result<(), &'static str> {
        if !self.has_checks {
            return Ok(());
        }
        let dir = self.tree.parent(id)?;
        let dir = self.tree.attributes(dir)?;
        self.check(&dir, user, WRITE)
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
            self.held[usize::from(user)].fids += 1;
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
        self.let_go(&taken);
        Ok(taken)
    }

    /// Count `fid`, which is no more, for its user no longer.
    fn let_go(&mut self, fid: &Fid) {
        let held = &mut self.held[usize::from(fid.user)];
        held.fids -= 1;
        held.opens -= usize::from(fid.open.is_some());
    }

    /// Whether `user` may have one more of what `count` counts, of which there is room for `max`.
    fn has_share(
        &mut self,
        user: u8,
        max: usize,
        count: fn(&Held) -> usize,
    ) -> Result<bool, &'static str> {
        let used: usize = self.held.iter().map(count).sum();
        if !self.has_checks || used < max / 2 {
            return Ok(true);
        }
        let root = self.tree.root();
        let owner = self.tree.attributes(root)?.uid;
        let is_keeper = |name: &Name| {
            crate::is_user(name.as_str()) && [KEEPER, owner.as_str()].contains(&name.as_str())
        };
        let kept = self.users.iter().zip(&self.held).filter(|(name, _)| is_keeper(name));
        let others = used - kept.map(|(_, held)| count(held)).sum::<usize>();
        let user = usize::from(user);
        let is_within = count(&self.held[user]) < max / 2 && others < max / 4 * 3;
        Ok(is_keeper(&self.users[user]) || is_within)
    }

    /// Fail unless `user` may have one more fid.
    fn check_fid_share(&mut self, user: u8) -> Result<(), &'static str> {
        if self.has_share(user, NFID, |held| held.fids)? { Ok(()) } else { Err(ERR_TOOMANY) }
    }

    /// Fail unless `user` may have one more file open.
    fn check_open_share(&mut self, user: u8) -> Result<(), &'static str> {
        let max = self.tree.open_max();
        if self.has_share(user, max, |held| held.opens)? { Ok(()) } else { Err(ERR_MANYOPEN) }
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
        } else if open.has_read && self.tree.parent(fid.file).is_ok() {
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
            self.let_go(&fid);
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

    /// The number of the user `name`, who is noted if new, when there is no more room in place of one
    /// who has no fid.  A name must be one that a file's
    /// owner can have.
    fn user(&mut self, name: &str) -> Result<u8, &'static str> {
        if name.is_empty() || name.bytes().any(|byte| byte.is_ascii_control()) {
            return Err(ERR_BADUSER);
        }
        let known = self.users[..self.user_count].iter().position(|user| user.as_str() == name);
        if let Some(at) = known {
            return Ok(at as u8);
        }
        let name = Name::new(name)?;
        let is_unused = |&at: &usize| self.fids.values().all(|fid| usize::from(fid.user) != at);
        let at = if self.user_count < NUSER {
            self.user_count += 1;
            self.user_count - 1
        } else {
            (0..NUSER).find(is_unused).ok_or(ERR_MANYUSERS)?
        };
        self.users[at] = name;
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
        if self.has_checks
            && let Ok(Some(groups)) = self.tree.new_groups()
        {
            self.groups = groups;
        }
        let root = self.tree.root();
        let qid = self.tree.attributes(root)?.qid;
        let users = self.user_count;
        let user = self.user(uname)?;
        let is_put = self.check_fid_share(user).and_then(|()| self.put_fid(fid, root, user));
        is_put.inspect_err(|_| self.user_count = users)?;
        Ok(R::Attach { qid })
    }

    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Result<R<'static>, &'static str> {
        let (mut file, user) = self.closed_fid(fid)?;
        self.tree.parent(file)?;
        if newfid != fid {
            self.check_new_fid(newfid)?;
            self.check_fid_share(user)?;
        }
        let mut dir = if names.is_empty() { None } else { Some(self.tree.attributes(file)?) };
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            let is_allowed = dir.is_none_or(|dir| self.may_step(file, &dir, user, name));
            let next = if is_allowed { self.tree.walk(file, name) } else { Err(ERR_PERM) };
            match next.and_then(|next| Ok((next, self.tree.attributes(next)?))) {
                Ok((next, attributes)) => {
                    (file, dir, qids[walked]) = (next, Some(attributes), attributes.qid);
                }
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

    /// Whether `user` may look `name` up in the directory `id`, which is `dir`.  The step up from
    /// the root leads nowhere and needs nothing.  What is no directory is left to the tree to
    /// refuse.
    fn may_step(&self, id: Id, dir: &Attributes, user: u8, name: &str) -> bool {
        !dir.is_dir()
            || id == self.tree.root() && name == ".."
            || self.check(dir, user, EXECUTE).is_ok()
    }

    fn open(&mut self, fid: u32, mode: u8) -> Result<R<'static>, &'static str> {
        let (file, user) = self.closed_fid(fid)?;
        let attributes = self.tree.attributes(file)?;
        check_open_mode(mode, attributes.is_dir())?;
        self.check(&attributes, user, open_needs(mode))?;
        if mode & ORCLOSE != 0 {
            self.check_above(file, user)?;
        }
        if attributes.mode & DMEXCL != 0
            && self.fids.values().any(|fid| fid.file == file && fid.open.is_some())
        {
            return Err(ERR_EXCL);
        }
        self.check_open_share(user)?;
        self.tree.open(file)?;
        let is_emptied = mode & OTRUNC != 0 && attributes.mode & DMAPPEND == 0;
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
        let above = self.tree.attributes(dir)?;
        if above.is_dir() {
            self.check(&above, user, WRITE)?;
        }
        let perm = new_mode(perm, above.mode);
        self.check_open_share(user)?;
        self.tree.check_open_room()?;
        let file = self.change(user, |tree, by| tree.create(dir, name, perm, by))?;
        if let Err(err) = self.tree.open(file) {
            let _ = self.change(user, |tree, by| tree.remove(file, by));
            return Err(err);
        }
        let opened = self.finish_open(fid, file, mode, Ok(()));
        if opened.is_err() {
            let _ = self.change(user, |tree, by| tree.remove(file, by));
        }
        let qid = opened?;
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
            let qid = self.tree.attributes(file)?.qid;
            let fid = self.fids.get_mut(fid).ok_or(ERR_NOFID)?;
            fid.file = file;
            fid.open = Some(Open::new(mode));
            self.held[usize::from(fid.user)].opens += 1;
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
        let len = if self.tree.attributes(file)?.is_dir() {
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
        if !data.is_empty() {
            self.change(user, |tree, by| tree.write(file, offset, data, by))?;
        }
        Ok(R::Write { count: data.len() as u32 })
    }

    /// Make the changes that `wanted` has over what the file `id` is, when `user` may make each
    /// of them as the file is now.  A value the file has already is no change, and the type and
    /// device are not looked at, as the kernel puts its own there.  A new length sets the mtime and
    /// the muid, so with one a value given for these is a change in any case.
    fn wstat(
        &mut self,
        id: Id,
        user: u8,
        wanted: &Stat<'_>,
        records: &mut [u8; MSIZE],
    ) -> Result<(), &'static str> {
        const KEEP: Stat<'static> = Stat::unchanged();
        let mut changes = Stat { ty: KEEP.ty, dev: KEEP.dev, ..*wanted };
        if changes == KEEP {
            return self.change(user, |tree, by| tree.wstat(id, &KEEP, by));
        }
        let now = self.tree.attributes(id)?;
        keep_equal(&mut changes.qid, now.qid, KEEP.qid);
        keep_equal(&mut changes.mode, now.mode, KEEP.mode);
        keep_equal(&mut changes.atime, now.atime, KEEP.atime);
        keep_equal(&mut changes.length, now.length, KEEP.length);
        keep_equal(&mut changes.uid, now.uid.as_str(), KEEP.uid);
        keep_equal(&mut changes.gid, now.gid.as_str(), KEEP.gid);
        if changes.length == KEEP.length {
            keep_equal(&mut changes.mtime, now.mtime, KEEP.mtime);
            if self.has_checks || changes.mtime == KEEP.mtime {
                keep_equal(&mut changes.muid, now.muid.as_str(), KEEP.muid);
            }
        }
        if changes.name != KEEP.name {
            let len = self.tree.stat(id, records)?;
            keep_equal(&mut changes.name, Stat::decode(&records[..len])?.name, KEEP.name);
        }
        if self.has_checks {
            self.check_changes(id, &now, user, &changes)?;
        }
        if (changes.qid, changes.atime) != (KEEP.qid, KEEP.atime) {
            return Err(ERR_FIXED);
        }
        if changes.length != KEEP.length && now.mode & DMAPPEND != 0 {
            return Err(ERR_APPEND);
        }
        self.change(user, |tree, by| tree.wstat(id, &changes, by))
    }

    /// Fail unless `user` may make each of `changes` to the file `id`, which is `file`.
    fn check_changes(
        &mut self,
        id: Id,
        file: &Attributes,
        user: u8,
        changes: &Stat<'_>,
    ) -> Result<(), &'static str> {
        const KEEP: Stat<'static> = Stat::unchanged();
        if changes.name != KEEP.name {
            self.check_above(id, user)?;
        }
        if changes.length != KEEP.length {
            self.check(file, user, WRITE)?;
        }
        let user = self.users[user as usize].as_str();
        let is_administered = (changes.mode, changes.mtime) != (KEEP.mode, KEEP.mtime);
        let is_refused = is_administered && !self.groups.may_administer(file, user)
            || changes.gid != KEEP.gid && !self.groups.may_regroup(file, user, changes.gid)
            || (changes.uid, changes.muid) != (KEEP.uid, KEEP.muid);
        if is_refused { Err(ERR_PERM) } else { Ok(()) }
    }
}

/// Have `wanted` be `keep`, which stands for no change, when it is what there is `now`.
fn keep_equal<U: PartialEq>(wanted: &mut U, now: U, keep: U) {
    if *wanted == now {
        *wanted = keep;
    }
}

/// The permissions for a file that an open with `mode` needs.
fn open_needs(mode: u8) -> u32 {
    let needs = match mode & 3 {
        OREAD => READ,
        OWRITE => WRITE,
        ORDWR => READ | WRITE,
        _ => EXECUTE,
    };
    if mode & OTRUNC != 0 { needs | WRITE } else { needs }
}

/// Fail unless a file, or a directory, can be opened with `mode`.  A directory
/// is only read.
fn check_open_mode(mode: u8, is_dir: bool) -> Result<(), &'static str> {
    if mode & !(3 | OTRUNC | ORCLOSE) != 0 {
        return Err(ERR_OPENMODE);
    }
    if is_dir && mode != OREAD { Err(ERR_ISDIR) } else { Ok(()) }
}
