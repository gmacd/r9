//! The device of posted files `#s`: Plan 9's `srv(3)`, a flat directory all
//! processes share, where one process leaves an open file for others to find
//! by name.
//!
//! A process creates a file here, to write only, and writes the number of one
//! of its descriptors to it as decimal text, once.  The file then holds that
//! descriptor's Chan, whatever happens to the descriptor and the process, and
//! an open of the file gives the Chan when its mode allows the access asked
//! for.  Those who open it share the Chan, and so its offset, as after a `dup`.
//! A remove takes the file away and lets go of the Chan; those who have it
//! open keep it.  With `ORCLOSE` the create's own last close removes the file.
//!
//! A file made with [`DMMOUNT`](ninep::DMMOUNT) in its permissions is only for mounts.  The
//! post then claims the Chan for the kernel, as its first mount would: no process reads
//! or writes it from then on, by whatever descriptor.  So no program can send the server
//! bytes that aren't the kernel's, and end it with them.  Only a Chan that could be mounted
//! is posted there, or one that others share, as a console, would be lost to them.
//!
//! A create by the host's owner takes the place of a file of the same name that another user made.
//!
//! A Chan is posted once.  Else a second name for it could be taken away and made again for
//! another server, while the name space of those who mounted the first says that name.
//!
//! No file of this device can be posted: one could hold itself, and then
//! never close.
//!
//! The files are a fixed table of [`NSRV`] behind one interrupt-masking lock,
//! held only to read or change the table.  Closing a Chan may sleep, so none is
//! dropped in a hold: a removed file leaves the table with its Chan and drops
//! after.  A qid path is given out once, so a file that was removed is never
//! taken for a later one of its name.

use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{
    self, Dev, ERR_BADARG, ERR_BADFD, ERR_EXISTS, ERR_NOENT, ERR_UNSUPPORTED, Name, Owner,
};
use crate::lock::IrqLock;
use crate::syscall::{OEXCL, ORCLOSE, OTRUNC, OWRITE};

/// The most files the device holds.
pub const NSRV: usize = 32;

/// How many of them only the host's owner can make.
const KEPT: usize = 4;

/// The error string for making a file when there are [`NSRV`], or as many as the user may use.
pub const ERR_FULL: &str = "too many posted files";

/// The error string for a descriptor whose Chan has a name already.
pub const ERR_TWICE: &str = "posted under another name";

/// The error string for a write to a file that holds a Chan.
pub const ERR_POSTED: &str = "already posted";

/// The error string for an open of a file that holds no Chan yet.
pub const ERR_NOTPOSTED: &str = "nothing posted";

/// The error string for posting a file of this device.
pub const ERR_OWNFILE: &str = "cannot post a posted file";

/// The qid path of the device's root; the files' are above it.
const ROOT_PATH: u64 = 0;

/// The qid path the next file made takes.
static NEXT_PATH: AtomicU64 = AtomicU64::new(ROOT_PATH + 1);

/// The device of posted files.
pub struct Srv;

/// One file: the path of its qid, its name, whether it is only for mounts, and the Chan it
/// holds once one is posted.
struct Post {
    path: u64,
    name: Name,
    is_for_mounts: bool,
    owner: Owner,
    /// Who may do what with it, as whoever made it said.
    perm: u32,
    chan: Option<Arc<Chan>>,
}

impl Post {
    /// The file's qid.
    fn qid(&self) -> Qid {
        Qid { path: self.path, version: 0, ty: 0 }
    }
}

impl dev::Made for Post {
    fn name(&self) -> &Name {
        &self.name
    }

    fn owner(&self) -> Owner {
        self.owner
    }
}

static POSTS: IrqLock<[Option<Post>; NSRV]> = IrqLock::new("srv", [const { None }; NSRV]);

/// Run `f` with the file `chan` names, or fail when it is gone.  This holds
/// the table's lock.
fn with_post<R>(chan: &Chan, f: impl FnOnce(&mut Post) -> crate::Result<R>) -> crate::Result<R> {
    let path = chan.qid().path;
    POSTS.with(|posts| {
        f(posts.iter_mut().flatten().find(|post| post.path == path).ok_or(ERR_NOENT)?)
    })
}

/// The name of the file that holds `chan`, if there is one.
pub fn name_of(chan: &Chan) -> Option<Name> {
    POSTS.with(|posts| {
        let holds = |post: &&Post| post.chan.as_deref().is_some_and(|held| ptr::eq(held, chan));
        posts.iter().flatten().find(holds).map(|post| post.name)
    })
}

/// The descriptor `text` names in decimal, with space around it or not.
fn descriptor(text: &[u8]) -> crate::Result<u64> {
    let digits = text.trim_ascii();
    if !digits.iter().all(u8::is_ascii_digit) {
        return Err(ERR_BADARG);
    }
    core::str::from_utf8(digits).ok().and_then(|digits| digits.parse().ok()).ok_or(ERR_BADARG)
}

/// The qid of the device's root, the directory of the files.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

impl Dev for Srv {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        POSTS.with(|posts| {
            let found = posts.iter().flatten().find(|post| post.name.as_str().as_bytes() == elem);
            found.map(|post| post.qid().into()).ok_or(ERR_NOENT)
        })
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            let name = core::str::from_utf8(crate::devroot::last_component(chan.name()));
            return dev::record_of(dev::SRV, chan.qid(), name.map_err(|_| ERR_NOENT)?).encode(buf);
        }
        let name = with_post(chan, |post| Ok(post.name))?;
        dev::record_of(dev::SRV, chan.qid(), name.as_str()).encode(buf)
    }

    fn owner(&self, qid: Qid) -> Owner {
        POSTS.with(|posts| {
            let post = posts.iter().flatten().find(|post| post.path == qid.path);
            post.map_or(Owner::Host, |post| post.owner)
        })
    }

    /// Files are made in the directory.  What can be done with a file is what whoever made it
    /// allows, and once a Chan is posted no more than that was opened for.
    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        if qid.is_dir() {
            return Ok(0o777);
        }
        POSTS.with(|posts| {
            let post = posts.iter().flatten().find(|post| post.path == qid.path);
            let post = post.ok_or(ERR_NOENT)?;
            let kind = if post.is_for_mounts { ninep::DMMOUNT } else { 0 };
            Ok(kind
                | post.perm & post.chan.as_ref().map_or(0o777, |chan| chan.access_bits() * 0o111))
        })
    }

    /// Give the Chan the file holds, as [`Chan::check_access`] allows.  A
    /// create of a name that is taken comes here with [`OTRUNC`], and there is
    /// nothing to truncate, so it fails.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        let held = with_post(&chan, |post| {
            if mode & OTRUNC != 0 {
                return Err(ERR_EXISTS);
            }
            post.chan.clone().ok_or(ERR_NOTPOSTED)
        })?;
        held.check_access(mode)?;
        Ok(held)
    }

    fn is_made(&self, qid: Qid) -> bool {
        qid != root_qid()
    }

    /// Make a file that holds nothing, open to write.  [`DMMOUNT`](ninep::DMMOUNT) in the permissions
    /// has it be for mounts only, and a directory is refused.  The Chan comes first,
    /// since the file, once made, is there for others to use.  It takes a new number if another was
    /// made meanwhile, so the numbers of the files that there are say which is older.
    fn create(&self, dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
        let (mode, is_exclusive) = (mode & !OEXCL, mode & OEXCL != 0);
        if mode & !(OTRUNC | ORCLOSE) != OWRITE || perm & ninep::DMDIR != 0 {
            return Err(ERR_BADARG);
        }
        let is_for_mounts = perm & ninep::DMMOUNT != 0;
        let places = crate::proc::places(NSRV, KEPT);
        loop {
            let path = NEXT_PATH.fetch_add(1, Ordering::Relaxed);
            let post = Post {
                path,
                name: Name::new(name)?,
                is_for_mounts,
                owner: Owner::of_new(),
                perm: perm & 0o666,
                chan: None,
            };
            let chan = dir.child(Node::from(post.qid()), name)?;
            let replaced = POSTS.with(|posts| {
                if posts.iter().flatten().any(|other| other.path > path) {
                    return Ok(None);
                }
                dev::put_made(posts, places, post, ERR_FULL, is_exclusive).map(Some)
            })?;
            if let Some(replaced) = replaced {
                drop(replaced);
                return Ok(chan);
            }
        }
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if chan.mode().is_some_and(|mode| mode & ORCLOSE != 0) {
            let _ = self.remove(chan);
        }
        Ok(())
    }

    /// Read the directory, the only thing here that opens to read as itself.
    /// Each file is copied out in a hold of its own and its record made after.
    fn read(&self, _chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let file = |slot: usize| {
            POSTS.with(|posts| posts[slot].as_ref().map(|post| (post.qid(), post.name, 0)))
        };
        let children = (0..NSRV).filter_map(file);
        dev::read_records_with_len(dev::SRV, offset, buf, children)
    }

    /// Post the descriptor `buf` names, one of the running process's.  This
    /// keeps a reference of its own until after the hold, so that a post that
    /// is refused drops none in it.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let fd = descriptor(buf)?;
        let posted = crate::proc::current_fds().ok_or(ERR_BADFD)?.get(fd)?;
        if posted.dev() == dev::SRV && !posted.qid().is_dir() {
            return Err(ERR_OWNFILE);
        }
        let path = chan.qid().path;
        POSTS.with(|posts| {
            let holds = |post: &Post| post.chan.as_ref().is_some_and(|c| Arc::ptr_eq(c, &posted));
            let is_posted = posts.iter().flatten().any(holds);
            let post = posts.iter_mut().flatten().find(|post| post.path == path);
            let post = post.ok_or(ERR_NOENT)?;
            if post.chan.is_some() {
                return Err(ERR_POSTED);
            }
            if is_posted {
                return Err(ERR_TWICE);
            }
            if post.is_for_mounts {
                crate::devmnt::check_connection(&posted)?;
                posted.claim()?;
            }
            post.chan = Some(Arc::clone(&posted));
            Ok(buf.len())
        })
    }

    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        if chan.qid().is_dir() {
            return Err(ERR_UNSUPPORTED);
        }
        let path = chan.qid().path;
        let removed = POSTS
            .with(|posts| posts.iter_mut().find_map(|slot| slot.take_if(|post| post.path == path)));
        removed.map(drop).ok_or(ERR_NOENT)
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::format;
    use std::rc::Rc;
    use std::string::String;
    use std::sync::MutexGuard;
    use std::vec::Vec;

    use super::*;
    use crate::arch::preempt_after;
    use crate::chan::tests::{closes, masked_closes};
    use crate::dev::ERR_NOMEM;
    use crate::dev::ERR_PERM;
    use crate::fd::FdGroup;
    use crate::proc::{lock_for_test, run_for_test};
    use crate::syscall::{OEXEC, ORDWR, OREAD};
    use crate::testalloc::with_allocations;

    /// A process, running, with an empty descriptor group, and no file posted.
    fn setup() -> (MutexGuard<'static, ()>, Arc<FdGroup>) {
        let guard = lock_for_test();
        crate::proc::reset_for_test();
        clear();
        (guard, run_for_test("poster"))
    }

    /// Remove every posted file.
    fn clear() {
        let left = POSTS.with(|posts| posts.each_mut().map(Option::take));
        drop(left);
    }

    /// Put an open file of the counting device in the lowest free descriptor of
    /// `group`, which has the only reference to it.
    fn alloc_file(group: &FdGroup, mode: u64) -> usize {
        let qid = Qid { path: 1, version: 0, ty: 0 };
        let chan = Chan::new_open(dev::COUNTING, qid, b"/file", mode).expect("there is memory");
        group.alloc(&chan, false).expect("a free slot")
    }

    fn root() -> Arc<Chan> {
        Chan::new(dev::SRV, root_qid(), b"/srv").expect("there is memory")
    }

    fn make(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::create(&root(), name.as_bytes(), mode, 0o666)
    }

    fn walk(name: &str) -> crate::Result<Arc<Chan>> {
        dev::walk(&root(), name.as_bytes(), format!("/srv/{name}").as_bytes())
    }

    fn open(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(walk(name)?, mode)
    }

    fn remove(name: &str) -> crate::Result<()> {
        dev::remove(walk(name)?)
    }

    /// The names a read of the directory lists.
    fn listing() -> Vec<String> {
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let mut buf = [0u8; 8192];
        let n = dev::read(&dir, 0, &mut buf).expect("the directory reads");
        let (mut rest, mut names) = (&buf[..n], Vec::new());
        while !rest.is_empty() {
            let stat = ninep::Stat::decode(rest).expect("a record");
            assert_eq!(stat.qid, walk(stat.name).expect("it is there").qid());
            names.push(stat.name.into());
            rest = &rest[ninep::record_len(rest).expect("a size")..];
        }
        names
    }

    /// A posted Chan stays open when the descriptor, the file it was written to
    /// and the process are done with it.  An open gives that Chan, and after a
    /// remove those who have it keep it: it closes once, with the last.
    #[test]
    fn a_posted_chan_lives_until_the_last_is_done_with_it() {
        let (_guard, group) = setup();
        let (before, masked) = (closes(), masked_closes());
        let fd = alloc_file(&group, ORDWR);
        let post = make("x", OWRITE).expect("it is made");
        assert_eq!(dev::write(&post, 0, format!(" {fd}\n").as_bytes()), Ok(3));
        let held = Arc::as_ptr(&group.get(0).expect("it is open"));
        group.close(0).expect("it closes");
        drop(post);
        run_for_test("other");
        let (first, second) = (open("x", OREAD).expect("opens"), open("x", ORDWR).expect("opens"));
        assert_eq!([Arc::as_ptr(&first), Arc::as_ptr(&second)], [held; 2]);
        assert_eq!(first.mode(), Some(ORDWR));
        drop((first, second));
        assert_eq!(closes(), before);

        let last = open("x", OREAD).expect("it opens");
        remove("x").expect("it goes");
        assert_eq!((walk("x").err(), closes()), (Some(ERR_NOENT), before));
        drop(last);
        assert_eq!((closes(), masked_closes()), (before + 1, masked));
    }

    /// What the host's owner replaces is closed after the hold, once.
    #[test]
    fn a_replaced_post_closes_after_the_hold() {
        let (_guard, group) = setup();
        alloc_file(&group, OREAD);
        dev::write(&make("x", OWRITE).expect("it is made"), 0, b"0").expect("it posts");
        group.close(0).expect("it closes");
        let user = crate::proc::User::new(b"ann").expect("a name");
        POSTS.with(|posts| {
            let post = posts.iter_mut().flatten().next().expect("it is there");
            post.owner = Owner::Maker(crate::proc::Maker::for_test(user));
        });
        let (before, masked) = (closes(), masked_closes());
        make("x", OWRITE).expect("it takes the place");
        assert_eq!((closes(), masked_closes()), (before + 1, masked));
        assert_eq!(listing(), ["x"]);
    }

    /// A remove that has the last reference closes the Chan, and with interrupts
    /// on, though it takes it out of the table with them masked.
    #[test]
    fn a_removed_post_closes_after_the_hold() {
        let (_guard, group) = setup();
        let (before, masked) = (closes(), masked_closes());
        alloc_file(&group, OREAD);
        dev::write(&make("x", OWRITE).expect("it is made"), 0, b"0").expect("it posts");
        group.close(0).expect("it closes");
        assert_eq!(closes(), before);
        remove("x").expect("it goes");
        assert_eq!((closes(), masked_closes()), (before + 1, masked));
        assert_eq!(remove("x"), Err(ERR_NOENT));
        assert_eq!(dev::remove(root()), Err(ERR_UNSUPPORTED));
    }

    /// `ORCLOSE` on the create removes the file with the last reference to the
    /// Chan of the create, and not a later file of that name.
    #[test]
    fn remove_on_close_waits_for_the_creators_last_close() {
        let (_guard, group) = setup();
        let before = closes();
        alloc_file(&group, OREAD);
        let post = make("x", OWRITE | ORCLOSE).expect("it is made");
        dev::write(&post, 0, b"0").expect("it posts");
        group.close(0).expect("it closes");
        let second = Arc::clone(&post);
        drop(post);
        drop(open("x", OREAD).expect("it opens"));
        assert_eq!((listing(), closes()), (Vec::from(["x".into()]), before));
        drop(second);
        assert_eq!((listing(), closes()), (Vec::new(), before + 1));

        let old = make("x", OWRITE | ORCLOSE).expect("it is made");
        remove("x").expect("it goes");
        let new = make("x", OWRITE).expect("it is made again");
        assert_ne!(new.qid().path, old.qid().path);
        alloc_file(&group, OREAD);
        assert_eq!(dev::write(&old, 0, b"0"), Err(ERR_NOENT));
        assert_eq!(open("x", OREAD).err(), Some(ERR_NOTPOSTED));
        drop(old);
        assert_eq!(listing(), ["x"]);
    }

    /// Of two files the one that was there first has the lower number, wherever the making of the other
    /// lands.
    #[test]
    fn numbers_say_which_is_older() {
        let (_guard, _group) = setup();
        for after in 0.. {
            let was_first = Rc::new(Cell::new(false));
            let first = Rc::clone(&was_first);
            let other = move || {
                first.set(listing().iter().any(|name| name == "x"));
                make("y", OWRITE).expect("it is made");
            };
            let (made, cut) = preempt_after(after, other, || make("x", OWRITE));
            let x = made.expect("it is made").qid().path;
            let y = walk("y").expect("it is there").qid().path;
            assert_eq!(x < y, was_first.get(), "after {after}");
            remove("x").expect("it goes");
            remove("y").expect("it goes");
            if !cut {
                break;
            }
        }
    }

    /// An open gives no more than the posted Chan's mode allows, and none when
    /// nothing is posted.  An open that truncates, as a create of the name
    /// does, is told that the file exists.
    #[test]
    fn an_open_is_checked_against_the_posted_chan() {
        let (_guard, group) = setup();
        for (fd, mode, name) in [(0, OREAD, "r"), (1, OWRITE, "w"), (2, ORDWR, "rw")] {
            alloc_file(&group, mode);
            let post = make(name, OWRITE).expect("it is made");
            assert_eq!(open(name, OREAD).err(), Some(ERR_NOTPOSTED));
            dev::write(&post, 0, format!("{fd}").as_bytes()).expect("it posts");
            let allowed = |asked: u64| asked == mode || mode == ORDWR;
            for asked in [OREAD, OWRITE, ORDWR] {
                let want = (!allowed(asked)).then_some(ERR_PERM);
                assert_eq!(open(name, asked).err(), want);
            }
            assert_eq!(open(name, OEXEC).err(), Some(ERR_PERM));
            let refused = if mode == OWRITE { ERR_PERM } else { ERR_BADARG };
            assert_eq!(open(name, OREAD | ORCLOSE).err(), Some(refused));
            let refused = if mode == OREAD { ERR_PERM } else { ERR_EXISTS };
            assert_eq!(open(name, OWRITE | OTRUNC).err(), Some(refused));
        }
        assert_eq!(listing(), ["r", "w", "rw"]);
        let walked = walk("r").expect("it is there");
        remove("r").expect("it goes");
        for mode in [OREAD, OWRITE | OTRUNC] {
            assert_eq!(dev::open(Arc::clone(&walked), mode).err(), Some(ERR_NOENT));
        }
    }

    /// The directory reads in pieces, a whole record at a time and each once,
    /// past the free slots between them.
    #[test]
    fn the_directory_reads_in_pieces() {
        let (_guard, _group) = setup();
        for name in ["a", "gone", "b", "c"] {
            make(name, OWRITE).expect("it is made");
        }
        remove("gone").expect("it goes");
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let mut buf = [0u8; 80];
        for want in ["a", "b", "c"] {
            let n = dir.read_next(&mut buf).expect("it reads");
            let stat = ninep::Stat::decode(&buf[..n]).expect("one record");
            assert_eq!((stat.name, stat.qid), (want, walk(want).expect("it is there").qid()));
        }
        assert_eq!(dir.read_next(&mut buf), Ok(0));
        assert_eq!(dir.read_at(0, &mut [0u8; 8]), Err(ninep::ERR_SHORT));
    }

    /// A write that names no descriptor posts nothing, and one after a post
    /// changes nothing.  The offset of a write says nothing.  A file of the device is not posted, its directory is.
    #[test]
    fn a_refused_write_posts_nothing() {
        let (_guard, group) = setup();
        alloc_file(&group, OREAD);
        let post = make("x", OWRITE | ORCLOSE).expect("it is made");
        assert_eq!(group.alloc(&post, false), Ok(1));
        for (text, err) in [
            (&b""[..], ERR_BADARG),
            (b" ", ERR_BADARG),
            (b"x", ERR_BADARG),
            (b"+0", ERR_BADARG),
            (b"-1", ERR_BADARG),
            (b"0 0", ERR_BADARG),
            (b"\xff", ERR_BADARG),
            (b"99999999999999999999999", ERR_BADARG),
            (b"2", ERR_BADFD),
            (b"64", ERR_BADFD),
            (b"18446744073709551615", ERR_BADFD),
            (b"1", ERR_OWNFILE),
        ] {
            assert_eq!(dev::write(&post, 0, text), Err(err));
            assert_eq!(open("x", OREAD).err(), Some(ERR_NOTPOSTED));
        }
        assert_eq!(dev::write(&post, 7, b"0"), Ok(1));
        alloc_file(&group, OREAD);
        assert_eq!(dev::write(&post, 0, b"2"), Err(ERR_POSTED));
        let held = group.get(0).expect("it is open");
        assert!(Arc::ptr_eq(&open("x", OREAD).expect("it opens"), &held));

        let dir = dev::open(root(), OREAD).expect("the directory opens");
        assert_eq!(group.alloc(&dir, false), Ok(3));
        let other = make("dir", OWRITE).expect("it is made");
        dev::write(&other, 0, b"3").expect("it posts");
        assert!(Arc::ptr_eq(&open("dir", OREAD).expect("it opens"), &dir));
    }

    /// A post for mounts is for no process to read or write, by the descriptor that was posted
    /// too, and its record says what it is.  A file that could not be mounted, or that is being
    /// read, is refused and stays as it was, and so does one whose post fails, or that is posted in the
    /// usual way.
    #[test]
    fn a_post_for_mounts_is_the_kernels() {
        let (_guard, group) = setup();
        let conn = crate::devmnt::tests::connection();
        assert_eq!(group.alloc(&conn, false), Ok(0));
        alloc_file(&group, ORDWR);
        let make =
            |name: &str| dev::create(&root(), name.as_bytes(), OWRITE, ninep::DMMOUNT | 0o600);
        let mode = |name: &str| {
            let mut buf = [0; 256];
            let len = dev::stat(&walk(name).unwrap(), &mut buf).unwrap();
            ninep::Stat::decode(&buf[..len]).unwrap().mode
        };
        let is_free = |fd: u64| group.get(fd).unwrap().for_process(|| Ok(())) == Ok(());

        let post = make("m").expect("it is made");
        assert_eq!(mode("m"), ninep::DMMOUNT | 0o600);
        assert_eq!(dev::write(&post, 0, b"1"), Err(crate::devmnt::ERR_BADCONN));
        assert!(is_free(1));
        let refused = conn.for_process(|| Ok(dev::write(&post, 0, b"0")));
        assert_eq!(refused, Ok(Err(crate::chan::ERR_INUSE)));
        assert!(is_free(0));
        assert_eq!(open("m", ORDWR).err(), Some(ERR_NOTPOSTED));

        let usual = super::tests::make("usual", OWRITE).expect("it is made");
        let plain = crate::devmnt::tests::connection();
        let fd = group.alloc(&plain, false).expect("a free slot");
        dev::write(&usual, 0, format!("{fd}").as_bytes()).expect("it posts");
        assert!(is_free(fd as u64) && mode("usual") & ninep::DMMOUNT == 0);

        dev::write(&post, 0, b"0").expect("it posts");
        assert_eq!(mode("m"), ninep::DMMOUNT | 0o600);
        let twice = super::tests::make("twice", OWRITE).expect("it is made");
        assert_eq!(dev::write(&twice, 0, b"0"), Err(ERR_TWICE));
        assert_eq!(open("twice", ORDWR).err(), Some(ERR_NOTPOSTED));
        for chan in [open("m", ORDWR), group.get(0)] {
            let transfer = chan.unwrap().for_process(|| Ok(()));
            assert_eq!(transfer, Err(crate::chan::ERR_CLAIMED));
        }

        let other = crate::devmnt::tests::connection();
        let fd = group.alloc(&other, false).expect("a free slot");
        let text = format!("{fd}");
        assert_eq!(dev::write(&post, 0, text.as_bytes()), Err(ERR_POSTED));
        let removed = make("gone").expect("it is made");
        remove("gone").expect("it is there");
        assert_eq!(dev::write(&removed, 0, text.as_bytes()), Err(ERR_NOENT));
        assert!(is_free(fd as u64), "a refused post has taken a connection");
        let mounted = crate::devmnt::attach(&open("m", ORDWR).unwrap(), "");
        assert!(mounted.is_ok());
    }

    /// A create that is refused makes nothing: a name too long, empty, not text
    /// or taken, a mode or permission the device does not serve, no memory,
    /// and a full table, which has room again after a remove.
    #[test]
    fn a_refused_create_makes_nothing() {
        let (_guard, _group) = setup();
        let refused = |name: &[u8], mode, perm, err| {
            let before = listing();
            assert_eq!(dev::create(&root(), name, mode, perm).err(), Some(err));
            assert_eq!(listing(), before);
        };
        make("x", OWRITE | OTRUNC).expect("it is made");
        refused(b"x", OWRITE, 0, ERR_EXISTS);
        refused(&[b'n'; dev::NAME_MAX + 1], OWRITE, 0, dev::ERR_LONGNAME);
        refused(b"", OWRITE, 0, dev::ERR_BADPATH);
        refused(b"\xff", OWRITE, 0, dev::ERR_BADPATH);
        for mode in [OREAD, ORDWR, OEXEC, OWRITE | 128] {
            refused(b"y", mode, 0, ERR_BADARG);
        }
        refused(b"y", OWRITE, ninep::DMDIR, ERR_BADARG);
        let dir = root();
        let made = with_allocations(0, || dev::create(&dir, b"y", OWRITE, 0));
        assert_eq!((made.err(), listing()), (Some(ERR_NOMEM), Vec::from(["x".into()])));
        for n in 1..NSRV {
            make(&format!("p{n}"), OWRITE).expect("it is made");
        }
        refused(b"y", OWRITE, 0, ERR_FULL);
        remove("p7").expect("it goes");
        make("y", OWRITE).expect("there is room again");
        assert_eq!(listing().len(), NSRV);
        clear();
    }

    /// Of two writes that post at once one takes, wherever the second cuts in,
    /// and the file holds that one's Chan.  The refused one's Chan, whose
    /// descriptor closes meanwhile, closes with interrupts on.
    #[test]
    fn two_writes_post_one_chan() {
        let (_guard, group) = setup();
        let mut first_lost = false;
        for after in 0.. {
            let (before, masked) = (closes(), masked_closes());
            alloc_file(&group, OREAD);
            alloc_file(&group, OREAD);
            let post = make("x", OWRITE).expect("it is made");
            let second = Rc::new(Cell::new(None));
            let (sink, shared, fds) = (Rc::clone(&second), Arc::clone(&post), Arc::clone(&group));
            let other = move || {
                sink.set(Some(dev::write(&shared, 0, b"1")));
                fds.close(0).expect("it closes");
                fds.close(1).expect("it closes");
            };
            let (first, cut) = preempt_after(after, other, || dev::write(&post, 0, b"0"));
            let second = second.take().expect("the second wrote");
            assert_eq!([first, second].iter().filter(|wrote| wrote.is_ok()).count(), 1);
            first_lost |= first == Err(ERR_POSTED);
            assert_eq!((closes(), masked_closes()), (before + 1, masked));
            remove("x").expect("it goes");
            assert_eq!((closes(), masked_closes()), (before + 2, masked));
            if !cut {
                break;
            }
        }
        assert!(first_lost, "the second did not cut in before the post");
    }

    /// Two creates of a name make one file, wherever the second cuts in.
    #[test]
    fn two_creates_of_a_name_make_one_file() {
        let (_guard, _group) = setup();
        for after in 0.. {
            let second = Rc::new(Cell::new(None));
            let sink = Rc::clone(&second);
            let other = move || sink.set(Some(make("x", OWRITE).err()));
            let (first, cut) = preempt_after(after, other, || make("x", OWRITE).err());
            let made = [first, second.take().expect("the second ran")];
            assert!(made == [None, Some(ERR_EXISTS)] || made == [Some(ERR_EXISTS), None]);
            assert_eq!(listing(), ["x"]);
            remove("x").expect("it goes");
            if !cut {
                break;
            }
        }
    }

    /// A remove that cuts into an open anywhere leaves an open file or an
    /// error, and the Chan closes once, with interrupts on.
    #[test]
    fn an_open_cut_by_a_remove_holds_the_file_or_fails() {
        let (_guard, group) = setup();
        let (mut held, mut lost) = (false, false);
        for (after, mode) in (0..).flat_map(|after| [(after, OREAD), (after, OWRITE)]) {
            let (before, masked) = (closes(), masked_closes());
            alloc_file(&group, OREAD);
            dev::write(&make("x", OWRITE).expect("it is made"), 0, b"0").expect("it posts");
            group.close(0).expect("it closes");
            let gone = walk("x").expect("it is there");
            let other = move || dev::remove(gone).expect("it goes");
            let (opened, cut) = preempt_after(after, other, || open("x", mode));
            match opened {
                Ok(opened) => {
                    held |= cut;
                    assert_eq!((mode, closes()), (OREAD, before));
                    drop(opened);
                }
                Err(err) => {
                    lost |= err == ERR_NOENT;
                    assert!(err == ERR_NOENT || mode == OWRITE && err == ERR_PERM);
                }
            }
            assert_eq!((closes(), masked_closes()), (before + 1, masked));
            if !cut && mode == OWRITE {
                break;
            }
        }
        assert!(held && lost, "the remove did not cut in everywhere");
    }
}
