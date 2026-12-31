//! The mount device against a scripted connection, whose other end is a
//! [`Server`] in the test itself: a write to it is one request, which the server
//! answers there and then, and a read takes what it has answered.

use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::format;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
use std::string::String;
use std::sync::MutexGuard;
use std::vec;

use super::*;
use crate::arch::preempt_after;
use crate::chan::QTDIR;
use crate::mach::mach;
use crate::proc::{
    Pid, State as ProcState, is_over_for_test, kproc, lock_for_test, reset_for_test, with_table,
};
use crate::syscall::{ORDWR, OREAD, OWRITE};
use crate::testalloc::{aside, unlimited, with_allocations, without_allocation};
use ninep::Stat;
use ninep::msg::Qids;

mod interrupt;

/// What a script does with a request: `None` leaves it to the server.
type Script9p = Box<dyn FnMut(u16, &T) -> Option<Vec<u8>>>;

/// A file the server has a fid for: its qid, whether the fid is open, and where
/// the last read of it ended.
struct Fid {
    qid: Qid,
    open: bool,
    end: u64,
}

/// A strict 9P server.  Its directories hold the directories `d0`, `d1` and so
/// on and the files `f0`, `f1` and so on, whose qid paths are the numbers, and
/// list the files [`listed`] gives.  The file `fN` holds N bytes, and each write
/// is taken whole.  What the client must not do goes into `faults`.
pub(crate) struct Server {
    pub(crate) sent: Vec<Vec<u8>>,
    fids: BTreeMap<u32, Fid>,
    pub(crate) faults: Vec<String>,
    unanswered: BTreeSet<u16>,
    replies: VecDeque<u8>,
    held: Option<Vec<Vec<u8>>>,
    stalled: Option<Vec<Vec<u8>>>,
    stalls_after: Option<usize>,
    interruptions: usize,
    flushes: Option<Vec<(u16, u16)>>,
    flushed: BTreeSet<u16>,
    pub(crate) script: Option<Script9p>,
    idle: VecDeque<Box<dyn FnOnce()>>,
    pub(crate) msize: u32,
    iounit: u32,
    piece: usize,
    pub(crate) hung_up: bool,
    is_jammed: bool,
    pub(crate) closes: usize,
}

std::thread_local! {
    static SERVERS: RefCell<BTreeMap<u64, Server>> = const { RefCell::new(BTreeMap::new()) };
}

/// Run `f` with the server at the other end of `conn`.
pub(crate) fn server<R>(conn: &Chan, f: impl FnOnce(&mut Server) -> R) -> R {
    let path = conn.qid().path;
    unlimited(|| SERVERS.with(|servers| f(servers.borrow_mut().get_mut(&path).expect("a server"))))
}

/// Whether the server `conn` goes to is this test's.  What a failed test left in
/// the process table drops in a later one.
fn is_known(conn: &Chan) -> bool {
    let path = conn.qid().path;
    SERVERS.try_with(|servers| servers.borrow().contains_key(&path)).unwrap_or(false)
}

/// The qid path of a pipe with no server: the numbers of the connections do not
/// go this far.
const NO_SERVER: u64 = u64::MAX;

/// A connection to a new server.
pub(crate) fn connection() -> Arc<Chan> {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    let path = NEXT.fetch_add(1, Ordering::Relaxed).into();
    SERVERS.with(|servers| {
        let server = Server {
            sent: Vec::new(),
            fids: BTreeMap::new(),
            faults: Vec::new(),
            unanswered: BTreeSet::new(),
            replies: VecDeque::new(),
            held: None,
            stalled: None,
            stalls_after: None,
            interruptions: 0,
            flushes: None,
            flushed: BTreeSet::new(),
            script: None,
            idle: VecDeque::new(),
            msize: MSIZE,
            iounit: 0,
            piece: usize::MAX,
            hung_up: false,
            is_jammed: false,
            closes: 0,
        };
        servers.borrow_mut().insert(path, server);
    });
    Chan::new_open(dev::SCRIPT, Qid { path, version: 0, ty: 0 }, b"conn", ORDWR).expect("memory")
}

/// The qid of the root of every tree.
const ROOT: Qid = Qid { path: 1000, version: 0, ty: QTDIR };

/// The number of the file that does not open and cannot be removed.
pub(crate) const SEALED: u64 = 999;

/// What the server says when it has no such file, longer than an error string.
pub(crate) const NO_FILE: &str = "there is no such file on this server, however long you look for it, \
     and nobody whom you may ask knows where else it can be found now, \u{e9}";

/// What the server says when a file cannot be used.
pub(crate) const REFUSED: &str = "out of memory";

/// The names a directory lists.
pub(crate) fn listed(path: u64) -> [String; 5] {
    ["a", "b", "c", "d", "e"].map(|name| format!("{name}{path}"))
}

/// The record of the file `name` in the directory listing or a stat.
fn record(qid: Qid, name: &str) -> Vec<u8> {
    let mut buf = vec![0; 2 * dev::RECORD_MAX];
    let n = dev::record_of(3, qid, name).encode(&mut buf).expect("a record");
    buf.truncate(n);
    buf
}

/// The first `n` bytes every file starts with.
fn contents(n: u64) -> Vec<u8> {
    (0..n).map(|i| (i % 251) as u8).collect()
}

fn named(elem: &str) -> Option<Qid> {
    let (kind, number) = elem.split_at_checked(1)?;
    let ty = [("d", QTDIR), ("f", 0)].into_iter().find(|(name, _)| *name == kind)?.1;
    Some(Qid { path: number.parse().ok()?, version: 0, ty })
}

/// The bytes of the reply `reply`.
pub(crate) fn encoded(tag: u16, reply: &R) -> Vec<u8> {
    let mut buf = vec![0; 2 * MSIZE as usize];
    let n = reply.encode(tag, &mut buf).expect("a reply");
    buf.truncate(n);
    buf
}

impl Server {
    /// Note what the client did wrong unless `ok`.
    fn check(&mut self, ok: bool, what: &str, request: &T) {
        if !ok {
            self.faults.push(format!("{what}: {request:?}"));
        }
    }

    /// Take a request and queue the answer.
    fn take(&mut self, message: &[u8]) {
        let (tag, request) = T::decode(message).expect("a request");
        let whole = message_len(message) == Ok(message.len());
        self.check(whole && message.len() <= self.msize as usize, "size", &request);
        let is_version = matches!(request, T::Version { .. });
        self.check(is_version == (tag == NOTAG), "tag", &request);
        if is_version {
            self.fids.clear();
            self.unanswered.clear();
        }
        let is_new = self.unanswered.insert(tag) && !self.flushed.contains(&tag);
        self.check(is_new, "tag in use", &request);
        self.sent.push(message.to_vec());
        if let T::Flush { oldtag } = request {
            let is_first = self.flushed.insert(oldtag);
            self.check(is_first, "flushed twice", &request);
            match &mut self.flushes {
                Some(flushes) => flushes.push((tag, oldtag)),
                None => self.answer_flush(tag, oldtag),
            }
            return;
        }
        if let Some(left) = &mut self.stalls_after {
            if *left == 0 {
                self.stalled.get_or_insert_default();
            }
            *left = left.saturating_sub(1);
        }
        if let Some(stalled) = &mut self.stalled
            && !matches!(request, T::Clunk { .. })
        {
            stalled.push(message.to_vec());
            return;
        }
        self.carry_out(tag, &request);
    }

    /// Forget the request `oldtag`, if it is stalled, and answer its flush.
    fn answer_flush(&mut self, tag: u16, oldtag: u16) {
        if let Some(stalled) = &mut self.stalled {
            stalled.retain(|message| message[5..7] != oldtag.to_le_bytes());
        }
        self.flushed.remove(&oldtag);
        self.unanswered.remove(&oldtag);
        self.reply(&encoded(tag, &R::Flush));
    }

    /// Do what was asked meanwhile, and stall no more.
    fn resume(&mut self) {
        for message in self.stalled.take().into_iter().flatten() {
            let (tag, request) = T::decode(&message).expect("a request");
            self.carry_out(tag, &request);
        }
    }

    /// Do what `request` asks and answer it.
    fn carry_out(&mut self, tag: u16, request: &T) {
        let normal = self.answer(tag, request);
        let mut script = self.script.take();
        let scripted = script.as_mut().and_then(|script| script(tag, request));
        self.script = script;
        let reply = scripted.unwrap_or(normal);
        match &mut self.held {
            Some(held) => held.push(reply),
            None => self.reply(&reply),
        }
    }

    /// Queue `reply` for the client.
    fn reply(&mut self, reply: &[u8]) {
        if let Some(tag) = reply.get(5..7) {
            self.unanswered.remove(&u16::from_le_bytes([tag[0], tag[1]]));
        }
        self.replies.extend(reply);
    }

    /// Queue the held replies in the order `order` gives.
    fn release(&mut self, order: &[usize]) {
        let held = self.held.take().expect("replies are held");
        for &at in order {
            self.reply(&held[at]);
        }
    }

    /// Do what `request` asks and give the reply.
    fn answer(&mut self, tag: u16, request: &T) -> Vec<u8> {
        let refused = |name| encoded(tag, &R::Error { name });
        let on = match *request {
            T::Walk { fid, .. }
            | T::Open { fid, .. }
            | T::Create { fid, .. }
            | T::Read { fid, .. }
            | T::Write { fid, .. }
            | T::Clunk { fid }
            | T::Remove { fid }
            | T::Stat { fid }
            | T::Wstat { fid, .. } => Some(fid),
            _ => None,
        };
        let mut qid = ROOT;
        if let Some(fid) = on {
            let Some(known) = self.fids.get(&fid) else {
                self.check(false, "unknown fid", request);
                return refused("unknown fid");
            };
            qid = known.qid;
            let moves = matches!(request, T::Read { .. } | T::Write { .. });
            let ready = known.open == moves
                || matches!(
                    request,
                    T::Clunk { .. } | T::Remove { .. } | T::Stat { .. } | T::Wstat { .. }
                );
            self.check(ready, "fid open or not", request);
        }
        let reply = match *request {
            T::Version { msize, version } => R::Version { msize: msize.min(self.msize), version },
            T::Attach { fid, aname, .. } => {
                let qid = if aname.is_empty() { Some(ROOT) } else { named(aname) };
                let Some(qid) = qid else {
                    return refused(NO_FILE);
                };
                self.new_fid(fid, qid, request);
                R::Attach { qid }
            }
            T::Walk { newfid, names, .. } => {
                let Some(qids) =
                    names.as_slice().iter().map(|name| named(name)).collect::<Option<Vec<_>>>()
                else {
                    return refused(NO_FILE);
                };
                self.new_fid(newfid, qids.last().copied().unwrap_or(qid), request);
                R::Walk { qids: Qids::new(&qids).expect("few names") }
            }
            T::Open { .. } if qid.path == SEALED => return refused(REFUSED),
            T::Open { fid, .. } => {
                self.fids.get_mut(&fid).expect("it is known").open = true;
                R::Open { qid, iounit: self.iounit }
            }
            T::Create { name: "bad", .. } => return refused(REFUSED),
            T::Create { fid, perm, .. } => {
                let ty = if perm & ninep::DMDIR != 0 { QTDIR } else { 0 };
                let made = Qid { path: 100, version: 0, ty };
                self.fids.insert(fid, Fid { qid: made, open: true, end: 0 });
                R::Create { qid: made, iounit: self.iounit }
            }
            T::Read { fid, offset, count } if qid.is_dir() => {
                let names = listed(qid.path);
                let records = names.iter().map(|name| record(Qid { ty: 0, ..qid }, name));
                let file = self.fids.get_mut(&fid).expect("it is known");
                if offset != 0 && offset != file.end {
                    self.check(false, "place in directory", request);
                    return refused("bad offset in directory read");
                }
                let (mut at, mut data) = (0, Vec::new());
                for record in records {
                    if at >= offset {
                        if data.len() + record.len() > count as usize {
                            break;
                        }
                        data.extend(&record);
                    }
                    at += record.len() as u64;
                }
                file.end = offset + data.len() as u64;
                return encoded(tag, &R::Read { data: &data });
            }
            T::Read { offset, count, .. } => {
                let all = contents(qid.path);
                let from = all.len().min(offset as usize);
                let to = all.len().min(from + count as usize);
                return encoded(tag, &R::Read { data: &all[from..to] });
            }
            T::Write { data, .. } => R::Write { count: data.len() as u32 },
            T::Clunk { fid } | T::Remove { fid } => {
                self.fids.remove(&fid);
                match request {
                    T::Clunk { .. } => R::Clunk,
                    _ if qid.path == SEALED => return refused(REFUSED),
                    _ => R::Remove,
                }
            }
            T::Stat { .. } => {
                let name = format!("n{}", qid.path);
                let names =
                    Stat { name: &name, uid: "r9", gid: "r9", muid: "r9", ..Stat::unchanged() };
                let stat = Stat {
                    ty: b'e'.into(),
                    dev: 0,
                    qid,
                    mode: 0o600,
                    atime: 0,
                    mtime: 0,
                    length: 0,
                    ..names
                };
                return encoded(tag, &R::Stat { stat });
            }
            T::Wstat { .. } => R::Wstat,
            T::Auth { .. } | T::Flush { .. } => {
                self.check(false, "not a request of the kernel's", request);
                return refused("no");
            }
        };
        encoded(tag, &reply)
    }

    /// Remember a fid, which must be new.
    fn new_fid(&mut self, fid: u32, qid: Qid, request: &T) {
        let old = self.fids.insert(fid, Fid { qid, open: false, end: 0 });
        self.check(old.is_none(), "fid in use", request);
    }

    /// The number of fids the client has not clunked.
    pub(crate) fn live(&self) -> usize {
        self.fids.len()
    }

    /// The requests the client sent, as text.
    pub(crate) fn requests(&self) -> Vec<String> {
        self.sent.iter().map(|sent| format!("{:?}", T::decode(sent).expect("a request"))).collect()
    }

    /// Fail unless the client kept to the protocol, clunked every fid once and
    /// let go of the connection once.
    fn assert_done(&self) {
        assert_eq!(self.faults, Vec::<String>::new());
        assert_eq!((self.live(), self.closes), (0, 1), "fids left, closes");
    }
}

/// The connections to the servers.
pub struct Script;

impl Script {
    /// What the server has answered.  When that is nothing, an interruptible wait of
    /// a process that must wake fails, and otherwise the next of `idle`
    /// runs, as another process or the server would, and with none the test
    /// fails, since the reader would wait for good.
    fn next_bytes(&self, chan: &Chan, buf: &mut [u8], wait: Wait) -> crate::Result<usize> {
        assert!(crate::arch::islo());
        loop {
            let take = |server: &mut Server| {
                if server.replies.is_empty() {
                    return server.hung_up.then_some(0);
                }
                let n = buf.len().min(server.piece).min(server.replies.len());
                buf.iter_mut().zip(server.replies.drain(..n)).for_each(|(to, from)| *to = from);
                Some(n)
            };
            if let Some(n) = aside(|| server(chan, take)) {
                return Ok(n);
            }
            if is_over_for_test(wait) {
                server(chan, |server| server.interruptions += 1);
                assert!(server(chan, |server| server.interruptions) < 100, "it reads on");
                return Err(ERR_INTERRUPTED);
            }
            self.idle(chan);
        }
    }

    /// Let the next of `idle` run.
    fn idle(&self, chan: &Chan) {
        let idle = server(chan, |server| server.idle.pop_front());
        unlimited(idle.expect("a wait that nothing will end"));
    }
}

impl Dev for Script {
    fn owner(&self, _qid: Qid) -> dev::Owner {
        dev::Owner::Server
    }

    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        Ok(if qid.is_dir() { 0o555 } else { 0o666 })
    }

    fn read(&self, chan: &Chan, _offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        self.next_bytes(chan, buf, Wait::Interruptible)
    }

    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        assert!(crate::arch::islo());
        if !is_known(chan) {
            return Err("the test is over");
        }
        let take = |server: &mut Server| {
            if server.hung_up {
                return Err("write on closed pipe");
            }
            server.take(buf);
            Ok(buf.len())
        };
        aside(|| server(chan, take))
    }

    fn connection(&self) -> Option<&dyn Connection> {
        Some(self)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if is_known(chan) {
            server(chan, |server| server.closes += 1);
        }
        Ok(())
    }
}

impl Connection for Script {
    fn receive(&self, chan: &Chan, buf: &mut [u8], wait: Wait) -> crate::Result<usize> {
        self.next_bytes(chan, buf, wait)
    }

    fn send(&self, chan: &Chan, message: &[u8], wait: Wait) -> crate::Result<()> {
        while is_known(chan) && server(chan, |server| server.is_jammed) {
            if is_over_for_test(wait) {
                return Err(ERR_INTERRUPTED);
            }
            self.idle(chan);
        }
        self.write(chan, 0, message).map(|_| ())
    }

    fn offer_spare(&self, chan: &Chan, message: &[u8]) -> crate::Result<bool> {
        self.write(chan, 0, message).map(|_| true)
    }

    fn hang_up(&self, chan: &Chan) {
        if is_known(chan) {
            server(chan, |server| server.hung_up = true);
        }
    }
}

/// The number of sessions there are.
pub(crate) fn sessions() -> usize {
    SESSIONS.with(|table| table.iter().flatten().count())
}

/// Check that nothing is left of the session on the connection `conn`, which
/// must be the last reference.
pub(crate) fn assert_over(conn: Arc<Chan>) {
    let path = conn.qid().path;
    drop(conn);
    assert_eq!(sessions(), 0);
    SERVERS.with(|servers| servers.borrow()[&path].assert_done());
}

/// Have the server do `n` more requests and answer nothing but flushes and clunks
/// from then on, and `pid` be killed when it waits for an answer.
pub(crate) fn kill_in_request(conn: &Chan, n: usize, pid: Pid) {
    stall_in_request(conn, n, move || crate::proc::kill_for_test(pid));
}

/// Have the server answer `n` more requests and then none, and have `f` run when the
/// process that reads the connection next finds nothing there.
pub(crate) fn stall_in_request(conn: &Chan, n: usize, f: impl FnOnce() + 'static) {
    server(conn, |server| {
        server.stalls_after = Some(n);
        server.idle.push_back(Box::new(f));
    });
}

/// Have the server take no request until [`resume`], and have `f` run when a process
/// next waits to send it one.
pub(crate) fn jam(conn: &Chan, f: impl FnOnce() + 'static) {
    server(conn, |server| {
        server.is_jammed = true;
        server.idle.push_back(Box::new(f));
    });
}

/// Have the server take and answer what it has not, and all that follows.
pub(crate) fn resume(conn: &Chan) {
    server(conn, |server| {
        server.stalls_after = None;
        server.is_jammed = false;
        server.resume();
    });
}

/// Whether the process that [`kill_in_request`] was to kill has been.
pub(crate) fn has_killed(conn: &Chan) -> bool {
    server(conn, |server| server.idle.is_empty())
}

const A: Pid = 1;
const B: Pid = 2;
const C: Pid = 3;

/// A fresh process table with three processes, of which [`A`] runs.
fn fresh() {
    reset_for_test();
    for (name, pid) in [("a", A), ("b", B), ("c", C)] {
        assert_eq!(kproc(name, |_| {}, 0), pid);
    }
    run(A);
}

fn setup() -> MutexGuard<'static, ()> {
    let guard = lock_for_test();
    fresh();
    guard
}

fn run(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("the process has a slot");
        table.procs[idx].state = ProcState::Running;
    });
    mach().current.store(pid, Ordering::Relaxed);
}

fn state_of(pid: Pid) -> ProcState {
    with_table(|table| table.procs[table.slot_of(pid).expect("a slot")].state)
}

/// What a process that has switched out unwinds with.
struct SwitchedOut;

/// Run `f` as `pid`, in the middle of what `back` does, and give what it returned,
/// or `None` when it went to sleep: it is unwound there, and what it waits for is
/// asked for again to go on.
fn as_process<R: 'static>(pid: Pid, back: Pid, f: impl FnOnce() -> R) -> Option<R> {
    run(pid);
    let result = Cell::new(None);
    let switched_out = || resume_unwind(Box::new(SwitchedOut));
    let unwound = catch_unwind(AssertUnwindSafe(|| {
        preempt_after(usize::MAX, switched_out, || result.set(Some(f())))
    }));
    if let Err(payload) = unwound
        && !payload.is::<SwitchedOut>()
    {
        resume_unwind(payload);
    }
    crate::arch::splx(crate::arch::IntrStatus::Enabled);
    mach().current.store(back, Ordering::Relaxed);
    result.take()
}

/// The root of a new mount of `conn`.
fn mount(conn: &Arc<Chan>) -> Arc<Chan> {
    attach(conn, "").expect("it mounts")
}

fn walk(dir: &Chan, elem: &str) -> crate::Result<Arc<Chan>> {
    dev::walk(dir, elem.as_bytes(), elem.as_bytes())
}

fn open(dir: &Chan, elem: &str, mode: u64) -> crate::Result<Arc<Chan>> {
    dev::open(walk(dir, elem)?, mode)
}

fn name_of(chan: &Chan) -> crate::Result<String> {
    let mut buf = [0u8; dev::RECORD_MAX];
    let n = dev::stat(chan, &mut buf)?;
    Ok(ninep::Stat::decode(&buf[..n]).expect("a record").name.into())
}

/// The error string of the running process.
fn error_text() -> String {
    String::from_utf8(crate::proc::current_errstr().as_bytes().to_vec()).expect("text")
}

/// The session `chan` is in and its fid.
fn session_of(chan: &Chan) -> (Arc<Session>, u32) {
    let mounted = Mounted::of(chan).expect("a mounted file");
    (Arc::clone(&mounted.session), mounted.file.fid)
}

/// Answer the requests `is_wanted` picks with `reply`, and leave the rest to the
/// server.
fn answer_with(
    conn: &Chan,
    is_wanted: impl Fn(&T) -> bool + 'static,
    mut reply: impl FnMut(u16) -> Vec<u8> + 'static,
) {
    let script = move |tag, request: &T| is_wanted(request).then(|| reply(tag));
    server(conn, |server| server.script = Some(Box::new(script)));
}

/// A mount sends the version and then an attach with the name asked for, and the
/// root's clunk goes out before the connection closes.
#[test]
fn a_mount_exchanges_versions_and_attaches() {
    let _guard = setup();
    let conn = connection();
    let root = attach(&conn, "d7").expect("it mounts");
    assert_eq!((root.qid(), root.mode()), (Qid { path: 7, ..ROOT }, None));
    assert_eq!(sessions(), 1);
    drop(root);
    let want = [
        T::Version { msize: 8192, version: "9P2000" },
        T::Attach { fid: 0, afid: NOFID, uname: "r9", aname: "d7" },
        T::Clunk { fid: 0 },
    ];
    server(&conn, |server| {
        let sent: Vec<_> = server.sent.iter().map(|sent| T::decode(sent).expect("sent")).collect();
        assert_eq!(sent.iter().map(|sent| sent.1).collect::<Vec<_>>(), want);
        assert_eq!(sent[0].0, NOTAG);
    });
    assert_over(conn);
}

/// Each mount of a connection is the user's who makes it, also when another did the first, and stays
/// so.
#[test]
fn a_mount_says_whose_it_is() {
    let _guard = setup();
    let conn = connection();
    let mut roots = Vec::from([mount(&conn)]);
    for name in ["ann", "none"] {
        let user = crate::proc::User::new(name.as_bytes()).expect("a name");
        assert!(check_change(&roots[0]).is_ok() == (name == "ann"));
        crate::proc::become_user(user).expect("it may");
        roots.push(mount(&conn));
    }
    let files = [0, 1, 2].map(|at| open(&roots[at], "f1", OREAD).expect("it opens"));
    let may_change = files.each_ref().map(|file| check_change(file).is_ok());
    assert_eq!(may_change, [false, false, true]);
    assert_eq!((check_change(&files[0]), check_change(&conn)), (Err(dev::ERR_PERM), Ok(())));
    drop(files);
    let names = server(&conn, |server| {
        let name = |sent: &Vec<u8>| match T::decode(sent).expect("sent").1 {
            T::Attach { uname, .. } => Some(uname.to_string()),
            _ => None,
        };
        server.sent.iter().filter_map(name).collect::<Vec<_>>()
    });
    assert_eq!(names, ["r9", "ann", "none"]);
    drop(roots);
    assert_over(conn);
}

/// Every operation sends the message the protocol has for it, and gives what the
/// server answers.
#[test]
fn every_operation_sends_its_message() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let before = server(&conn, |server| server.sent.len());
    let file = walk(&root, "f600").expect("it walks");
    assert_eq!((file.qid().path, file.qid().is_dir()), (600, false));
    let again = file.again(b"again").expect("a clone");
    assert_eq!(name_of(&again), Ok("n600".into()));
    let mut change = [0u8; 100];
    let stat = ninep::Stat { mode: 0o600, ..ninep::Stat::unchanged() };
    let n = stat.encode(&mut change).expect("a record");
    assert_eq!(Mount.wstat(&again, &change[..n]), Ok(()));
    assert_eq!(dev::remove(again), Ok(()));
    let file = dev::open(file, ORDWR | OTRUNC | ORCLOSE).expect("it opens");
    let mut buf = [0u8; 300];
    assert_eq!(dev::read(&file, 500, &mut buf), Ok(100));
    assert_eq!(buf[..100], contents(600)[500..]);
    assert_eq!(dev::write(&file, 5, b"hello"), Ok(5));
    drop(file);
    let made = dev::create(&root, b"new", OWRITE, 0o640).expect("it is made");
    assert_eq!((made.qid().path, made.name()), (100, &b"#M/new"[..]));
    drop(made);
    let sub = walk(&root, "d2").expect("it walks");
    drop(sub);
    drop(root);

    let names = |names: &[&'static str]| Names::new(names).expect("few names");
    let want = [
        T::Walk { fid: 0, newfid: 1, names: names(&["f600"]) },
        T::Walk { fid: 1, newfid: 2, names: names(&[]) },
        T::Stat { fid: 2 },
        T::Wstat { fid: 2, stat },
        T::Remove { fid: 2 },
        T::Open { fid: 1, mode: 0x52 },
        T::Read { fid: 1, offset: 500, count: 300 },
        T::Write { fid: 1, offset: 5, data: b"hello" },
        T::Clunk { fid: 1 },
        T::Walk { fid: 0, newfid: 3, names: names(&[]) },
        T::Create { fid: 3, name: "new", perm: 0o640, mode: 1 },
        T::Clunk { fid: 3 },
        T::Walk { fid: 0, newfid: 4, names: names(&["d2"]) },
        T::Clunk { fid: 4 },
        T::Clunk { fid: 0 },
    ];
    server(&conn, |server| {
        let sent = server.sent[before..].iter().map(|sent| T::decode(sent).expect("sent").1);
        assert_eq!(sent.collect::<Vec<_>>(), want);
    });
    assert_over(conn);
}

/// What the kernel can refuse itself is not sent: a mode no server knows, a
/// directory opened to write, a name that is not text, and a record that is not
/// one.
#[test]
fn a_bad_request_is_not_sent() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let dir = walk(&root, "d1").expect("it walks");
    let file = walk(&root, "f1").expect("it walks");
    let before = server(&conn, |server| server.sent.len());
    assert_eq!(Mount.open(Arc::clone(&file), 0x20).err(), Some(ERR_BADARG));
    assert_eq!(Mount.open(Arc::clone(&dir), OWRITE).err(), Some(ERR_BADARG));
    assert_eq!(dev::create(&dir, b"new", OWRITE, ninep::DMDIR).err(), Some(ERR_BADARG));
    assert_eq!(Mount.walk(&dir, b"\xff").err(), Some(ERR_BADPATH));
    assert_eq!(Mount.walk(&dir, b"a\0").err(), Some(ninep::ERR_BADSTR));
    assert!(Mount.wstat(&file, b"no record").is_err());
    let mut long = record(ROOT, "x");
    long.push(0);
    assert_eq!(Mount.wstat(&file, &long), Err(ERR_BADARG));
    assert_eq!(Mount.attach(b"").err(), Some(dev::ERR_UNSUPPORTED));
    assert_eq!(server(&conn, |server| server.sent.len()), before);
    drop((root, dir, file));
    assert_over(conn);
}

/// A server that answers a version with anything but 9P2000 and a size the kernel
/// takes is not mounted, and leaves no session.
#[test]
fn a_mount_refuses_other_versions() {
    let _guard = setup();
    let version = |msize, version| move |tag| encoded(tag, &R::Version { msize, version });
    let refused = |reply: Box<dyn FnMut(u16) -> Vec<u8>>, err: &str| {
        let conn = connection();
        answer_with(&conn, |request| matches!(request, T::Version { .. }), reply);
        assert_eq!(attach(&conn, "").err(), Some(err));
        assert_eq!(server(&conn, |server| server.sent.len()), 1);
        let is_kept = err != ERR_BADREPLY;
        assert_eq!(server(&conn, |server| server.hung_up), !is_kept);
        server(&conn, |server| server.script = None);
        assert_eq!(attach(&conn, "").map(drop).is_ok(), is_kept);
        assert_over(conn);
    };
    refused(Box::new(version(MSIZE, "unknown")), ERR_VERSION);
    refused(Box::new(version(MSIZE, "9P2000.u")), ERR_VERSION);
    refused(Box::new(version(MSIZE_MIN - 1, VERSION)), ERR_VERSION);
    refused(Box::new(version(MSIZE + 1, VERSION)), ERR_VERSION);
    refused(Box::new(|tag| encoded(tag, &R::Clunk)), ERR_BADREPLY);
    refused(Box::new(|tag| encoded(tag, &R::Read { data: &[0; 600] })), ERR_BADREPLY);
    refused(Box::new(|_| vec![6, 0, 0, 0, ninep::msg::RVERSION, 0xff, 0xff]), ERR_BADREPLY);
    refused(Box::new(|_| encoded(1, &R::Clunk).repeat(TAGS + 1)), ERR_BADREPLY);
    refused(Box::new(|tag| encoded(tag, &R::Error { name: "go away" })), ERR_SERVER);
    assert_eq!(error_text(), "go away");
    refused(Box::new(|tag| encoded(tag, &R::Error { name: &"x".repeat(1000) })), ERR_SERVER);
    assert_eq!(error_text(), "x".repeat(crate::proc::ERRSTR_LEN));

    let conn = connection();
    let late =
        move |tag| [encoded(1, &R::Clunk).repeat(TAGS), version(MSIZE, VERSION)(tag)].concat();
    answer_with(&conn, |request| matches!(request, T::Version { .. }), late);
    drop(mount(&conn));
    assert_over(conn);

    let conn = connection();
    server(&conn, |server| server.msize = MSIZE_MIN);
    let root = mount(&conn);
    let file = open(&root, "f600", ORDWR).expect("it opens");
    assert_eq!(dev::read(&file, 0, &mut [0; 1000]), Ok(232));
    assert_eq!(dev::write(&file, 0, &[0; 1000]), Ok(232));
    assert_eq!(walk(&root, &"x".repeat(250)).err(), Some(ERR_TOOLONG));
    drop((root, file));
    assert_over(conn);
}

/// Two sessions are left for the host's owner, and a connection that found no place finds one of them.
#[test]
fn the_owner_finds_a_session() {
    let _guard = setup();
    drop(crate::proc::run_for_test("ann"));
    let ann = crate::proc::User::new(b"ann").expect("a name");
    crate::proc::become_user(ann).expect("the owner may");
    let anns: Vec<_> = (0..NSESSION - 2).map(|_| mount(&connection())).collect();
    let conn = connection();
    assert_eq!(attach(&conn, "").err(), Some(ERR_FULL));
    drop(crate::proc::run_for_test("owner"));
    let owners = [mount(&conn), mount(&connection())];
    assert_eq!(attach(&connection(), "").err(), Some(ERR_FULL));
    drop((anns, owners));
}

/// Only a pipe that is open both ways carries a session, and no file of a mounted
/// tree or another device, and there are [`NSESSION`] at once.
#[test]
fn a_connection_is_an_open_pipe() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let file = open(&root, "f1", ORDWR).expect("it opens");
    assert_eq!(attach(&file, "").err(), Some(ERR_BADCONN));
    let dir = open(&root, "d1", OREAD).expect("it opens");
    assert_eq!(attach(&dir, "").err(), Some(ERR_BADCONN));
    let qid = Qid { path: NO_SERVER, version: 0, ty: 0 };
    for mode in [OREAD, OWRITE] {
        let half = Chan::new_open(dev::SCRIPT, qid, b"half", mode).expect("memory");
        assert_eq!(attach(&half, "").err(), Some(ERR_BADUSE));
    }
    let other = Chan::new_open(dev::ROOT, qid, b"other", ORDWR).expect("memory");
    assert_eq!(attach(&other, "").err(), Some(ERR_BADCONN));
    let more: Vec<_> = (1..NSESSION).map(|_| mount(&connection())).collect();
    let extra = connection();
    assert_eq!(attach(&extra, "").err(), Some(ERR_FULL));
    assert_eq!(server(&extra, |server| server.sent.len()), 0);
    drop(more);
    drop(mount(&extra));
    drop((root, file, dir));
    assert_over(conn);
}

/// Two mounts of one connection share its session and are different places, and
/// the session goes with the last file of either.  A mount after that starts
/// again, and takes no notice of the replies still to come from before.
#[test]
fn mounts_of_one_connection_share_a_session() {
    let _guard = setup();
    let conn = connection();
    let (one, two) = (mount(&conn), attach(&conn, "d1").expect("it mounts"));
    assert!(Arc::ptr_eq(&session_of(&one).0, &session_of(&two).0));
    assert!(!one.place().is(two.place()) && one.place().instance != two.place().instance);
    let versions = |conn: &Chan| {
        let sent = server(conn, |server| server.requests());
        sent.iter().filter(|request| request.contains("Version")).count()
    };
    assert_eq!((versions(&conn), sessions()), (1, 1));
    let file = walk(&two, "f1").expect("it walks");
    let number = session_number(&one);
    assert!(number != 0 && [&two, &file].map(|chan| session_number(chan)) == [number; 2]);
    assert_eq!(session_number(&conn), 0);
    drop((one, two));
    assert_eq!(sessions(), 1);
    assert_eq!(name_of(&file), Ok("n1".into()));
    drop(file);
    assert_eq!((sessions(), server(&conn, |server| server.live())), (0, 0));
    assert!(server(&conn, |server| !server.replies.is_empty()));

    let root = mount(&conn);
    assert_eq!(versions(&conn), 2);
    assert_ne!(session_number(&root), number);
    assert_eq!(attach(&conn, "d1\n").err(), Some(crate::dev::ERR_BADCHAR));
    assert_eq!(name_of(&walk(&root, "f2").expect("it walks")), Ok("n2".into()));
    drop(root);
    assert_over(conn);
}

/// The replies to two requests come in either order, and in pieces of any size,
/// and each request gets its own.
#[test]
fn replies_find_their_requests() {
    let _guard = setup();
    for piece in [1, 3, 7, 10, usize::MAX] {
        for order in [[0, 1], [1, 0]] {
            let conn = connection();
            server(&conn, |server| server.piece = piece);
            let root = mount(&conn);
            let files = ["f1", "f2"].map(|name| walk(&root, name).expect("it walks"));
            server(&conn, |server| server.held = Some(Vec::new()));
            let requests = files.each_ref().map(|file| {
                let (session, fid) = session_of(file);
                let tag = session.send(&T::Stat { fid }, 0).expect("it is sent");
                (session, tag)
            });
            server(&conn, |server| server.release(&order));
            for (i, (session, tag)) in requests.into_iter().enumerate() {
                let reply = session.receive(tag).expect("a reply");
                let Ok(R::Stat { stat }) = decode(&reply) else { panic!("a stat") };
                assert_eq!(stat.name, format!("n{}", i + 1));
            }
            drop((root, files));
            assert_over(conn);
        }
    }
}

/// Two processes wait at once, and the second cuts into the first wherever it
/// can.  Whichever reads, and in whichever order the replies come, both get
/// their own, and the one that slept has been woken by the time the other is
/// done.
#[test]
fn two_waiters_share_the_reading() {
    let _guard = setup();
    let (mut slept, mut read_both) = (false, false);
    for order in [[0, 1], [1, 0]] {
        for after in (0..).step_by(if cfg!(miri) { 3 } else { 1 }) {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let (session, fid) = session_of(&root);
            server(&conn, |server| server.held = Some(Vec::new()));
            let requests = [0, 1].map(|n| T::Read { fid, offset: n, count: 0 });
            let [first, second] = requests.map(|t| session.send(&t, 0).expect("it is sent"));
            server(&conn, |server| {
                server.faults.clear();
                let held = server.held.as_mut().expect("held");
                *held = vec![
                    encoded(first as u16, &R::Write { count: 1 }),
                    encoded(second as u16, &R::Write { count: 2 }),
                ];
                server.release(&order);
            });
            let got = Rc::new(Cell::new(None));
            let (sink, shared) = (Rc::clone(&got), Arc::clone(&session));
            let other = move || {
                sink.set(as_process(B, A, || shared.receive(second)));
                assert_ne!(state_of(A), ProcState::Sleeping, "a wakeup was lost");
            };
            let (reply, cut) = preempt_after(after, other, || session.receive(first));
            assert_eq!(decode(&reply.expect("a reply")), Ok(R::Write { count: 1 }));
            let reply = got.take().unwrap_or_else(|| {
                slept = true;
                assert_eq!(state_of(B), ProcState::Ready, "the wakeup was lost");
                as_process(B, A, || session.receive(second)).expect("the reply is there")
            });
            read_both |= cut;
            assert_eq!(decode(&reply.expect("a reply")), Ok(R::Write { count: 2 }));
            run(A);
            drop((session, root));
            assert_over(conn);
            if !cut {
                assert!(after > 2, "the wait was hardly cut");
                break;
            }
        }
    }
    assert!(slept && read_both);
}

/// The reader whose reply has come passes the role on: of the two that sleep, the
/// first to run reads next, and the other sleeps until its own reply has come or
/// it is needed.
#[test]
fn the_reader_passes_the_role_on() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.held = Some(Vec::new()));
    let tags = [(); 3].map(|_| session.send(&T::Stat { fid }, 0).expect("it is sent"));
    let held = server(&conn, |server| server.held.take().expect("replies"));
    let waits = |pid, back, tag: usize| {
        let session = Arc::clone(&session);
        move || {
            assert!(as_process(pid, back, || session.receive(tag)).is_none(), "it does not wait");
            assert_eq!(state_of(pid), ProcState::Sleeping);
        }
    };
    let answers = |at: usize| {
        let (conn, reply) = (Arc::clone(&conn), held[at].clone());
        move || server(&conn, |server| server.reply(&reply))
    };
    let (b, c, a_reply) = (waits(B, A, tags[1]), waits(C, A, tags[2]), answers(0));
    server(&conn, |server| {
        server.idle.push_back(Box::new(move || {
            b();
            c();
            a_reply();
        }));
    });
    assert!(session.receive(tags[0]).is_ok());
    assert_eq!([B, C].map(state_of), [ProcState::Ready; 2], "nobody reads");

    let (c, b_reply) = (waits(C, B, tags[2]), answers(1));
    server(&conn, |server| {
        server.idle.push_back(Box::new(move || {
            c();
            b_reply();
        }));
    });
    assert!(matches!(as_process(B, C, || session.receive(tags[1])), Some(Ok(_))));
    assert_eq!(state_of(C), ProcState::Ready, "nobody reads");
    let c_reply = answers(2);
    server(&conn, |server| server.idle.push_back(Box::new(c_reply)));
    assert!(matches!(as_process(C, A, || session.receive(tags[2])), Some(Ok(_))));
    run(A);
    drop((session, root));
    assert_over(conn);
}

/// When the connection closes, the process that reads it and the one that sleeps
/// both fail, and so does every request after.  A reply that has come already is
/// still given.  Files close quietly and the session goes with them.
#[test]
fn a_dead_connection_fails_every_waiter() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.held = Some(Vec::new()));
    let tags = [(); 3].map(|_| session.send(&T::Stat { fid }, 0).expect("it is sent"));
    let (shared, wire) = (Arc::clone(&session), Arc::clone(&conn));
    server(&conn, |server| {
        server.release(&[2]);
        server.idle.push_back(Box::new(move || {
            assert!(as_process(B, A, || shared.receive(tags[1])).is_none());
            assert_eq!(state_of(B), ProcState::Sleeping);
            server_hangs_up(&wire);
        }));
    });
    assert_eq!(session.receive(tags[0]), Err(ERR_HUNGUP));
    assert_eq!(state_of(B), ProcState::Ready, "the waiter was not told");
    assert_eq!(as_process(B, A, || session.receive(tags[1])), Some(Err(ERR_HUNGUP)));
    run(A);
    assert!(session.receive(tags[2]).is_ok());

    let sent = server(&conn, |server| server.sent.len());
    assert_eq!(session.send(&T::Stat { fid }, 0), Err(ERR_HUNGUP));
    assert_eq!(name_of(&root), Err(ERR_HUNGUP));
    assert_eq!(walk(&root, "f1").err(), Some(ERR_HUNGUP));
    assert_eq!(attach(&conn, "").err(), Some(ERR_HUNGUP));
    drop((session, root));
    assert_eq!((sessions(), server(&conn, |server| server.sent.len())), (0, sent));
}

fn server_hangs_up(conn: &Chan) {
    server(conn, |server| server.hung_up = true);
}

/// A connection that fails a write ends the session too, and wakes the process
/// that would read next.
#[test]
fn a_failed_write_ends_the_session() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    server_hangs_up(&conn);
    assert_eq!(name_of(&root), Err(ERR_HUNGUP));
    assert!(session_of(&root).0.is_dead());
    drop(root);
    assert_eq!(sessions(), 0);

    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.held = Some(Vec::new()));
    let tags = [(); 2].map(|_| session.send(&T::Stat { fid }, 0).expect("it is sent"));
    let (shared, wire) = (Arc::clone(&session), Arc::clone(&conn));
    server(&conn, |server| {
        server.idle.push_back(Box::new(move || {
            assert!(as_process(B, A, || shared.receive(tags[1])).is_none());
            server_hangs_up(&wire);
            run(C);
            assert_eq!(shared.call(&T::Stat { fid }, 0), Err(ERR_HUNGUP));
            assert_eq!(state_of(B), ProcState::Ready, "the waiter was not told");
            mach().current.store(A, Ordering::Relaxed);
        }));
    });
    assert_eq!(session.receive(tags[0]), Err(ERR_HUNGUP));
}

/// Every reply that does not fit its request fails the request and no other: the
/// wrong type, a walk of too many or too few names, more data or a larger count
/// than was asked for, a record that is not one, or a body cut short.
#[test]
fn a_reply_that_does_not_fit_fails_its_request() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let file = open(&root, "f600", ORDWR).expect("it opens");
    let closed = walk(&root, "f1").expect("it walks");
    let other = walk(&root, "f3").expect("it walks");
    let cut = |reply: R<'_>, len: usize| {
        let bytes = encoded(0, &reply);
        move |tag: u16| {
            let mut bytes = bytes[..len].to_vec();
            bytes[..4].copy_from_slice(&(len as u32).to_le_bytes());
            bytes[5..7].copy_from_slice(&tag.to_le_bytes());
            bytes
        }
    };
    let whole = |reply: R<'_>| {
        let len = encoded(0, &reply).len();
        cut(reply, len)
    };
    let qids = |n: usize| R::Walk { qids: Qids::new(&[ROOT; 16][..n]).expect("few qids") };
    let good = record(ROOT, "x");
    let bad_record = {
        let mut bad = encoded(0, &R::Stat { stat: ninep::Stat::decode(&good).expect("good") });
        let at = bad.len() - 1;
        bad[at] = 0;
        move |tag: u16| {
            let mut bytes = bad.clone();
            bytes[5..7].copy_from_slice(&tag.to_le_bytes());
            bytes
        }
    };
    type Reply = Box<dyn FnMut(u16) -> Vec<u8>>;
    let mut buf = [0xaau8; 64];
    let mut fails = |reply: Reply, op: &mut dyn FnMut(&mut [u8]) -> Option<&'static str>| {
        let first = Cell::new(true);
        let is_first = move |request: &T| !matches!(request, T::Clunk { .. }) && first.take();
        answer_with(&conn, is_first, reply);
        assert_eq!(op(&mut buf[..32]), Some(ERR_BADREPLY));
        assert_eq!(buf, [0xaa; 64]);
        server(&conn, |server| {
            server.script = None;
            server.faults.retain(|fault| !fault.starts_with("unknown fid: Clunk"));
        });
        assert_eq!(name_of(&root), Ok("n1000".into()));
    };
    let mut walks = |_: &mut [u8]| walk(&root, "f2").err();
    fails(Box::new(whole(R::Clunk)), &mut walks);
    fails(Box::new(whole(qids(0))), &mut walks);
    fails(Box::new(whole(qids(2))), &mut walks);
    fails(Box::new(cut(qids(1), 20)), &mut walks);
    fails(Box::new(whole(R::Read { data: &[1; 8000] })), &mut walks);
    fails(Box::new(whole(qids(1))), &mut |_| closed.again(b"x").err());
    let mut reads = |buf: &mut [u8]| dev::read(&file, 0, buf).err();
    fails(Box::new(whole(R::Read { data: &[1; 33] })), &mut reads);
    fails(Box::new(whole(R::Read { data: &[1; 8000] })), &mut reads);
    fails(Box::new(cut(R::Read { data: &[1; 20] }, 15)), &mut reads);
    fails(Box::new(whole(R::Write { count: 1 })), &mut reads);
    fails(Box::new(whole(R::Write { count: 5 })), &mut |_| dev::write(&file, 0, b"four").err());
    fails(Box::new(bad_record), &mut |buf| dev::stat(&closed, buf).err());
    fails(Box::new(whole(R::Open { qid: ROOT, iounit: 0 })), &mut |_| {
        dev::create(&root, b"new", OWRITE, 0).err()
    });
    fails(Box::new(whole(R::Open { qid: ROOT, iounit: 0 })), &mut |_| {
        Mount.open(Arc::clone(&other), OREAD).err()
    });
    fails(Box::new(whole(R::Attach { qid: ROOT })), &mut |_| {
        Mount.open(Arc::clone(&closed), OREAD).err()
    });
    fails(Box::new(whole(R::Clunk)), &mut |_| attach(&conn, "").err());
    drop((root, file, closed, other));
    assert_over(conn);
}

/// The file that a server says it opened is the Chan's from then on, with the fid that was walked
/// to and the most bytes that the server takes for it, and the fid is given back once.
#[test]
fn an_open_may_give_another_file() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let made = Qid { path: 77, version: 3, ty: 0 };
    answer_with(
        &conn,
        |request| matches!(request, T::Open { .. }),
        move |tag| encoded(tag, &R::Open { qid: made, iounit: 100 }),
    );
    let walked = walk(&root, "f300").expect("it is there");
    let name = walked.name().to_vec();
    let file = dev::open(walked, OREAD).expect("it opens");
    assert_eq!((file.qid(), file.name()), (made, &name[..]));
    assert_eq!((limit(&file), limit(&root)), (Some(100), Some(max_data(MSIZE) as usize)));
    server(&conn, |server| server.script = None);
    assert_eq!(dev::read(&file, 0, &mut [0; 300]), Ok(100));
    drop((file, root));
    assert_over(conn);
}

/// A reply that cannot be framed, or that has the tag of no request, ends the
/// session: the kernel does not wait for one that may never come.
#[test]
fn a_reply_that_cannot_be_placed_ends_the_session() {
    let _guard = setup();
    type Reply = fn(u16) -> Vec<u8>;
    let bad: [(&str, Reply); 9] = [
        ("size under 7", |_| vec![6, 0, 0, 0, 121, 0, 0]),
        ("size 0", |_| vec![0; 7]),
        ("size over msize", |tag| {
            let mut reply = encoded(tag, &R::Clunk);
            reply[..4].copy_from_slice(&(MSIZE + 1).to_le_bytes());
            reply
        }),
        ("largest size", |_| vec![0xff; 7]),
        ("free tag", |tag| encoded(tag + 1, &R::Clunk)),
        ("the tag of no flush", |_| encoded(NTAG as u16, &R::Flush)),
        ("the tag of no clunk", |_| encoded(CLUNK_TAG as u16, &R::Clunk)),
        ("no tag of ours", |_| encoded(TAGS as u16, &R::Clunk)),
        ("no tag", |_| encoded(NOTAG, &R::Clunk)),
    ];
    for (what, reply) in bad {
        let conn = connection();
        let root = mount(&conn);
        answer_with(&conn, |request| matches!(request, T::Stat { .. }), reply);
        assert_eq!(name_of(&root), Err(ERR_HUNGUP), "{what}");
        let sent = server(&conn, |server| server.sent.len());
        assert_eq!(walk(&root, "f1").err(), Some(ERR_HUNGUP), "{what}");
        drop(root);
        assert_eq!((sessions(), server(&conn, |server| server.sent.len())), (0, sent));
    }
}

/// A server's error text, cut to whole characters, is what the process gets, and
/// the kernel does not take it for one of its own even when it reads like one.
#[test]
fn a_servers_error_is_text() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    assert_eq!(walk(&root, "none").err(), Some(ERR_SERVER));
    let text = error_text();
    assert!(NO_FILE.starts_with(&text) && text.len() >= crate::proc::ERRSTR_LEN - 1);
    assert_eq!(open(&root, "f999", OREAD).err(), Some(ERR_SERVER));
    assert_eq!(error_text(), dev::ERR_NOMEM);
    assert_eq!(dev::create(&root, b"bad", OWRITE, 0).err(), Some(ERR_SERVER));
    let kept = walk(&root, "f999").expect("it walks");
    assert_eq!(dev::remove(kept), Err(ERR_SERVER));
    let split = format!("{}\u{e9}", "x".repeat(crate::proc::ERRSTR_LEN - 1));
    answer_with(
        &conn,
        |request| matches!(request, T::Stat { .. }),
        move |tag| encoded(tag, &R::Error { name: &split }),
    );
    assert_eq!(name_of(&root), Err(ERR_SERVER));
    assert_eq!(error_text(), "x".repeat(crate::proc::ERRSTR_LEN - 1));
    drop(root);
    assert_over(conn);
}

/// An error text longer than the buffer for the reply is an error like any other,
/// wherever the buffer cuts it, and one with no text gets some.  No control character is left in
/// it.  A text that is
/// not text, or a length that is not its own, is still a bad reply.
#[test]
fn an_error_of_any_length_is_an_error() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let stat_after = |reply: Box<dyn FnMut(u16) -> Vec<u8>>| {
        crate::proc::set_errstr("before");
        answer_with(&conn, |request| matches!(request, T::Stat { .. }), reply);
        let result = name_of(&root).err();
        server(&conn, |server| server.script = None);
        assert_eq!(name_of(&root), Ok("n1000".into()));
        (result, error_text())
    };
    let room = REPLY_MIN - ERROR_HEADER;
    for (front, len) in [(0, 0), (0, room), (0, room + 1), (0, 8000), (1, 8000), (2, 8000)] {
        let name = format!("{}{}", "x".repeat(front), "\u{20ac}".repeat(len / 3 + 1));
        let kept = &name[..name.floor_char_boundary(crate::proc::ERRSTR_LEN)];
        let sent = name.clone();
        let reply = move |tag| encoded(tag, &R::Error { name: &sent });
        assert_eq!(stat_after(Box::new(reply)), (Some(ERR_SERVER), kept.into()));
    }
    for (sent, kept) in [
        ("\x1b[2J\nls: \u{e9}\x7f\t", "?[2J?ls: \u{e9}??"),
        ("\r", "?"),
        ("not found", "not found"),
    ] {
        let reply = move |tag| encoded(tag, &R::Error { name: sent });
        assert_eq!(stat_after(Box::new(reply)), (Some(ERR_SERVER), kept.into()));
    }
    let empty = stat_after(Box::new(|tag| encoded(tag, &R::Error { name: "" })));
    assert_eq!(empty, (Some(ERR_SERVER), UNSAID.into()));

    for (at, byte) in [(20, 0xff), (20, 0), (HEADER, 7)] {
        let reply = move |tag| {
            let mut reply = encoded(tag, &R::Error { name: &"x".repeat(8000) });
            reply[at] = byte;
            reply
        };
        assert_eq!(stat_after(Box::new(reply)).0, Some(ERR_BADREPLY));
    }
    drop(root);
    assert_over(conn);
}

/// The names no path can hold, for a record.
const BAD_NAMES: [&str; 8] = ["", ".", "..", "a/b", "/a", "a\nb", "a\x7f", "\x1b[2J"];

/// A stat and a directory's records name the mount as the file's device, so files
/// of two mounts with one qid are told apart.
#[test]
fn a_record_names_its_mount() {
    let _guard = setup();
    let conns = [connection(), connection()];
    let mounts = conns.each_ref().map(|conn| {
        let root = mount(conn);
        let dir = open(&root, "d1", OREAD).expect("it opens");
        let mut buf = [0u8; 2 * dev::RECORD_MAX];
        let n = dev::stat(&root, &mut buf).expect("a stat");
        let of_stat = ninep::Stat::decode(&buf[..n]).map(|s| (s.ty, s.dev)).expect("a record");
        dir.read_at(0, &mut buf).expect("it reads");
        let of_read = ninep::Stat::decode(&buf).map(|s| (s.ty, s.dev)).expect("a record");
        assert_eq!(of_stat, of_read);
        assert_eq!(of_stat, (u16::from(b'M'), root.place().instance as u32));
        of_stat
    });
    assert_ne!(mounts[0], mounts[1]);
    conns.into_iter().for_each(assert_over);
}

/// What a stat of `root`, and a read of `dir`, which is open, give when the server answers both
/// with the record `bad`.
fn answers_with_record(
    conn: &Arc<Chan>,
    root: &Chan,
    dir: &Chan,
    bad: Vec<u8>,
) -> [crate::Result<usize>; 2] {
    answer_with(conn, |request| matches!(request, T::Read { .. } | T::Stat { .. }), {
        let mut is_stat = true;
        move |tag| {
            let stat = ninep::Stat::decode(&bad).expect("a record");
            let reply = if is_stat { R::Stat { stat } } else { R::Read { data: &bad } };
            is_stat = !is_stat;
            encoded(tag, &reply)
        }
    });
    let mut buf = [0u8; 2 * dev::RECORD_MAX];
    let got = [dev::stat(root, &mut buf), dir.read_at(0, &mut buf)];
    server(conn, |server| server.script = None);
    got
}

/// A record with a name no path can hold, or too long for the kernel's buffers, is
/// a bad reply, whether of a stat or in a directory.  A root is called `/` in its
/// stat, and a name longer than the kernel's own is a name.
#[test]
fn a_record_has_a_name_a_path_can_hold() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let dir = open(&root, "d1", OREAD).expect("it opens");
    let longest = "x".repeat(dev::RECORD_MAX - record(ROOT, "").len());
    let too_long = format!("{longest}x");
    let both = |name: &str| answers_with_record(&conn, &root, &dir, record(ROOT, name));
    for name in BAD_NAMES.into_iter().chain([too_long.as_str()]) {
        assert_eq!(both(name), [Err(ERR_BADREPLY); 2], "{name:?}");
    }
    assert!(longest.len() > dev::NAME_MAX);
    for name in ["...", "a b", "\u{e9}", longest.as_str()] {
        assert_eq!(both(name), [Ok(record(ROOT, name).len()); 2], "{name:?}");
    }
    assert_eq!(both("/"), [Ok(record(ROOT, "/").len()), Err(ERR_BADREPLY)]);
    drop((root, dir));
    assert_over(conn);
}

/// So is one whose owner, group or last changer has a control character, or is too long.  They
/// may be empty, and what no path can hold is no harm in them.
#[test]
fn a_record_has_users_a_terminal_can_show() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let dir = open(&root, "d1", OREAD).expect("it opens");
    let plain = dev::record_of(3, ROOT, "x");
    let of_users = |[uid, gid, muid]: [&str; 3]| {
        let mut buf = vec![0; 2 * dev::RECORD_MAX];
        let len =
            ninep::Stat { uid, gid, muid, ..plain.stat() }.encode(&mut buf).expect("a record");
        buf.truncate(len);
        buf
    };
    let longest = "u".repeat(dev::RECORD_MAX - of_users(["", "a", "a"]).len());
    let too_long = format!("{longest}u");
    for place in 0..3 {
        let both = |user| {
            let mut users = ["a"; 3];
            users[place] = user;
            let bytes = of_users(users);
            (bytes.len(), answers_with_record(&conn, &root, &dir, bytes))
        };
        for user in ["a\nb", "\x1b[2J", "a\x7f", too_long.as_str()] {
            assert_eq!(both(user).1, [Err(ERR_BADREPLY); 2], "{place} {user:?}");
        }
        for user in ["", "..", "a/b", "\u{e9}", longest.as_str()] {
            let (len, got) = both(user);
            assert_eq!(got, [Ok(len); 2], "{place} {user:?}");
        }
    }
    drop((root, dir));
    assert_over(conn);
}

/// The number of clunks the server was sent.
fn clunks(conn: &Chan) -> usize {
    server(conn, |server| server.sent.iter().filter(|sent| sent[4] == 120).count())
}

/// Closing never waits, whatever is under way.  While a message is being written, and
/// with no room in the pipe, the clunk is sent there and then.  With all tags of clunks
/// taken it is left for later, and is sent, once, when the next request is.
#[test]
fn a_clunk_does_not_wait() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let files: Vec<_> = (0..NCLUNK + 8).map(|_| walk(&root, "f1").expect("it walks")).collect();
    drop(files);
    assert_eq!(clunks(&conn), NCLUNK);
    assert_eq!(name_of(&root), Ok("n1000".into()));
    assert_eq!(clunks(&conn), NCLUNK + 8);
    assert_eq!(server(&conn, |server| server.live()), 1);

    let files = ["f1", "f2"].map(|name| walk(&root, name).expect("it walks"));
    server(&conn, |server| server.is_jammed = true);
    session_of(&root).0.writing.with(|_| drop(files));
    assert_eq!(clunks(&conn), NCLUNK + 10);
    server(&conn, |server| server.is_jammed = false);
    assert_eq!(name_of(&root), Ok("n1000".into()));
    drop(root);
    assert_over(conn);
}

/// With all tags of clunks taken, one more close and the reply that gives a tag back cut
/// into each other at any point, and the clunk is sent, though no request follows.
#[test]
fn a_clunk_gets_the_tag_that_comes_free() {
    let _guard = setup();
    for close_first in [true, false] {
        for after in 0.. {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let session = session_of(&root).0;
            let last = walk(&root, "f1").expect("it walks");
            let files: Vec<_> = (0..NCLUNK).map(|_| walk(&root, "f1").expect("it walks")).collect();
            drop(files);
            assert_eq!(clunks(&conn), NCLUNK);
            let reader = Arc::clone(&session);
            let read = move || assert_eq!(reader.read_reply(Wait::Uninterrupted), Ok(()));
            let cut = if close_first {
                preempt_after(after, move || _ = as_process(B, A, read), || drop(last)).1
            } else {
                preempt_after(after, move || _ = as_process(B, A, || drop(last)), read).1
            };
            assert_eq!(clunks(&conn), NCLUNK + 1);
            run(A);
            assert_eq!(name_of(&root), Ok("n1000".into()));
            drop((session, root));
            assert_over(conn);
            if !cut {
                assert!(after > 2, "the operation was hardly cut");
                break;
            }
        }
    }
}

/// While 200 reads wait for what may never come, the server is asked other things, and
/// closes are told to it.
#[test]
fn many_reads_wait_and_others_are_answered() {
    const READS: usize = 200;
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let file = open(&root, "f9", OREAD).expect("it opens");
    let (session, fid) = session_of(&file);
    answer_with(&conn, |request| matches!(request, T::Read { .. }), |_| Vec::new());
    let read = T::Read { fid, offset: 0, count: 8 };
    let tags = [(); READS].map(|_| session.send(&read, 0).expect("it is sent"));
    let other = open(&root, "f2", OREAD).expect("it opens");
    assert_eq!(name_of(&other), Ok("n2".into()));
    let before = clunks(&conn);
    drop(other);
    assert_eq!(clunks(&conn), before + 1);
    assert_eq!(name_of(&root), Ok("n1000".into()));

    server(&conn, |server| {
        for tag in tags.iter().rev() {
            server.reply(&encoded(*tag as u16, &R::Read { data: &tag.to_le_bytes() }));
        }
    });
    for tag in tags {
        let reply = session.receive(tag).expect("a reply");
        assert_eq!(reply[READ_HEADER..], tag.to_le_bytes());
    }
    drop((session, file, root));
    assert_over(conn);
}

/// A clunk that cuts into a request at any point, and one that a request cuts
/// into, are both sent once by the time both are done.
#[test]
fn a_clunk_is_not_forgotten() {
    let _guard = setup();
    for clunk_first in [true, false] {
        for after in (0..).step_by(if cfg!(miri) { 8 } else { 1 }) {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let files = ["f1", "f2"].map(|name| walk(&root, name).expect("it walks"));
            let [one, two] = files;
            let (_, fid) = session_of(&two);
            let cut = if clunk_first {
                let other = move || {
                    as_process(B, A, || drop(one)).expect("a clunk does not sleep");
                };
                let (name, cut) = preempt_after(after, other, || name_of(&two));
                assert_eq!(name, Ok("n2".into()));
                drop(two);
                cut
            } else {
                let other = move || {
                    as_process(B, A, || drop(two)).expect("a clunk does not sleep");
                };
                preempt_after(after, other, move || drop(one)).1
            };
            run(A);
            let sent = server(&conn, |server| server.requests());
            let clunk = format!("Clunk {{ fid: {fid} }}");
            assert_eq!(sent.iter().filter(|request| request.contains(&clunk)).count(), 1);
            assert_eq!(server(&conn, |server| server.live()), 1);
            drop(root);
            assert_over(conn);
            if !cut {
                assert!(after > 5, "the operation was hardly cut");
                break;
            }
        }
    }
}

/// A clunk that cuts into the sending of a request goes out with it, and does not
/// wait for the reply.
#[test]
fn a_clunk_does_not_wait_for_anothers_reply() {
    let _guard = setup();
    for after in 0.. {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        let file = walk(&root, "f1").expect("it walks");
        let (session, fid) = session_of(&root);
        let other = move || as_process(B, A, || drop(file)).expect("a clunk does not sleep");
        let (tag, cut) = preempt_after(after, other, || session.send(&T::Stat { fid }, 0));
        assert_eq!(server(&conn, |server| server.live()), 1);
        run(A);
        assert!(session.receive(tag.expect("it is sent")).is_ok());
        drop((session, root));
        assert_over(conn);
        if !cut {
            assert!(after > 5, "the operation was hardly cut");
            return;
        }
    }
}

/// With every tag taken by a process that waits, one more request sleeps until a
/// reply gives a tag back, and does not itself read when nothing more will come.
#[test]
fn a_request_waits_for_a_tag() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.held = Some(Vec::new()));
    let stat = T::Stat { fid };
    let tags: Vec<_> = (0..NTAG).map(|_| session.send(&stat, 0).expect("it is sent")).collect();
    assert_eq!(session.state.with(|state| state.usable_tag()), None);
    let all: Vec<_> = (0..NTAG).collect();
    server(&conn, |server| server.release(&all));

    let shared = Arc::clone(&session);
    let other = move || {
        assert_eq!(state_of(B), ProcState::Sleeping);
        run(A);
        for tag in tags {
            assert!(shared.receive(tag).is_ok());
        }
        assert_eq!(state_of(B), ProcState::Ready, "the free tag was not told");
        run(B);
    };
    run(B);
    let (reply, cut) = preempt_after(usize::MAX, other, || session.call(&stat, 0));
    assert!(!cut && reply.is_ok());
    run(A);
    drop((session, root));
    assert_over(conn);
}

/// A tag given back by a process that did not have to read, since its reply had
/// come already, wakes the process that waits for one while another request stays
/// unanswered.
#[test]
fn a_tag_is_given_back_without_reading() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.held = Some(Vec::new()));
    let stat = T::Stat { fid };
    let tags: Vec<_> = (0..NTAG).map(|_| session.send(&stat, 0).expect("it is sent")).collect();
    let all: Vec<_> = (0..NTAG).collect();
    server(&conn, |server| server.release(&all));
    assert!(session.receive(tags[NTAG - 1]).is_ok());
    server(&conn, |server| server.held = Some(Vec::new()));
    let last = session.send(&stat, 0).expect("it is sent");

    let (shared, first) = (Arc::clone(&session), tags[0]);
    let other = move || {
        assert_eq!(state_of(B), ProcState::Sleeping);
        run(A);
        assert!(shared.receive(first).is_ok());
        assert_eq!(state_of(B), ProcState::Ready, "the free tag was not told");
        run(B);
    };
    run(B);
    let (tag, cut) = preempt_after(usize::MAX, other, || session.send(&stat, 0));
    assert!(!cut && tag == Ok(first));
    server(&conn, |server| server.release(&[1, 0]));
    assert!(session.receive(first).is_ok());
    run(A);
    for &tag in tags[1..NTAG - 1].iter().chain([&last]) {
        assert!(session.receive(tag).is_ok());
    }
    drop((session, root));
    assert_over(conn);
}

/// A read of a directory gives whole records whatever the size of the buffer,
/// while the server is only asked for whole messages in order; a buffer too
/// small for the next record loses nothing, and a read at 0 starts over.
#[test]
fn a_directory_reads_in_whole_records() {
    let _guard = setup();
    let names = |bytes: &[u8]| {
        let (mut bytes, mut names) = (bytes, Vec::<String>::new());
        while !bytes.is_empty() {
            names.push(ninep::Stat::decode(bytes).expect("a record").name.into());
            bytes = &bytes[ninep::record_len(bytes).expect("a size")..];
        }
        names
    };
    let one = record(ROOT, "a1").len();
    for msize in [MSIZE_MIN, MSIZE] {
        for room in [one, one + 1, 2 * one, 3 * one - 1, 1000] {
            let conn = connection();
            server(&conn, |server| server.msize = msize);
            let root = mount(&conn);
            let dir = open(&root, "d1", OREAD).expect("it opens");
            for read_before in (0..=5).step_by(if cfg!(miri) { 5 } else { 1 }) {
                let mut buf = vec![0; room];
                let mut given = Vec::new();
                let mut read = |offset: Option<u64>, room: usize| {
                    let n = match offset {
                        Some(offset) => dir.read_at(offset, &mut buf[..room])?,
                        None => dir.read_next(&mut buf[..room])?,
                    };
                    Ok::<_, &'static str>(names(&buf[..n]))
                };
                given.extend(read(Some(0), room).expect("it reads"));
                for _ in 0..read_before {
                    given.extend(read(None, room).expect("it reads"));
                }
                if given.len() < 5 {
                    assert_eq!(read(None, one - 1), Err(ninep::ERR_SHORT));
                    assert_eq!(read(Some(0), one - 1), Err(ninep::ERR_SHORT));
                    assert_eq!(read(Some(dir.offset()), one - 1), Err(ninep::ERR_SHORT));
                    given.extend(read(Some(dir.offset()), room).expect("it reads"));
                }
                while given.len() < 5 {
                    let more = read(None, room).expect("it reads");
                    assert!(!more.is_empty());
                    given.extend(more);
                }
                assert_eq!(given, listed(1));
                assert_eq!(read(None, room), Ok(Vec::new()));
                assert_eq!(read(Some(dir.offset() + 1), room), Err(ERR_BADARG));
            }
            drop((root, dir));
            assert_over(conn);
        }
    }
}

/// One message of records serves many small reads, a read that takes the last of
/// them asks for no more, and records that are not whole fail the read, after
/// which the directory still reads in order.
#[test]
fn a_directory_is_read_ahead_and_checked() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let dir = open(&root, "d1", OREAD).expect("it opens");
    let one = record(ROOT, "a1").len();
    let mut buf = [0u8; 200];
    let reads = || {
        let sent = server(&conn, |server| server.requests());
        sent.iter().filter(|request| request.contains("Read")).count()
    };
    for _ in 0..5 {
        assert_eq!(dir.read_next(&mut buf[..one]), Ok(one));
    }
    let kept = || Mounted::of(&dir).expect("ours").file.listing.with(|kept| kept.reply.capacity());
    assert_eq!((reads(), kept()), (1, 0));
    assert_eq!(dir.read_next(&mut buf), Ok(0));
    assert_eq!((reads(), kept()), (2, 0));
    assert_eq!(dir.read_at(0, &mut buf[..one]), Ok(one));
    assert_ne!(kept(), 0);

    let good = record(ROOT, "a1");
    let mut nul = good.clone();
    nul[good.len() - 1] = 0;
    let short = good[..good.len() - 1].to_vec();
    let half = [&good[..], &good[..10]].concat();
    for bad in [nul, short, half, vec![0, 0], vec![1]] {
        assert_eq!(dir.read_at(0, &mut buf[..one]), Ok(one));
        assert_eq!(dir.seek(|_| Ok(0)), Ok(0));
        answer_with(
            &conn,
            |request| matches!(request, T::Read { .. }),
            move |tag| encoded(tag, &R::Read { data: &bad }),
        );
        assert_eq!(dir.read_next(&mut buf), Err(ERR_BADREPLY));
        server(&conn, |server| server.script = None);
        assert_eq!(dir.read_next(&mut buf[..one]), Ok(one));
        assert_eq!(dir.read_next(&mut buf[..one]), Ok(one));
    }
    drop((root, dir));
    assert_over(conn);
}

/// After a reply that is not whole records in the middle of a directory, whose
/// server has gone on past it, the next read finds the place again from the
/// start.
#[test]
fn a_lost_place_in_a_directory_is_found_again() {
    let _guard = setup();
    let conn = connection();
    server(&conn, |server| server.msize = MSIZE_MIN);
    let root = mount(&conn);
    let dir = open(&root, "d1", OREAD).expect("it opens");
    let one = record(ROOT, "a1").len();
    let mut buf = [0u8; 200];
    let in_one_reply = max_data(MSIZE_MIN) as usize / one;
    assert!((1..5).contains(&in_one_reply));
    for _ in 0..in_one_reply {
        assert_eq!(dir.read_next(&mut buf[..one]), Ok(one));
    }
    answer_with(&conn, |request| matches!(request, T::Read { .. }), |tag| encoded(tag, &R::Clunk));
    assert_eq!(dir.read_next(&mut buf[..one]), Err(ERR_BADREPLY));
    server(&conn, |server| server.script = None);
    assert_eq!(dir.read_next(&mut buf[..one]), Ok(one));
    let found = ninep::Stat::decode(&buf[..one]).expect("a record");
    assert_eq!(found.name, listed(1)[in_one_reply]);
    drop((root, dir));
    assert_over(conn);
}

/// A read or write moves no more than a message or the file's own unit holds.
#[test]
fn a_large_transfer_is_short() {
    let _guard = setup();
    for (iounit, most) in [(0, 8168), (100, 100), (9000, 8168)] {
        let conn = connection();
        server(&conn, |server| server.iounit = iounit);
        let root = mount(&conn);
        let made = dev::create(&root, b"new", ORDWR, 0).expect("it is made");
        for file in [open(&root, "f9000", ORDWR).expect("it opens"), made] {
            let mut buf = vec![0; 8192];
            if file.qid().path == 9000 {
                assert_eq!(dev::read(&file, 0, &mut buf), Ok(most));
                assert_eq!(buf[..most], contents(9000)[..most]);
            }
            assert_eq!(dev::write(&file, 0, &buf), Ok(most));
        }
        drop(root);
        assert_over(conn);
    }
}

/// Whichever allocation fails, in a mount or in any operation, it fails for lack
/// of memory, and every fid the server was asked for is clunked.
#[test]
fn running_out_of_memory_leaves_no_fid() {
    let _guard = setup();
    let every_failure = |conn: &Arc<Chan>, live: usize, op: &dyn Fn() -> crate::Result<()>| {
        for failing in 0.. {
            let made = without_allocation(failing, op);
            assert_eq!(server(conn, |server| server.live()), live);
            if made.is_ok() {
                assert!(failing > 1, "hardly an allocation");
                return;
            }
            assert_eq!(made, Err(ERR_NOMEM), "with allocation {failing} failing");
            assert_eq!(with_allocations(failing, op), Err(ERR_NOMEM));
            assert_eq!(server(conn, |server| server.live()), live);
        }
    };
    let conn = connection();
    every_failure(&conn, 0, &|| {
        let mounted = attach(&conn, "").map(drop);
        assert_eq!(sessions(), 0);
        mounted
    });
    let root = mount(&conn);
    every_failure(&conn, 1, &|| walk(&root, "f1").map(drop));
    every_failure(&conn, 1, &|| root.again(b"x").map(drop));
    every_failure(&conn, 1, &|| open(&root, "f1", OREAD).map(drop));
    every_failure(&conn, 1, &|| dev::create(&root, b"new", OWRITE, 0).map(drop));
    every_failure(&conn, 1, &|| dev::remove(walk(&root, "f1")?));
    every_failure(&conn, 1, &|| dev::stat(&root, &mut [0; 100]).map(drop));
    let file = open(&root, "f100", ORDWR).expect("it opens");
    every_failure(&conn, 2, &|| dev::write(&file, 0, b"x").map(drop));
    let dir = open(&root, "d1", OREAD).expect("it opens");
    every_failure(&conn, 3, &|| dir.read_at(0, &mut [0; 100]).map(drop));
    drop((root, file, dir));
    assert_over(conn);
}

/// The fids of a session run out rather than come again.
#[test]
fn fids_are_not_reused() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    session_of(&root).0.next_fid.store(NOFID - 1, Ordering::Relaxed);
    let last = walk(&root, "f1").expect("it walks");
    assert_eq!(session_of(&last).1, NOFID - 1);
    drop(last);
    assert_eq!(walk(&root, "f1").err(), Some(ERR_NOFIDS));
    drop(root);
    assert_over(conn);
}

/// A mounted tree is reached by name through a real pipe too, whose server runs
/// where the kernel waits for it.
#[test]
fn a_pipe_carries_a_session() {
    let _guard = setup();
    let (ours, theirs) = crate::devpipe::make().expect("a pipe");
    let serve = move |wanted: &'static [fn(u16) -> Vec<u8>]| {
        for reply in wanted {
            let mut request = vec![0; 8192];
            let n = dev::read(&theirs, 0, &mut request).expect("a request");
            let (tag, _) = T::decode(&request[..n]).expect("a request");
            let reply = reply(tag);
            assert_eq!(dev::write(&theirs, 0, &reply), Ok(reply.len()));
        }
    };
    let serve = Rc::new(serve);
    let as_server = |wanted| {
        let serve = Rc::clone(&serve);
        move || {
            run(B);
            serve(wanted);
            assert_ne!(state_of(A), ProcState::Sleeping, "the reply woke nobody");
            mach().current.store(A, Ordering::Relaxed);
        }
    };
    let version = as_server(&[|tag| encoded(tag, &R::Version { msize: 8192, version: VERSION })]);
    let (session, _) = preempt_after(usize::MAX, version, || Session::on(&ours));
    let session = session.expect("a session");
    run(A);
    let stat = as_server(&[|tag| encoded(tag, &R::Remove)]);
    let (reply, _) = preempt_after(usize::MAX, stat, || session.call(&T::Remove { fid: 1 }, 0));
    assert_eq!(decode(&reply.expect("a reply")), Ok(R::Remove));
    run(A);
    drop(serve);
    assert_eq!(session.call(&T::Remove { fid: 1 }, 0), Err(ERR_HUNGUP));
    drop(session);
}

/// Two first mounts of one connection exchange versions once: the second waits for
/// the first to be done and shares its session, wherever it cuts in.
#[test]
fn racing_first_mounts_share_the_start() {
    let _guard = setup();
    let mut waited = false;
    for after in 0.. {
        fresh();
        let conn = connection();
        let got = Rc::new(Cell::new(None));
        let (sink, wire) = (Rc::clone(&got), Arc::clone(&conn));
        let other = move || {
            sink.set(as_process(B, A, || Session::on(&wire)));
            assert_ne!(state_of(A), ProcState::Sleeping, "a wakeup was lost");
        };
        let (one, cut) = preempt_after(after, other, || Session::on(&conn));
        let two = got.take().unwrap_or_else(|| {
            waited = true;
            assert_eq!(state_of(B), ProcState::Ready, "the wakeup was lost");
            one.as_ref().expect("a session").starting.unwind_waiter(B);
            as_process(B, A, || Session::on(&conn)).expect("the session has started")
        });
        run(A);
        let (one, two) = (one.expect("a session"), two.expect("a session"));
        assert!(Arc::ptr_eq(&one, &two) && !one.is_dead());
        let sent = server(&conn, |server| server.requests());
        assert_eq!(sent.iter().filter(|request| request.contains("Version")).count(), 1);
        drop((one, two));
        assert_over(conn);
        if !cut {
            assert!(after > 5 && waited, "the start was hardly cut");
            return;
        }
    }
}

/// Write `replies`, each with its tag, to the end `theirs`, for requests that are
/// still to come.
fn answer_ahead(theirs: &Chan, replies: &[(u16, R)]) {
    for (tag, reply) in replies {
        let reply = encoded(*tag, reply);
        assert_eq!(dev::write(theirs, 0, &reply), Ok(reply.len()));
    }
}

/// The next `n` requests that have come to the end `theirs`, as text.
fn take_requests(theirs: &Chan, n: usize) -> Vec<String> {
    let next = |len: usize| {
        let mut buf = vec![0; len];
        let mut got = 0;
        while got < len {
            let n = dev::read(theirs, 0, &mut buf[got..]).expect("a request");
            assert!(n > 0, "the connection has ended");
            got += n;
        }
        buf
    };
    let mut requests = Vec::new();
    for _ in 0..n {
        let mut message = next(HEADER);
        let len = message_len(&message).expect("a request");
        message.extend(next(len - HEADER));
        requests.push(format!("{:?}", T::decode(&message).expect("a request").1));
    }
    requests
}

/// A mount of a real pipe, with the root's fid 0 and a file's fid 1, and the
/// server's end, which has nothing left to read.
fn pipe_mount() -> (Arc<Chan>, Arc<Chan>, Arc<Chan>, Arc<Chan>) {
    let (ours, theirs) = crate::devpipe::make().expect("a pipe");
    let file = Qid { path: 1, version: 0, ty: 0 };
    let version = R::Version { msize: MSIZE, version: VERSION };
    let walked = R::Walk { qids: Qids::new(&[file]).expect("one qid") };
    answer_ahead(&theirs, &[(NOTAG, version), (0, R::Attach { qid: ROOT }), (0, walked)]);
    let root = mount(&ours);
    let file = walk(&root, "f1").expect("it walks");
    take_requests(&theirs, 3);
    (ours, theirs, root, file)
}

/// A server that answers a large write before it has read it leaves the pipe
/// full with nothing unanswered.  A close returns all the same, and its clunk is there
/// whole when the server has read the write, that of the last file too.
#[test]
fn a_close_returns_when_the_pipe_is_full() {
    let _guard = setup();
    let (ours, theirs, root, file) = pipe_mount();
    let most = max_data(MSIZE);
    answer_ahead(&theirs, &[(0, R::Write { count: most })]);
    assert_eq!(Mount.write(&root, 0, &vec![0; most as usize]), Ok(most as usize));
    as_process(B, A, move || drop((file, root))).expect("a close does not sleep");
    run(A);
    assert_eq!(sessions(), 0);
    drop(ours);
    let sent = take_requests(&theirs, 3);
    assert!(sent[0].contains("Write"));
    assert_eq!(sent[1..], ["Clunk { fid: 1 }", "Clunk { fid: 0 }"]);
    assert_eq!(dev::read(&theirs, 0, &mut [0; 9]), Ok(0));
}

/// A clunk wakes a server that sleeps until there is something to read.
#[test]
fn a_clunk_wakes_the_server() {
    let _guard = setup();
    let (_ours, theirs, root, file) = pipe_mount();
    let other = move || {
        assert_eq!(state_of(B), ProcState::Sleeping);
        run(A);
        drop(file);
        assert_eq!(state_of(B), ProcState::Ready, "the server was not told");
        run(B);
    };
    run(B);
    let (read, cut) = preempt_after(usize::MAX, other, || dev::read(&theirs, 0, &mut [0; 99]));
    assert_eq!((read, cut), (Ok(CLUNK_LEN), false));
    run(A);
    drop(root);
}

/// A bad frame that comes while a process sleeps in the connection's write, the
/// pipe being full, ends that write, and the server reads what was written and
/// then the end of the file, though the process still has the connection open.
#[test]
fn a_dead_session_hangs_up() {
    let _guard = setup();
    let (ours, theirs, root, _file) = pipe_mount();
    let (session, fid) = session_of(&root);
    let data = vec![0; max_data(MSIZE) as usize];
    let tag = session.send(&T::Write { fid, offset: 0, data: &data }, 0).expect("it is sent");
    let shared = Arc::clone(&session);
    let other = {
        let theirs = Arc::clone(&theirs);
        move || {
            assert_eq!(state_of(B), ProcState::Sleeping, "the pipe has room");
            run(A);
            assert_eq!(dev::write(&theirs, 0, &[0; HEADER]), Ok(HEADER));
            assert_eq!(shared.receive(tag), Err(ERR_HUNGUP));
            assert_eq!(state_of(B), ProcState::Ready, "the writer was not told");
            run(B);
        }
    };
    run(B);
    let (reply, cut) = preempt_after(usize::MAX, other, || session.call(&T::Stat { fid }, 0));
    assert_eq!((reply, cut), (Err(ERR_HUNGUP), false));
    run(A);
    assert!(take_requests(&theirs, 1)[0].contains("Write"));
    let mut buf = [0u8; 99];
    let part = dev::read(&theirs, 0, &mut buf).expect("the front of the stat");
    assert!(part < HEADER + 4);
    let end = as_process(C, A, {
        let theirs = Arc::clone(&theirs);
        move || dev::read(&theirs, 0, &mut [0; 9])
    });
    assert_eq!(end, Some(Ok(0)), "the server waits for more");
    run(A);
    assert!(dev::write(&theirs, 0, b"x").is_err());
    drop((ours, session));
}

/// Where the server opens another file, whichever allocation fails, each fid is clunked once.
#[test]
fn an_open_of_another_file_without_memory_leaves_no_fid() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let made = Qid { path: 77, version: 3, ty: 0 };
    answer_with(
        &conn,
        |request| matches!(request, T::Open { .. }),
        move |tag| encoded(tag, &R::Open { qid: made, iounit: 100 }),
    );
    let op = || open(&root, "f300", OREAD).map(|file| assert_eq!(file.qid(), made));
    for failing in 0.. {
        let opened = without_allocation(failing, op);
        assert_eq!(server(&conn, |server| server.live()), 1);
        if opened.is_ok() {
            assert!(failing > 1, "hardly an allocation");
            break;
        }
        assert_eq!(opened, Err(ERR_NOMEM), "with allocation {failing} failing");
        assert_eq!(with_allocations(failing, op), Err(ERR_NOMEM));
        assert_eq!(server(&conn, |server| server.live()), 1);
    }
    drop(root);
    assert_over(conn);
}

/// The Chan has the version that the open gives too.
#[test]
fn an_open_may_give_another_version() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let walked = walk(&root, "f300").expect("it is there");
    let made = Qid { version: walked.qid().version + 7, ..walked.qid() };
    answer_with(
        &conn,
        |request| matches!(request, T::Open { .. }),
        move |tag| encoded(tag, &R::Open { qid: made, iounit: 100 }),
    );
    let file = dev::open(walked, OWRITE | crate::syscall::OTRUNC).expect("it opens");
    assert_eq!(file.qid(), made);
    drop((file, root));
    assert_over(conn);
}

/// An Rcreate of a directory for a file, or of a file for a directory, is a bad reply, and the fid is
/// clunked once.
#[test]
fn a_create_makes_what_it_is_asked_for() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    for (mode, perm, ty) in [(OWRITE, 0o600, QTDIR), (OREAD, ninep::DMDIR | 0o700, 0)] {
        let made = Qid { path: 77, version: 0, ty };
        answer_with(
            &conn,
            |request| matches!(request, T::Create { .. }),
            move |tag| encoded(tag, &R::Create { qid: made, iounit: 0 }),
        );
        assert_eq!(dev::create(&root, b"new", mode, perm).err(), Some(ERR_BADREPLY));
        assert_eq!(server(&conn, |server| server.live()), 1);
        server(&conn, |server| server.script = None);
    }
    drop(root);
    assert_over(conn);
}

/// The Chan of a create with [`OEXCL`] has a mode without it, and the server is not told of it.
#[test]
fn an_exclusive_create_is_not_seen() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let file = dev::create(&root, b"new", OWRITE | OEXCL, 0o600).expect("it is made");
    assert_eq!(file.mode(), Some(OWRITE));
    drop((root, file));
    assert_over(conn);
}
