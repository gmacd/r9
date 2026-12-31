//! The processes beside the one that has the plumber, and the pipe to it.
//!
//! # What the pipe promises
//!
//! One write of up to 8 KiB goes in whole or not at all, also when the process that writes it is
//! killed, and with no other's bytes between its own.  So each message is one.
//! What each begins with says what it is:
//!
//! | First byte | Then |
//! |---|---|
//! | `q` | a request of 9P, which has its length |
//! | `l` | two bytes of length, and what a program printed |
//! | `e` | the number of a program in four bytes, two bytes of length, and its status |
//! | `x` | nothing: the process that reads the requests has ended, as it or its parent says |
//! | 128 to 255 | nothing: the look with this number has an answer |
//!
//! An answer can be longer than that, so it goes on a pipe of its own, which is read after its byte
//! came.  By then it is all made, and nothing that its writer still does can hang.
//!
//! The machine has few pipes, and what is started may run for days.  So all programs share one for
//! what they print.  Its reader goes on when the plumber has ended, as a program would be ended
//! too by the note for a print that nobody can read.
//!
//! The first process has descriptors for `/dev/null` as its standard ones, so that none of its own
//! has a number that a program it starts wants.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, Ordering};

use libr9::{DMDIR, Error, File, Forked};
use plumb::{ERR_LONG, ERR_NOMEM, FileKind};
use plumber::{Plumber, World};

/// The longest request and reply.
pub const MSIZE: usize = 8000;

pub const NS_PER_MS: i64 = 1_000_000;

const PIPE_LEN: usize = 8192;

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// The first process has its own copy of all that a process has.
const FIRST: u64 = DETACHED | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOTEG;

/// Every other has the first's name space, unless it gets one, and no parent to wait for it.
const DETACHED: u64 = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;

/// The milliseconds that a reply may take to be written, and an answer that is ready to be read.
const REPLY_MAX: u64 = 5000;

/// The milliseconds to the next alarm, if one went off before the read that it was for.
const AGAIN: u64 = 100;

/// The milliseconds that a plumber may take to say that it is there.
const SERVED_MAX: u64 = 5000;

/// The milliseconds between looks at whether what was killed has ended.
const ENDED_AGAIN: u64 = 250;

/// What a mount says when nobody serves any more what is posted.
const ERR_HUNGUP: &str = "mount connection closed";

/// The most bytes of what a program prints that make one message.
const PRINTED_MAX: usize = 1024;

const MENU: &str = "/bin/menu";
const SERVER: &str = "/srv/wsys";
const STANDARD: [u64; 3] = [0, 1, 2];

/// Whether a read or a write has an alarm.
static IS_TIMED: AtomicBool = AtomicBool::new(false);

/// What the first process waits for.
pub enum Event<'a> {
    None,
    Request(&'a [u8]),
    /// A look has this answer, which is empty if there was an error.
    Looked(u32, Vec<u8>),
    Printed(&'a [u8]),
    Ended(u32, &'a [u8]),
    End,
}

/// A process that looks at files.
struct Look {
    id: u32,
    pid: u64,
    /// The byte that says that it has an answer.
    token: u8,
    answer: File,
}

pub struct Events {
    pipe: File,
    to: File,
    bytes: [u8; PIPE_LEN],
    /// How many there are, and how many of them the last event had.
    len: usize,
    taken: usize,
    looks: Vec<Look>,
    /// The looks that were killed, with their pids.
    killed: Vec<(u32, u64)>,
    /// Where programs print.
    output: File,
    token: u8,
    /// Where the plumber is posted.
    post: String,
}

/// What to do with a note, for [`within`] and for ends of pipes that are closed.
pub fn handle(note: &str) -> bool {
    if note == "alarm" {
        libr9::alarm(if IS_TIMED.load(Ordering::Relaxed) { AGAIN } else { 0 });
        return true;
    }
    note == libr9::NOTE_CLOSED_PIPE
}

/// Do `work`, which waits once, but for no longer than `ms` milliseconds: then its error is that of
/// a note.
fn within<T>(ms: u64, work: impl FnOnce() -> T) -> T {
    IS_TIMED.store(true, Ordering::Relaxed);
    libr9::alarm(ms.max(1));
    let result = work();
    IS_TIMED.store(false, Ordering::Relaxed);
    libr9::alarm(0);
    result
}

/// Start the first process, which has `connection` and is posted at `post`, and return when it can
/// do `work`, or with the reason why not.
pub fn start_first(
    connection: &File,
    post: &str,
    work: impl FnOnce(Events) -> Result<(), Error>,
) -> Result<(), Error> {
    let (ready, to) = File::pipe()?;
    if let Forked::Parent(_) = libr9::fork(FIRST)? {
        drop(to);
        let mut why = [0; PRINTED_MAX];
        return match ready.read(&mut why)? {
            0 => Ok(()),
            len => Err(String::from_utf8_lossy(&why[..len]).as_ref().into()),
        };
    }
    let events = use_null(None).and_then(|()| {
        close_but(&[connection, &to]);
        core::mem::forget(ready);
        libr9::path_chdir("/")?;
        Events::start(connection, post)
    });
    let result = match events {
        Ok(events) => {
            drop(to);
            work(events)
        }
        Err(err) => {
            let _ = to.write(err.as_str().as_bytes());
            Err(err)
        }
    };
    libr9::exits(result.err().as_ref().map_or("", Error::as_str))
}

/// Whether a plumber serves what is posted at `path`, or an error if that can't be found out.
pub fn is_served(path: &str) -> Result<bool, Error> {
    let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG)? {
        Forked::Parent(pid) => pid,
        Forked::Child => {
            let mounted = libr9::mount_plumber_at(path);
            libr9::exits(mounted.err().as_ref().map_or("", Error::as_str))
        }
    };
    match within(SERVED_MAX, libr9::wait) {
        Ok(ended) if ended.status.is_empty() => Ok(true),
        Ok(ended) if ended.status == ERR_HUNGUP => Ok(false),
        Ok(ended) => Err(format!("{path}: {}", ended.status).as_str().into()),
        Err(_) => {
            kill(child);
            Err(format!("{path} doesn't answer").as_str().into())
        }
    }
}

/// End the process `pid`, or have it end as soon as what it waits for lets it.
fn kill(pid: u64) {
    let control = File::open(&format!("#p/{pid}/ctl"), libr9::OWRITE);
    let _ = control.and_then(|control| control.write(b"kill"));
}

/// Have `/dev/null` as the input, and `output` or that as the output and for errors.
fn use_null(output: Option<&File>) -> Result<(), Error> {
    let null = File::open("/dev/null", libr9::ORDWR)?;
    null.dup_to(0)?;
    output.unwrap_or(&null).dup_to(1)?;
    output.unwrap_or(&null).dup_to(2)
}

/// Close all descriptors but the standard ones and those of `files`.
fn close_but(files: &[&File]) {
    let is_kept = |fd: &u64| STANDARD.contains(fd) || files.iter().any(|file| file.fd() == *fd);
    for other in (0..NFD).filter(|fd| !is_kept(fd)) {
        let _ = File::from_fd(other).close();
    }
}

/// Start a process, made with `flags`, that does `work` with the descriptors of `files`.
fn start(
    flags: u64,
    files: &[&File],
    work: impl FnOnce() -> Result<(), Error>,
) -> Result<u64, Error> {
    if let Forked::Parent(pid) = libr9::fork(flags)? {
        return Ok(pid);
    }
    close_but(files);
    libr9::exits(work().err().as_ref().map_or("", Error::as_str))
}

/// Write all of `replies` to the kernel, which reads them while somebody waits for one.
pub fn write_replies(connection: &File, replies: &mut Vec<u8>) -> Result<(), Error> {
    let mut left = &replies[..];
    while !left.is_empty() {
        match within(REPLY_MAX, || libr9::write(connection.fd(), left)) {
            Some(len @ 1..) => left = &left[len..],
            _ => return Err(libr9::last_error()),
        }
    }
    replies.clear();
    Ok(())
}

impl Events {
    /// Start the processes that pass on the requests from `connection` and what programs print.
    pub fn start(connection: &File, post: &str) -> Result<Events, Error> {
        let (pipe, to) = File::pipe()?;
        let (printed, output) = File::pipe()?;
        start(DETACHED, &[&printed, &to], || pass_output(&printed, &to))?;
        start(DETACHED, &[connection, &to], || {
            start(libr9::RFPROC | libr9::RFFDG, &[connection, &to], || {
                let result = pass_requests(connection, &to);
                to.write(b"x")?;
                result
            })?;
            close_but(&[&to]);
            let _ = libr9::wait();
            to.write(b"x")
        })?;
        Ok(Events {
            pipe,
            to,
            bytes: [0; PIPE_LEN],
            len: 0,
            taken: 0,
            looks: Vec::new(),
            killed: Vec::new(),
            output,
            token: 0,
            post: post.into(),
        })
    }

    /// The next event, or none after `ms` milliseconds if that is given.
    pub fn next(&mut self, ms: Option<u64>) -> Result<Event<'_>, Error> {
        self.bytes.copy_within(self.taken..self.len, 0);
        self.len -= self.taken;
        self.taken = 0;
        let ms = match (self.killed.is_empty(), ms) {
            (true, ms) => ms,
            (false, ms) => Some(ms.map_or(ENDED_AGAIN, |ms| ms.min(ENDED_AGAIN))),
        };
        let wanted = loop {
            if let Some(wanted) = event_len(&self.bytes[..self.len])?
                && wanted <= self.len
            {
                break wanted;
            }
            let (pipe, room) = (&self.pipe, &mut self.bytes[self.len..]);
            let read = match ms {
                Some(ms) => within(ms, || pipe.read(room)),
                None => pipe.read(room),
            };
            match read {
                Err(err) if err.is_interrupted() => return Ok(Event::None),
                Ok(0) => return Ok(Event::End),
                read => self.len += read?,
            }
        };
        self.taken = wanted;
        let first = self.bytes[0];
        if first >= 128 {
            return Ok(self.answer(first));
        }
        let bytes = &self.bytes[..wanted];
        Ok(match first {
            b'q' => Event::Request(&bytes[1..]),
            b'l' => Event::Printed(&bytes[3..]),
            b'e' => {
                let id = u32::from_le_bytes([bytes[1], bytes[2], bytes[3], bytes[4]]);
                Event::Ended(id, &bytes[7..])
            }
            _ => Event::End,
        })
    }

    /// The answer of the look with this token, if there still is one.
    fn answer(&mut self, token: u8) -> Event<'static> {
        let Some(at) = self.looks.iter().position(|look| look.token == token) else {
            return Event::None;
        };
        let look = self.looks.swap_remove(at);
        let answer = within(REPLY_MAX, || read_answer(&look.answer));
        Event::Looked(look.id, answer.unwrap_or_default())
    }

    /// Have a copy of `plumber` look at the files for `id`.
    pub fn look(&mut self, id: u32, plumber: &mut Plumber) {
        self.token = self.token.wrapping_add(1) | 128;
        let token = self.token;
        let started = File::pipe().and_then(|(answer, from)| {
            let pid = start(DETACHED | libr9::RFNAMEG, &[&from, &self.to], || {
                let answer = plumber.look(id, &mut Files);
                self.to.write(&[token])?;
                from.write(&(answer.len() as u32).to_le_bytes())?;
                from.write(&answer)
            })?;
            Ok(Look { id, pid, token, answer })
        });
        match started {
            Ok(look) => self.looks.push(look),
            Err(_) => plumber.looked(id, &[]),
        }
    }

    /// End the look for `id`, which may take until the file server that it waits for answers.
    /// Whether there is one: it may have given its answer just before.
    pub fn kill(&mut self, id: u32) -> bool {
        let Some(at) = self.looks.iter().position(|look| look.id == id) else { return false };
        let pid = self.looks.swap_remove(at).pid;
        kill(pid);
        self.killed.push((id, pid));
        true
    }

    /// A look that was killed and has ended since, each once.
    pub fn gone(&mut self) -> Option<u32> {
        let has_ended = |pid: u64| libr9::path_stat(&format!("#p/{pid}")).is_err();
        let at = self.killed.iter().position(|(_, pid)| has_ended(*pid))?;
        Some(self.killed.swap_remove(at).0)
    }

    /// Start the program with the arguments `args`, its name first, and have its end told as that
    /// of `id`.
    pub fn run(&self, id: u32, args: &[Vec<u8>]) -> Result<(), Error> {
        let texts = args.iter().map(|arg| core::str::from_utf8(arg));
        let texts: Vec<_> =
            texts.collect::<Result<_, _>>().map_err(|_| "an argument is no text")?;
        let (name, args) = texts.split_first().ok_or("no program")?;
        let path = if name.starts_with('/') { String::from(*name) } else { format!("/bin/{name}") };
        let flags = DETACHED | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOTEG;
        start(flags, &[&self.to, &self.output], || {
            let status = match libr9::mount_plumber_at(&self.post)
                .and_then(|()| run_to_end(&path, args, &self.output))
            {
                Ok(status) => status,
                Err(err) => err.as_str().into(),
            };
            let status = &status.as_bytes()[..status.len().min(PRINTED_MAX)];
            let head = [&b"e"[..], &id.to_le_bytes(), &(status.len() as u16).to_le_bytes()];
            self.to.write(&[&head.concat()[..], status].concat())
        })
        .map(drop)
    }

    /// Show `text` in a menu of one item, or on the console if there are no windows.
    pub fn show(&self, text: &str) {
        let _ = start(DETACHED | libr9::RFNOTEG, &[], || {
            if libr9::path_stat(SERVER).is_ok() {
                libr9::exec(MENU, &[text]);
            }
            let console = File::open("#c/cons", libr9::OWRITE)?;
            console.write(format!("plumber: {text}\n").as_bytes())
        });
    }
}

/// The bytes of the message that begins with `bytes`, or `None` if it is too early to say.
fn event_len(bytes: &[u8]) -> Result<Option<usize>, Error> {
    let number = |at: usize| {
        let two = bytes.get(at..at + 2)?;
        Some(at + 2 + usize::from(u16::from_le_bytes([two[0], two[1]])))
    };
    Ok(match bytes.first() {
        None => None,
        Some(b'q') if bytes.len() < 5 => None,
        Some(b'q') => Some(1 + ninep::msg::message_len(&bytes[1..])?),
        Some(b'l') => number(1),
        Some(b'e') => number(5),
        Some(b'x' | 128..) => Some(1),
        Some(_) => return Err("bad message in pipe".into()),
    })
}

/// Read what a look has written, its length first.
fn read_answer(from: &File) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::new();
    let mut block = [0; 4096];
    loop {
        if let Some((len, answer)) = bytes.split_first_chunk() {
            let len = u32::from_le_bytes(*len) as usize;
            if answer.len() >= len {
                return Ok(answer[..len].into());
            }
        }
        match from.read(&mut block)? {
            0 => return Err("answer ends too early".into()),
            len => {
                bytes.try_reserve(len).map_err(|_| ERR_NOMEM)?;
                bytes.extend_from_slice(&block[..len]);
            }
        }
    }
}

/// Pass on each request.
fn pass_requests(connection: &File, to: &File) -> Result<(), Error> {
    let mut bytes = [0; 1 + MSIZE];
    bytes[0] = b'q';
    let mut len = 1;
    loop {
        match connection.read(&mut bytes[len..])? {
            0 => return Ok(()),
            count => len += count,
        }
        while len >= 5 {
            let wanted = 1 + ninep::msg::message_len(&bytes[1..len])?;
            if wanted > bytes.len() {
                return Err("request too large".into());
            }
            if len < wanted {
                break;
            }
            to.write(&bytes[..wanted])?;
            bytes.copy_within(wanted..len, 1);
            len -= wanted - 1;
        }
    }
}

/// Run a program that prints on `output`, and return its status.  A note to its group ends no
/// other.
fn run_to_end(path: &str, args: &[&str], output: &File) -> Result<String, Error> {
    if let Forked::Child = libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG)? {
        if let Err(err) = use_null(Some(output)) {
            libr9::exits(err.as_str())
        }
        close_but(&[]);
        libr9::exec(path, args);
        libr9::exits(libr9::last_error().as_str())
    }
    Ok(libr9::wait()?.status)
}

/// Pass on what programs print, for as long as one can print there.  Without a plumber it is lost.
fn pass_output(output: &File, to: &File) -> Result<(), Error> {
    let mut message = [0; 3 + PRINTED_MAX];
    message[0] = b'l';
    loop {
        match output.read(&mut message[3..])? {
            0 => return Ok(()),
            len => {
                message[1..3].copy_from_slice(&(len as u16).to_le_bytes());
                let _ = to.write(&message[..3 + len]);
            }
        }
    }
}

/// The files as a process sees them.
struct Files;

impl World for Files {
    fn kind(&mut self, path: &str) -> Option<FileKind> {
        let stat = libr9::path_stat(path).ok()?;
        Some(if stat.mode & DMDIR != 0 { FileKind::Dir } else { FileKind::File })
    }

    fn read(&mut self, path: &str, most: usize) -> Result<Vec<u8>, &'static str> {
        let file = File::open(path, libr9::OREAD).map_err(|_| "file can't be opened")?;
        let mut text = Vec::new();
        let mut block = [0; 4096];
        loop {
            match file.read(&mut block).map_err(|_| "file can't be read")? {
                0 => return Ok(text),
                len => {
                    text.try_reserve(len).map_err(|_| ERR_NOMEM)?;
                    text.extend_from_slice(&block[..len]);
                }
            }
            if text.len() > most {
                return Err(ERR_LONG);
            }
        }
    }
}
