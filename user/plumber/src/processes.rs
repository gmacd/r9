//! The processes beside the one that has the plumber, and the pipe to it.
//!
//! # What the pipe promises
//!
//! One write of up to 8 KiB goes in with no other's bytes between its own, so each message is one.
//! What each begins with says what it is:
//!
//! | First byte | Then |
//! |---|---|
//! | `q` | a request of 9P, which has its length |
//! | `l` | two bytes of length, and what a program printed |
//! | `e` | the number of a program in four bytes, two bytes of length, and its status |
//! | `x` | nothing: no request will come any more |
//! | 128 to 255 | nothing: the look with this number has an answer |
//!
//! A write that is broken off could leave half a message, after which none could be read.  So the
//! processes that get killed, which are those that look at files, write only one byte there.  Their
//! answer goes on a pipe of its own, which is read after that byte came.  By then the answer is all
//! made, and nothing that its writer still does can hang.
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
    token: u8,
    /// Where the plumber is posted.
    post: String,
}

fn handle(note: &str) -> bool {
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

/// Start the process that does `work`, with the descriptor of `connection`.
pub fn start_first(
    connection: &File,
    work: impl FnOnce() -> Result<(), Error>,
) -> Result<(), Error> {
    if let Forked::Parent(_) = libr9::fork(FIRST)? {
        return Ok(());
    }
    let _ = libr9::on_note(handle);
    let result = use_null(None)
        .and_then(|()| {
            close_but(&[connection]);
            libr9::path_chdir("/")
        })
        .and_then(|()| work());
    libr9::exits(result.err().as_ref().map_or("", Error::as_str))
}

/// Whether a plumber serves what is posted at `path`.
pub fn is_served(path: &str) -> Result<bool, Error> {
    if let Forked::Child = libr9::fork(libr9::RFPROC | libr9::RFNAMEG)? {
        let mounted = libr9::mount_plumber_at(path);
        libr9::exits(mounted.err().as_ref().map_or("", Error::as_str))
    }
    Ok(libr9::wait()?.status.is_empty())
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
    /// Start the process that passes on the requests from `connection`.
    pub fn start(connection: &File, post: &str) -> Result<Events, Error> {
        let (pipe, to) = File::pipe()?;
        start(DETACHED, &[connection, &to], || {
            let result = pass_requests(connection, &to);
            to.write(b"x")?;
            result
        })?;
        Ok(Events {
            pipe,
            to,
            bytes: [0; PIPE_LEN],
            len: 0,
            taken: 0,
            looks: Vec::new(),
            token: 0,
            post: post.into(),
        })
    }

    /// The next event, or none after `ms` milliseconds if that is given.
    pub fn next(&mut self, ms: Option<u64>) -> Result<Event<'_>, Error> {
        self.bytes.copy_within(self.taken..self.len, 0);
        self.len -= self.taken;
        self.taken = 0;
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

    /// End the look for `id`.
    pub fn kill(&mut self, id: u32) {
        if let Some(at) = self.looks.iter().position(|look| look.id == id) {
            let pid = self.looks.swap_remove(at).pid;
            let _ = File::open(&format!("#p/{pid}/ctl"), libr9::OWRITE)
                .and_then(|control| control.write(b"kill"));
        }
    }

    /// Start the program with the arguments `args`, its name first, and have its end told as that of
    /// `id`.
    pub fn run(&self, id: u32, args: &[Vec<u8>]) -> Result<(), Error> {
        let texts = args.iter().map(|arg| core::str::from_utf8(arg));
        let texts: Vec<_> =
            texts.collect::<Result<_, _>>().map_err(|_| "an argument is no text")?;
        let (name, args) = texts.split_first().ok_or("no program")?;
        let path = if name.starts_with('/') { String::from(*name) } else { format!("/bin/{name}") };
        let flags = DETACHED | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOTEG;
        start(flags, &[&self.to], || {
            let status = match libr9::mount_plumber_at(&self.post)
                .and_then(|()| run_to_end(&path, args, &self.to))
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
        let has_windows = libr9::path_stat(SERVER).is_ok();
        let _ = start(DETACHED | libr9::RFNOTEG, &[], || {
            if has_windows {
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

/// Run a program, pass on what it prints, and return its status.
fn run_to_end(path: &str, args: &[&str], to: &File) -> Result<String, Error> {
    let (output, from) = File::pipe()?;
    start(DETACHED, &[&output, to], || pass_output(&output, to))?;
    if let Forked::Child = libr9::fork(libr9::RFPROC | libr9::RFFDG)? {
        if let Err(err) = use_null(Some(&from)) {
            libr9::exits(err.as_str())
        }
        close_but(&[]);
        libr9::exec(path, args);
        libr9::exits(libr9::last_error().as_str())
    }
    drop((output, from));
    Ok(libr9::wait()?.status)
}

/// Pass on what a program prints, for as long as somebody can print there.
fn pass_output(output: &File, to: &File) -> Result<(), Error> {
    let mut message = [0; 3 + PRINTED_MAX];
    message[0] = b'l';
    loop {
        match output.read(&mut message[3..])? {
            0 => return Ok(()),
            len => {
                message[1..3].copy_from_slice(&(len as u16).to_le_bytes());
                to.write(&message[..3 + len])?;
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
