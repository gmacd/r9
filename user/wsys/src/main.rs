//! The window system: `wsys [-i program]` takes the screen, posts its files as `/srv/wsys`, and
//! ends once that is done.  `window` runs a command in a window.  With `-i` it has `/bin/program`
//! make the first windows, and does nothing, without an error, if it runs already: each login does
//! this.  `mount /srv/wsys /mnt` gives a directory for each window, by its number, where `label`
//! can be changed, and `wctl` takes `move x y`, `resize x y width height`, `top`, `bottom`, `current`, `hide`, `unhide` and
//! `delete`, and for the text `cut`, `snarf`, `paste`, `send` and `scroll`.  Beside them are `sweep`, whose read gives the `x y width height` of what is drawn
//! with the right button down, `pick`, whose read gives the number of the window that is clicked
//! with it, `drag`, whose read gives that of the window that is moved with it, and `hidden`, with
//! the number and the label of each hidden window on a line, and `groups`, with the number of each
//! window on a line, and a process of the note group that its keys send notes to.  With another
//! button the first three are empty.
//!
//! The current window, whose frame is the bright one, has the keyboard, and the mouse
//! while that is over it.  A click with the left button in another makes that the current
//! one and the highest.  The left button moves a window by its title, and the right one also by its
//! border.  The left and the middle one move an edge or a corner, which is the border there and a
//! few pixels beside it.  Two clicks on the title have the window fill the screen, but for the
//! title, and two more have it go back.
//!
//! A window that gets another size has other memory, with as much of its picture as fits.  A
//! program that draws there finds out by an error, and by its mouse.
//!
//! The keys that no program in the window reads are its console's, whose text the window
//! shows until a program draws there.  The wheel moves that text, and so do the buttons in the
//! scroll bar at its left.  While no program reads the mouse there the left button selects text.
//! `text` of a window has all its text, and `snarf` of any what was cut or copied last.
//!
//! Six processes stay.  The server answers all requests and draws the frames, and waits
//! for nothing but a request.  The others wait, and tell the server, each by a private file:
//!
//! - One shows the frames: it reads one from `frame` whenever something has changed, flips
//!   the screen, which may take until the display is done with the last frame, and says so.
//! - One each reads `/dev/mouse` and `/dev/kbd`, and writes what it gets to `mouse` and
//!   `kbd`.  When another program has such a file `wsys` says so, and goes on without it.
//!   As two processes carry them, a key typed just before a click can reach the window that
//!   was clicked.
//! - One reads `notes`, and sends each note, which a key like ^C causes, to the note group that
//!   it is for.  It sends none to that of the window system.
//! - One runs the program of `-i`, and a script when the middle or the right button goes down
//!   and no program reads the mouse there, as `starter` describes.  `start` tells it.  It has the
//!   name space and the environment of the user, which the others have not.
//!
//! They are one note group.  When the server or the one that shows the frames ends, in
//! whatever way, the other gets to know, and ends the group.  Then the screen, the mouse and
//! the keyboard are free.  When both are killed together nobody ends the group.  The screen is
//! free then too, but the mouse is only once it has moved or clicked, and the keyboard only
//! once a key has been typed, as each reader ends when it cannot pass on what it got.
//! The one that sends notes and the one that runs scripts end with the server.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod starter;

use alloc::format;
use alloc::string::String;
use alloc::vec;

use libr9::screen::Pixels;
use libr9::{Error, File, Forked};
use winfs::{Memory, Pictures, Server, Surface};

const POSTED: &str = "/srv/wsys";

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// How each process is forked: with its own copy of the descriptors, to close, a name
/// space with no mounts, an empty environment, and no parent to wait for it.
const DETACHED: u64 =
    libr9::RFPROC | libr9::RFFDG | libr9::RFCNAMEG | libr9::RFCENVG | libr9::RFNOWAIT;

/// How the process that runs scripts is forked: with copies of what the user has.
const OF_USER: u64 =
    libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOWAIT;

/// The error of a mount whose server has ended.
const HUNG_UP: &str = "mount connection closed";

/// The errors of a file that one program has: that of the screen, and that of the mouse and keyboard.
const IN_USE: [&str; 2] = ["file in use", "file is in use"];

/// How often `wsys -i` tries to get such a file, and the pause between, in milliseconds.  The window
/// system that has it may be about to end, or about to answer.
const TRIES: usize = 20;
const TRY_MS: u64 = 100;

/// The least time between two frames, for a display that does not wait, and the time that
/// programs get to draw after one, before the next is composed.
const FRAME_NS: i64 = 16_000_000;
const DRAW_MS: u64 = 4;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut first = None;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'i' => first = Some(flags.value().unwrap_or_else(|| usage())),
            _ => usage(),
        }
    }
    if flags.operands().next().is_some() {
        usage()
    }
    let tries = if first.is_some() { TRIES } else { 1 };
    let pixels = when_free(tries, || {
        if first.is_some() && runs_already() {
            libr9::exits("")
        }
        Pixels::open()
    });
    let pixels = pixels.unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    if !pixels.is_shared() {
        libr9::fail("/dev/fb", "its memory cannot be attached".into())
    }
    if let Err(err) = start(pixels, first, tries) {
        libr9::fail(POSTED, err)
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("wsys [-i program]")
}

/// Do `open`, and again if the file is in use, up to `tries` times.
fn when_free<T>(tries: usize, mut open: impl FnMut() -> Result<T, Error>) -> Result<T, Error> {
    for _ in 1..tries {
        match open() {
            Err(err) if IN_USE.contains(&err.as_str()) => libr9::sleep(TRY_MS),
            result => return result,
        };
    }
    open()
}

/// Whether a window system answers.
fn runs_already() -> bool {
    libr9::change_groups(libr9::RFNAMEG).and_then(|()| mount_posted()).is_ok()
}

/// Mount what is posted on `/mnt`, which only a server that runs lets do, and only one that this user
/// can trust.
fn mount_posted() -> Result<(), Error> {
    let posted = libr9::open_post(POSTED)?;
    libr9::path_mount(&posted, "/mnt", libr9::MREPL, None)
}

/// Start the processes, in a note group of their own, so that a ^C is not for them, and post
/// the connection.  When this fails none stays: the server ends with the last use of
/// `frame`, and has this group hung up, so a failed post
/// is told while that is open.  The readers of input and the starter give up the screen, which they would keep for
/// as long as they wait.  The private files are taken out of the name space again, whose copy
/// the starter gets, which runs `first`.
fn start(pixels: Pixels, first: Option<&str>, tries: usize) -> Result<(), Error> {
    let (ours, theirs) = File::pipe()?;
    libr9::new_note_group()?;
    if let Forked::Child = libr9::fork(DETACHED)? {
        let ended = serve(theirs, pixels);
        end_group();
        libr9::exits(ended.err().unwrap_or(""))
    }
    drop(theirs);
    libr9::change_groups(libr9::RFNAMEG | libr9::RFFDG)?;
    libr9::path_mount(&ours, "/mnt", libr9::MBEFORE, Some("private"))?;
    let frames = File::open("/mnt/frame", libr9::ORDWR)?;
    let notes = File::open("/mnt/notes", libr9::OREAD)?;
    let inputs = [("/dev/mouse", "/mnt/mouse"), ("/dev/kbd", "/mnt/kbd")]
        .map(|names| open_input(names, tries));
    let start = File::open("/mnt/start", libr9::ORDWR)?;
    libr9::path_unmount(Some("/mnt"), "/mnt")?;
    if inputs[0].is_some()
        && let Err(err) = centre_mouse(&pixels)
    {
        libr9::eprintln!("wsys: /dev/mousein: {err}");
    }
    post(&ours).unwrap_or_else(|err| libr9::fail(POSTED, err));
    match libr9::fork(DETACHED) {
        Ok(Forked::Child) => {
            let kept = keep_only(&[&[frames.fd()], &pixels.fds()[..]].concat());
            let ended = kept.and_then(|()| show(&frames, &pixels));
            end_group();
            libr9::exits(ended.as_ref().err().map_or("", Error::as_str))
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => {
            let _ = libr9::path_remove(POSTED);
            return Err(err);
        }
    }
    let inputs = inputs.into_iter().flatten().map(|(from, to)| Reader::Input { from, to });
    for reader in inputs.chain([Reader::Notes(notes)]) {
        match libr9::fork(DETACHED) {
            Ok(Forked::Child) => {
                drop(pixels);
                libr9::exits(reader.run().as_ref().err().map_or("", Error::as_str))
            }
            Ok(Forked::Parent(_)) => {}
            Err(err) => libr9::eprintln!("wsys: no {}: {err}", reader.name()),
        }
    }
    match libr9::fork(OF_USER) {
        Ok(Forked::Child) => {
            drop(pixels);
            let ended = keep_only(&[start.fd()]).and_then(|()| starter::run_scripts(&start, first));
            libr9::exits(ended.as_ref().err().map_or("", Error::as_str))
        }
        Ok(Forked::Parent(_)) => {}
        Err(err) => libr9::eprintln!("wsys: no scripts: {err}"),
    }
    Ok(())
}

/// What a process that waits for something to read does with it.
enum Reader {
    /// Write what `from` gives to `to`.
    Input { from: File, to: File },
    /// Send the notes that this gives.
    Notes(File),
}

impl Reader {
    fn name(&self) -> &'static str {
        match self {
            Reader::Input { .. } => "input",
            Reader::Notes(_) => "notes",
        }
    }

    /// Do it for as long as there is something to read, with no other file open.
    fn run(&self) -> Result<(), Error> {
        match self {
            Reader::Input { from, to } => {
                keep_only(&[from.fd(), to.fd()]).and_then(|()| pass_on(from, to))
            }
            Reader::Notes(notes) => keep_only(&[notes.fd()]).and_then(|()| send_notes(notes)),
        }
    }
}

/// Open the file `from` of the machine's mouse or keyboard, and the server's file `to` for
/// what it gives.  Without them the windows work, so an error is only reported.
fn open_input((from, to): (&str, &str), tries: usize) -> Option<(File, File)> {
    let opened = when_free(tries, || File::open(from, libr9::OREAD))
        .and_then(|input| Ok((input, File::open(to, libr9::OWRITE)?)));
    opened.map_err(|err| libr9::eprintln!("wsys: {from}: {err}")).ok()
}

/// Put the mouse in the middle of the screen, so that its place is known and shown before it
/// moves.  It goes by way of the corner, as a mouse that stays where it was says nothing.
fn centre_mouse(pixels: &Pixels) -> Result<(), Error> {
    let screen = pixels.screen();
    let mouse = File::open("/dev/mousein", libr9::OWRITE)?;
    mouse.write(b"A 0 0 0")?;
    mouse.write(format!("A {} {} 0", screen.width / 2, screen.height / 2).as_bytes())
}

/// Write what each read of `from` gives to `to`, for as long as both go on.
fn pass_on(from: &File, to: &File) -> Result<(), Error> {
    let mut messages = [0; 1024];
    loop {
        match from.read(&mut messages)? {
            0 => return Ok(()),
            len => to.write(&messages[..len])?,
        }
    }
}

/// Send each note that `notes` gives, with a process whose group it is for.  When that has
/// ended nobody gets it, nor if it has no file of the window open: whoever writes to a `consctl` can
/// name any process there, and this one may send to all.
fn send_notes(notes: &File) -> Result<(), Error> {
    let own = libr9::file_number(&format!("#p/{}/noteid", libr9::own_pid()?))?;
    let connection = find_file(libr9::own_pid()?, |files| winfs::connection(files, notes.fd()))?;
    let connection = connection.ok_or("the notes are not mounted")?;
    let mut message = [0; 64];
    loop {
        let len = notes.read(&mut message)?;
        let message = core::str::from_utf8(&message[..len]).unwrap_or("");
        let mut words = message.split(' ');
        let (Some(note), Some(pid), Some(window)) = (words.next(), words.next(), words.next())
        else {
            return Ok(());
        };
        if libr9::file_number(&format!("#p/{pid}/noteid")).is_ok_and(|group| group != own)
            && let (Ok(number), Ok(window)) = (pid.parse(), window.parse())
            && let Ok(Some(())) =
                find_file(number, |files| winfs::has_open(files, window, connection).then_some(()))
        {
            let group = File::open(&format!("#p/{pid}/notepg"), libr9::OWRITE);
            let _ = group.map(|group| group.write(note.as_bytes()));
        }
    }
}

/// The first that `find` finds in what `/proc` says of the open files of the process `pid`.  It gets that
/// in pieces, each of one moment, with a first line that says nothing: the rest of one that was cut or
/// the name of the directory.
fn find_file<T>(pid: u64, find: impl Fn(&str) -> Option<T>) -> Result<Option<T>, Error> {
    let file = File::open(&format!("#p/{pid}/fd"), libr9::OREAD)?;
    let mut piece = vec![0; 8192];
    let mut start = 0;
    loop {
        let len = libr9::pread(file.fd(), &mut piece, start).ok_or_else(libr9::last_error)?;
        let last = piece[..len].iter().rposition(|&byte| byte == b'\n').unwrap_or(0);
        let found = find(&String::from_utf8_lossy(&piece[..last]));
        if found.is_some() || last == 0 {
            return Ok(found);
        }
        start += last as i64;
    }
}

/// End the other processes, three of which may be waiting for what does not come.
fn end_group() {
    let _ = libr9::own_pid()
        .and_then(|pid| File::open(&format!("#p/{pid}/notepg"), libr9::OWRITE)?.write(b"hangup"));
}

/// Close every descriptor but those in `fds`, and have 0 to 2 be `/dev/null`: a [`File`]
/// that got one of these would not be closed when it is dropped.
fn keep_only(fds: &[u64]) -> Result<(), Error> {
    let null = File::open("#c/null", libr9::ORDWR)?;
    for fd in (0..=2).filter(|fd| !fds.contains(fd)) {
        null.dup_to(fd)?;
    }
    drop(null);
    for other in (3..NFD).filter(|other| !fds.contains(other)) {
        let _ = File::from_fd(other).close();
    }
    Ok(())
}

/// Post `connection`, in place of one whose server was killed.  Where another user has posted something
/// the kernel puts this in its place, which is said if it was there just before.  A file that could not be given the descriptor
/// does not stay.
fn post(connection: &File) -> Result<(), Error> {
    let number = format!("{}", connection.fd());
    let mut other = None;
    match mount_posted() {
        Err(err) if err == HUNG_UP => libr9::path_remove(POSTED)?,
        Err(err) if err == libr9::ERR_OTHERS_POST => other = libr9::path_stat(POSTED).ok(),
        _ => {}
    }
    let posted =
        File::create(POSTED, libr9::OWRITE, libr9::DMMOUNT | 0o600)?.write(number.as_bytes());
    if posted.is_err() {
        let _ = libr9::path_remove(POSTED);
    } else if let Some(other) = other {
        libr9::eprintln!("wsys: {POSTED} was made by {}: removed", other.uid);
    }
    posted
}

/// Show each frame, until the server ends.
fn show(frames: &File, pixels: &Pixels) -> Result<(), Error> {
    let mut last = 0;
    let mut buf = [0; 32];
    while frames.read(&mut buf)? != 0 {
        pixels.show()?;
        let left = FRAME_NS - (libr9::nsec() - last);
        if left > 0 {
            libr9::sleep(left as u64 / 1_000_000);
        }
        last = libr9::nsec();
        frames.write(b"shown")?;
        libr9::sleep(DRAW_MS);
    }
    Ok(())
}

/// Answer requests until the connection ends.  This must hold nothing that could keep a
/// mount of its own files.
fn serve(connection: File, pixels: Pixels) -> Result<(), &'static str> {
    let _ = libr9::on_note(|note| note == libr9::NOTE_CLOSED_PIPE);
    keep_only(&[&[connection.fd()], &pixels.fds()[..]].concat()).map_err(|_| "no /dev/null")?;
    libr9::path_chdir("/").map_err(|_| "no root")?;
    let pid = libr9::file_number("#c/pid").map_err(|_| "no pid")?;
    let owner = libr9::own_user().map_err(|_| "no user")?;
    let screen = pixels.screen();
    let memory = Segments { pid, last: 0 };
    let server = Server::new(memory, screen.width, screen.height, &owner);
    let read = |buf: &mut [u8]| connection.read(buf).ok();
    let write = |buf: &[u8]| connection.write(buf).is_ok();
    let clock = || (libr9::nsec() / 1_000_000) as u32;
    let mouse = File::open("#i/mousein", libr9::OWRITE);
    let move_mouse = |x, y| {
        let _ = mouse.as_ref().map(|mouse| mouse.write(format!("A {x} {y}").as_bytes()));
    };
    winfs::serve(server, &mut Display(pixels), read, write, clock, move_mouse)
}

struct Display(Pixels);

impl Surface for Display {
    fn start(&mut self) {
        let _ = self.0.find_hidden();
    }

    fn row(&mut self, y: usize) -> &mut [u32] {
        self.0.row(y)
    }
}

/// Makes segments with names no other process of the host's owner uses.  The kernel takes such a name from
/// anybody else.
struct Segments {
    pid: u64,
    last: u64,
}

/// A segment of the kernel, attached.
struct Segment {
    path: String,
    /// The open directory, whose close removes the name.
    name: Option<File>,
    at: *mut u8,
    len: usize,
}

impl Memory for Segments {
    type Pictures = Segment;

    fn make(&mut self, len: usize) -> Result<Segment, &'static str> {
        self.last += 1;
        let dir = format!("#g/wsys.{}.{}", self.pid, self.last);
        make_segment(&dir, len).map_err(|err| match err.as_str() {
            "out of memory" => "no memory for the window",
            "too many segments" => "too many segments for a window",
            _ => "can't make the segment of the window",
        })
    }
}

fn make_segment(dir: &str, len: usize) -> Result<Segment, Error> {
    let name = File::create(dir, libr9::OREAD | libr9::ORCLOSE, libr9::DMDIR | 0o700)?;
    File::open(&format!("{dir}/ctl"), libr9::OWRITE)?.write(format!("size {len}").as_bytes())?;
    let path = format!("{dir}/data");
    let data = File::open(&path, libr9::ORDWR)?;
    let at = libr9::segattach(data.fd()).ok_or_else(libr9::last_error)?;
    Ok(Segment { path, name: Some(name), at, len })
}

impl Segment {
    /// The address of `len` bytes from `at` on, which must be in the segment.
    fn bytes(&self, at: usize, len: usize) -> *mut u8 {
        assert!(at <= self.len && len <= self.len - at, "outside the segment");
        self.at.wrapping_add(at)
    }
}

impl Pictures for Segment {
    fn path(&self) -> &str {
        &self.path
    }

    fn unname(&mut self) {
        self.path.clear();
        self.name = None;
    }

    fn pixels(&self, at: usize, to: &mut [u32]) {
        let from = self.bytes(at, size_of_val(to)).cast_const();
        // SAFETY: `bytes` checked that all are in the segment, which stays attached.  No
        // reference to them exists, and any bytes are pixels, also those that another
        // process is writing.  `to` is other memory.
        unsafe { core::ptr::copy_nonoverlapping(from, to.as_mut_ptr().cast(), size_of_val(to)) };
    }

    fn read(&self, at: usize, to: &mut [u8]) {
        let from = self.bytes(at, to.len()).cast_const();
        // SAFETY: as in `pixels`.
        unsafe { core::ptr::copy_nonoverlapping(from, to.as_mut_ptr(), to.len()) };
    }

    fn write(&mut self, at: usize, from: &[u8]) {
        let to = self.bytes(at, from.len());
        // SAFETY: as in `pixels`.
        unsafe { core::ptr::copy_nonoverlapping(from.as_ptr(), to, from.len()) };
    }
}

impl Drop for Segment {
    fn drop(&mut self) {
        let _ = libr9::segdetach(self.at);
    }
}
