//! What the file servers share: the process that serves, its post in `/srv`, and the
//! clock.

use alloc::format;

use crate::{Error, File, Forked, TIME, fork, path_chdir, path_remove, pread, syscall};

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// Close every descriptor from `first` on.
pub(crate) fn close_from(first: u64) {
    for fd in first..NFD {
        let _ = File::from_fd(fd).close();
    }
}

/// How a server is forked: with its own copy of the descriptors, to close, a
/// name space with no mounts, an empty environment, a note group that no console
/// interrupts, and no parent to wait for it.
const SERVER: u64 = syscall::RFPROC
    | syscall::RFFDG
    | syscall::RFCNAMEG
    | syscall::RFCENVG
    | syscall::RFNOTEG
    | syscall::RFNOWAIT;

/// Start a process that runs `serve` with one end of a connection, and exits with its
/// error, and return the other end.
///
/// The kernel closes the server's end of the pipe when nothing is mounted from it and it
/// is not posted, so the server must hold nothing that could keep a mount, its own among
/// them: it has a fresh name space and environment, `/` as its directory, and no
/// descriptors but the connection and those in `keep`.  The end may come before the last
/// reply is written, and that is not fatal.
pub fn start_server(
    keep: &[u64],
    serve: impl FnOnce(&File) -> Result<(), &'static str>,
) -> Result<File, Error> {
    let (ours, theirs) = File::pipe()?;
    if let Forked::Parent(_) = fork(SERVER)? {
        return Ok(ours);
    }
    let _ = crate::on_note(|note| note == syscall::NOTE_CLOSED_PIPE);
    for other in (0..NFD).filter(|other| *other != theirs.fd() && !keep.contains(other)) {
        let _ = File::from_fd(other).close();
    }
    core::mem::forget(ours);
    if let Err(err) = path_chdir("/") {
        crate::exits(err.as_str())
    }
    crate::exits(serve(&theirs).err().unwrap_or(""))
}

/// Post the connection `server` as the file `name` in `/srv`, for mounts only, by those whom `perm`
/// allows.  Everybody may be only where the server tells its users apart.  A file that could not be
/// given the descriptor does not stay.
pub fn post_server(server: &File, name: &str, perm: u32) -> Result<(), Error> {
    let path = format!("/srv/{name}");
    let number = format!("{}", server.fd());
    let posted =
        File::create(&path, syscall::OWRITE, crate::DMMOUNT | perm)?.write(number.as_bytes());
    if posted.is_err() {
        let _ = path_remove(&path);
    }
    posted
}

/// The time of the console's device, in seconds since the start of 1970, as files have it.
/// When it cannot be read the time stands still, from 0 on.
pub struct Clock {
    file: Option<File>,
    last: u32,
}

impl Clock {
    pub fn open() -> Clock {
        Clock { file: File::open(TIME, syscall::OREAD).ok(), last: 0 }
    }

    pub fn now(&mut self) -> u32 {
        self.last = self.read().unwrap_or(self.last);
        self.last
    }

    fn read(&self) -> Option<u32> {
        let mut buf = [0; 128];
        let len = pread(self.file.as_ref()?.fd(), &mut buf, 0)?;
        let text = core::str::from_utf8(&buf[..len]).ok()?;
        text.split_ascii_whitespace().next()?.parse().ok()
    }
}
