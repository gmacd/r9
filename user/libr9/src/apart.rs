//! A child that has nothing in common with its parent but what is typed for it.

use core::fmt::Write;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::process::Ended;
use crate::{
    Error, Forked, OWRITE, RFFDG, RFNOTEG, RFPROC, close, exits, fork, last_error, notify, on_note,
    open, write,
};

/// The child, or 0 before there is one.
static CHILD: AtomicU64 = AtomicU64::new(0);

/// Whether an interrupt or a hangup came before that.
static IS_EARLY: AtomicBool = AtomicBool::new(false);

/// Do `f` in a child with a note group and open files of its own, and wait for its end.  Interrupts and
/// hangups that come to this process are passed on to the child's note group, from the first moment, and
/// don't end this one.  A program does this once.
pub fn run_apart(f: impl FnOnce() -> !) -> Result<Ended, Error> {
    if !on_note(pass_on) {
        return Err(last_error());
    }
    let pid = match fork(RFPROC | RFFDG | RFNOTEG)? {
        Forked::Child => {
            notify(None);
            if IS_EARLY.load(Ordering::Relaxed) {
                exits("interrupt")
            }
            f()
        }
        Forked::Parent(pid) => pid,
    };
    CHILD.store(pid, Ordering::Relaxed);
    if IS_EARLY.load(Ordering::Relaxed) {
        pass_on("interrupt");
    }
    wait_for(pid)
}

/// Wait for the child `pid`, also when a note comes or when another child ends.
pub fn wait_for(pid: u64) -> Result<Ended, Error> {
    loop {
        match crate::wait() {
            Ok(ended) if ended.pid == pid => return Ok(ended),
            Ok(_) => {}
            Err(err) if err.is_interrupted() => {}
            Err(err) => return Err(err),
        }
    }
}

/// Send `note` to the child's note group, if it is one that ends programs.  This runs in the handler of
/// notes, so it takes no memory.
fn pass_on(note: &str) -> bool {
    if !["interrupt", "hangup"].contains(&note) {
        return false;
    }
    let pid = CHILD.load(Ordering::Relaxed);
    if pid == 0 {
        IS_EARLY.store(true, Ordering::Relaxed);
        return true;
    }
    let mut path = Path { bytes: [0; 40], len: 0 };
    let _ = write!(path, "/proc/{pid}/notepg");
    let path = core::str::from_utf8(&path.bytes[..path.len]).unwrap_or("");
    if let Some(group) = open(path, OWRITE) {
        let _ = write(group, note.as_bytes());
        let _ = close(group);
    }
    true
}

struct Path {
    bytes: [u8; 40],
    len: usize,
}

impl Write for Path {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len + text.len();
        let place = self.bytes.get_mut(self.len..end).ok_or(core::fmt::Error)?;
        place.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}
