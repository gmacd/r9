//! A child that has nothing in common with its parent but what is typed for it.

use alloc::format;
use core::fmt::Write;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::process::Ended;
use crate::{
    Error, File, Forked, OREAD, OWRITE, RFFDG, RFNOTEG, RFPROC, change_groups, close, exits, fork,
    is_host_owner, last_error, notify, on_note, open, own_pid, process, write,
};

/// The child, or 0 before there is one.
static CHILD: AtomicU64 = AtomicU64::new(0);

/// Whether an interrupt or a hangup came before that.
static IS_EARLY: AtomicBool = AtomicBool::new(false);

/// Which of [`NOTES`] came.
static CAME: [AtomicBool; 2] = [const { AtomicBool::new(false) }; 2];

/// The notes that are passed on.
const NOTES: [&str; 2] = ["interrupt", "hangup"];

/// Do `f` in a child with a note group and open files of its own, and wait for its end.  Interrupts and
/// hangups that come to this process are passed on to the child's note group, from the first moment, and
/// don't end this one.  A program does this once.
///
/// When the host's owner runs this at a console, interrupts come only here meanwhile, and not to the caller: a shell
/// that got two of them would no longer wait, and read what is typed for the child.
pub fn run_apart(f: impl FnOnce() -> !) -> Result<Ended, Error> {
    if !on_note(pass_on) {
        return Err(last_error());
    }
    let caller = take_console();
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
    let ended = wait_for(pid);
    if let Some(caller) = caller {
        give_back(caller, ended.as_ref().is_ok_and(|ended| ended.status.contains(NOTES[0])));
    }
    ended
}

/// Have the interrupts of the console come to this process alone, in a note group of its own, and return the
/// parent, which had them.  Nothing changes if descriptor 0 is no console, if the parent is in another group, or if
/// this isn't the host's owner, who alone can pass a note on to another user.
fn take_console() -> Option<u64> {
    let is_console = core::mem::ManuallyDrop::new(File::from_fd(0)).is_console();
    if !is_console || !is_host_owner().unwrap_or(false) {
        return None;
    }
    let own = own_pid().ok()?;
    let parent = process(own).ok()??.parent;
    let group = |pid| {
        let mut id = [0; 24];
        let len = File::open(&format!("/proc/{pid}/noteid"), OREAD)?.read(&mut id)?;
        Ok::<_, Error>((id, len))
    };
    if group(own).ok()? != group(parent).ok()? {
        return None;
    }
    let console = File::open("/dev/consctl", OWRITE).ok()?;
    change_groups(RFNOTEG).ok()?;
    let _ = console.write(format!("notegroup {own}").as_bytes());
    Some(parent)
}

/// Have the interrupts go to the group of `caller` again, and send it those notes that would have ended it too: a
/// hangup that came, and an interrupt if that ended the child.
fn give_back(caller: u64, is_interrupted: bool) {
    let _ = File::open("/dev/consctl", OWRITE)
        .and_then(|console| console.write(format!("notegroup {caller}").as_bytes()));
    for ((note, came), is_due) in NOTES.iter().zip(&CAME).zip([is_interrupted, true]) {
        if is_due && came.load(Ordering::Relaxed) {
            let _ = File::open(&format!("/proc/{caller}/notepg"), OWRITE)
                .and_then(|group| group.write(note.as_bytes()));
        }
    }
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
    let Some(which) = NOTES.iter().position(|known| *known == note) else { return false };
    CAME[which].store(true, Ordering::Relaxed);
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
