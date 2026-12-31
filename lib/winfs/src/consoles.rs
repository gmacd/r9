//! What waits at the consoles of the windows, and what the programs there have asked for.
//! The text itself is in each window's [`Terminal`](wintext::Terminal).
//!
//! What a program prints is in the text at once.  Once a window was given more than
//! [`FRAME_TEXT`] since the last frame, the reply to a write waits for the next, so a program
//! that prints without end gets no further than the screen does, and leaves time for input.
//!
//! What is typed after a key that sends a note is for whoever is there once the note has come.
//! So the reads of a window wait from when its note is queued until that is sent, which the
//! process that sends them says by its next read of `notes`.  They do not wait while nobody has
//! `notes` open, nor for a note that was dropped.
//!
//! A read that waits when a note is given to the sender may be of a process that the note is
//! for.  That process flushes it, but the flush can come after the sender's next read.  So such a
//! read is passed over, and what is typed is for the reads that come later.  One that is not
//! flushed is of a process in another note group, and once [`FLUSH_MS`] are over it is as any
//! other.  There is no timer for that: it gets what was typed with the first request after them.
//!
//! A process has one request at a time, so the kernel's 64 processes, all at consoles, stay below
//! [`WAITING_MAX`].  Only a client that is no mount of this kernel gets there.  More of its writes
//! are answered at once then, and more of its reads fail.

use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use input::ERR_SMALL;
use ninep::msg::R;
use wintext::Note;

use crate::Memory;
use crate::desk::{Desk, ERR_GONE};
use crate::inputs::ERR_CLOSED;
use crate::server::put;

/// The most reads and writes of `cons` that wait, in all windows together.  With what
/// else can wait they leave room in the 256 requests that the
/// kernel can have unanswered.
pub(crate) const WAITING_MAX: usize = 128;

/// The bytes that a window takes for a frame before a write waits.
pub(crate) const FRAME_TEXT: usize = 16 * 1024;

/// The most notes that wait to be sent.  Any more are dropped.
const NOTES_MAX: usize = 32;

/// How long after a note was sent, in milliseconds, the reads from before it are passed over.
pub(crate) const FLUSH_MS: u32 = 1000;

/// Room for a note, a pid and a window, as a read gives them.
const NOTE_LEN: usize = 48;

const ERR_MESSAGE: &str = "bad console control message";
const ERR_NOPID: &str = "notegroup needs a pid in a window";
const ERR_READS: &str = "too many reads of consoles wait";
const ERR_READER: &str = "file in use";

/// A read whose reply waits.
struct Read {
    tag: u16,
    fid: u32,
    count: usize,
    /// It waited when a note was given to the sender, and a flush of it may come.
    is_noted: bool,
}

/// A write that was done, and whose reply waits.
struct Write {
    tag: u16,
    count: u32,
}

#[derive(Default)]
struct Console {
    /// The process whose note group gets the notes of the keys.
    group: Option<u64>,
    /// The fids of `consctl` that hold it raw.
    raw: Vec<u32>,
    /// The fids of `consctl` that name a program with something to save, and a process of it.
    savers: Vec<(u32, u64)>,
    reads: VecDeque<Read>,
    writes: Vec<Write>,
    /// The bytes written since the last frame.
    taken: usize,
    /// When the last note was sent.
    noted: u32,
}

impl Console {
    /// The read that is to be answered next, at `time`.
    fn next_read(&mut self, time: u32) -> Option<Read> {
        let is_over = time.wrapping_sub(self.noted) >= FLUSH_MS;
        let at = self.reads.iter().position(|read| is_over || !read.is_noted)?;
        self.reads.remove(at)
    }

    /// Have no flush be expected.
    fn forget_notes(&mut self) {
        self.reads.iter_mut().for_each(|read| read.is_noted = false);
    }

    fn answer_writes(&mut self, out: &mut Vec<u8>) {
        for Write { tag, count } in self.writes.drain(..) {
            put(tag, &R::Write { count }, out);
        }
    }

    fn fail_reads(&mut self, name: &str, is_one: impl Fn(&Read) -> bool, out: &mut Vec<u8>) {
        self.reads.retain(|read| {
            let is_kept = !is_one(read);
            if !is_kept {
                put(read.tag, &R::Error { name }, out);
            }
            is_kept
        });
    }
}

/// A note to send.
#[derive(PartialEq, Eq)]
struct Queued {
    /// The window whose key it is of.
    window: u32,
    /// The process whose group it is for.
    pid: u64,
    note: Note,
}

/// The consoles of all windows.
#[derive(Default)]
pub(crate) struct Consoles {
    windows: BTreeMap<u32, Console>,
    notes: VecDeque<Queued>,
    /// Somebody has `notes` open.
    has_sender: bool,
    /// The tag of the read of `notes`, when it waits.
    sender: Option<u16>,
    /// The window of the note that the last read of `notes` gave, until the next one.
    sending: Option<u32>,
    /// The time of the request that is being answered, in milliseconds.
    time: u32,
}

impl Consoles {
    pub fn set_time(&mut self, time: u32) {
        self.time = time;
    }

    pub fn add(&mut self, window: u32) {
        self.windows.insert(window, Console::default());
    }

    /// Forget `window`, and answer all that waits there.
    pub fn remove(&mut self, window: u32, out: &mut Vec<u8>) {
        if let Some(mut console) = self.windows.remove(&window) {
            console.answer_writes(out);
            console.fail_reads(ERR_GONE, |_| true, out);
        }
    }

    fn console(&mut self, window: u32) -> Result<&mut Console, &'static str> {
        self.windows.get_mut(&window).ok_or(ERR_GONE)
    }

    /// The `fid` of `cons` or `consctl` is closed: its reads fail, it holds nothing raw,
    /// and names no program.
    pub fn close<M: Memory>(
        &mut self,
        window: u32,
        fid: u32,
        desk: &mut Desk<M>,
        out: &mut Vec<u8>,
    ) {
        if let Ok(console) = self.console(window) {
            console.fail_reads(ERR_CLOSED, |read| read.fid == fid, out);
            let _ = console.set_raw(window, fid, false, desk);
            console.savers.retain(|&(holder, _)| holder != fid);
        }
    }

    /// The number of reads and writes that wait.
    fn waiting(&self) -> usize {
        self.windows.values().map(|console| console.reads.len() + console.writes.len()).sum()
    }

    /// Have a read of up to `count` bytes, which is not 0, wait for
    /// [`answer`](Consoles::answer), which comes after each request.
    pub fn read(
        &mut self,
        window: u32,
        tag: u16,
        fid: u32,
        count: usize,
    ) -> Result<(), &'static str> {
        let is_full = self.waiting() >= WAITING_MAX;
        let console = self.console(window)?;
        if is_full {
            return Err(ERR_READS);
        }
        console.reads.push_back(Read { tag, fid, count, is_noted: false });
        Ok(())
    }

    /// The number of each window on a line, those made first first, and the process whose note
    /// group gets its notes, if it has one.  A line more for each program there that saves
    /// something has a process of that.
    pub fn group_list(&self) -> String {
        let mut list = String::new();
        for (window, console) in &self.windows {
            let group = console.group.map(|pid| format!(" {pid}")).unwrap_or_default();
            list += &format!("{window}{group}\n");
            list.extend(console.savers.iter().map(|(_, pid)| format!("{window} {pid}\n")));
        }
        list
    }

    /// Print `data`, and return whether the write is to be answered now.
    pub fn write<M: Memory>(
        &mut self,
        window: u32,
        tag: u16,
        data: &[u8],
        desk: &mut Desk<M>,
    ) -> Result<bool, &'static str> {
        let is_full = self.waiting() >= WAITING_MAX;
        let console = self.console(window)?;
        desk.change_terminal(window, |terminal| terminal.write(data))?;
        console.taken = console.taken.saturating_add(data.len());
        if console.taken <= FRAME_TEXT || is_full {
            return Ok(true);
        }
        console.writes.push(Write { tag, count: data.len() as u32 });
        Ok(false)
    }

    /// Do what `message` to `consctl`, open as `fid`, asks.
    pub fn control<M: Memory>(
        &mut self,
        window: u32,
        fid: u32,
        message: &str,
        desk: &mut Desk<M>,
    ) -> Result<(), &'static str> {
        let console = self.console(window)?;
        match message.trim_ascii() {
            "rawon" => console.set_raw(window, fid, true, desk),
            "rawoff" => console.set_raw(window, fid, false, desk),
            "notegroup" => Err(ERR_NOPID),
            message => {
                let (word, pid) = message.split_once(' ').ok_or(ERR_MESSAGE)?;
                let pid = pid.trim_ascii();
                let is_number = pid.bytes().all(|b| b.is_ascii_digit());
                let pid = pid.parse().ok().filter(|_| is_number).ok_or(ERR_MESSAGE)?;
                match word {
                    "notegroup" => console.group = Some(pid),
                    "saves" => {
                        console.savers.retain(|&(holder, _)| holder != fid);
                        console.savers.push((fid, pid));
                    }
                    _ => return Err(ERR_MESSAGE),
                }
                Ok(())
            }
        }
    }

    /// Do what the character `key`, typed in `window`, does.
    pub fn type_key<M: Memory>(&mut self, window: u32, key: char, desk: &mut Desk<M>) {
        if let Ok(Some(note)) = desk.change_terminal(window, |terminal| terminal.type_key(key)) {
            self.send(window, note);
        }
    }

    /// Have `note` sent to the group that asked for the notes of `window`, if one did.
    pub fn send(&mut self, window: u32, note: Note) {
        if let Some(pid) = self.windows.get(&window).and_then(|console| console.group)
            && self.notes.len() < NOTES_MAX
        {
            let queued = Queued { window, pid, note };
            if !self.notes.contains(&queued) {
                self.notes.push_back(queued);
            }
        }
    }

    /// `notes` is opened, which it can be once at a time.
    pub fn open_notes(&mut self) -> Result<(), &'static str> {
        if core::mem::replace(&mut self.has_sender, true) { Err(ERR_READER) } else { Ok(()) }
    }

    /// `notes` is closed: its read fails, and no note holds up a window.
    pub fn close_notes(&mut self, out: &mut Vec<u8>) {
        (self.has_sender, self.sending) = (false, None);
        self.windows.values_mut().for_each(Console::forget_notes);
        if let Some(tag) = self.sender.take() {
            put(tag, &R::Error { name: ERR_CLOSED }, out);
        }
    }

    /// Have the read with `tag` of `notes`, which one at a time can, wait for one.  The note
    /// that the last read gave is sent.
    pub fn read_note(&mut self, tag: u16, count: usize) -> Result<(), &'static str> {
        if self.sender.is_some() {
            return Err(ERR_READER);
        }
        if count < NOTE_LEN {
            return Err(ERR_SMALL);
        }
        self.sender = Some(tag);
        if let Some(console) = self.sending.take().and_then(|sent| self.windows.get_mut(&sent)) {
            console.noted = self.time;
        }
        Ok(())
    }

    /// Reply to the reads that there is something for now.
    pub fn answer<M: Memory>(&mut self, desk: &mut Desk<M>, out: &mut Vec<u8>) {
        for (&window, console) in &mut self.windows {
            let is_its = |queued: &Queued| queued.window == window;
            if self.has_sender && (self.sending == Some(window) || self.notes.iter().any(is_its)) {
                continue;
            }
            while desk.window(window).is_ok_and(|window| window.terminal().is_ready())
                && let Some(read) = console.next_read(self.time)
            {
                let mut data = vec![0; read.count];
                let taken = desk.change_terminal(window, |terminal| terminal.take(&mut data));
                let len = taken.ok().flatten().unwrap_or(0);
                put(read.tag, &R::Read { data: &data[..len] }, out);
            }
        }
        if let Some(tag) = self.sender
            && let Some(Queued { window, pid, note }) = self.notes.pop_front()
        {
            let note = match note {
                Note::Interrupt => "interrupt",
                Note::Hangup => "hangup",
            };
            put(tag, &R::Read { data: format!("{note} {pid} {window}").as_bytes() }, out);
            (self.sender, self.sending) = (None, Some(window));
            let console = self.windows.get_mut(&window);
            let reads = console.into_iter().flat_map(|console| &mut console.reads);
            reads.for_each(|read| read.is_noted = true);
        }
    }

    /// Whether a write waits for a frame.
    pub fn is_due(&self) -> bool {
        self.windows.values().any(|console| !console.writes.is_empty())
    }

    /// A frame has all that was written: go on with the writes that waited for it.
    pub fn go_on(&mut self, out: &mut Vec<u8>) {
        for console in self.windows.values_mut() {
            console.taken = 0;
            console.answer_writes(out);
        }
    }

    /// Forget the request `tag`, if it waits.  A read has taken nothing.  A write was done, so
    /// it is answered as such.
    pub fn flush(&mut self, tag: u16, out: &mut Vec<u8>) {
        self.sender = self.sender.filter(|&sender| sender != tag);
        for console in self.windows.values_mut() {
            console.reads.retain(|read| read.tag != tag);
            if let Some(at) = console.writes.iter().position(|write| write.tag == tag) {
                let Write { count, .. } = console.writes.remove(at);
                put(tag, &R::Write { count }, out);
            }
        }
    }

    /// Forget all requests.
    pub fn forget_requests(&mut self) {
        self.sender = None;
        for console in self.windows.values_mut() {
            console.reads.clear();
            console.writes.clear();
        }
    }
}

impl Console {
    /// Have `fid` hold the terminal of `window` raw, or no more, as `is_raw` says.
    fn set_raw<M: Memory>(
        &mut self,
        window: u32,
        fid: u32,
        is_raw: bool,
        desk: &mut Desk<M>,
    ) -> Result<(), &'static str> {
        let terminal = desk.terminal_mut(window)?;
        match self.raw.iter().position(|&holder| holder == fid) {
            None if is_raw => {
                self.raw.push(fid);
                terminal.hold_raw();
            }
            Some(at) if !is_raw => {
                self.raw.swap_remove(at);
                terminal.end_raw();
            }
            _ => {}
        }
        Ok(())
    }
}
