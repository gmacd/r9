//! What the machine's mouse and keyboard do, given to the windows.
//!
//! The keys are those of the current window.  When another becomes the current one, the
//! last is told that no key is down, and the new one which are.  The characters for a window
//! where no program reads them are its console's.
//!
//! While no button is down the mouse is the current window's, where that is the highest
//! under it and shows its picture.  From a press to the last release it stays with the
//! window that had it then, wherever it goes, or with none.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use input::{ERR_SMALL, Key, Keyboard, MESSAGES_LEN, MOUSE_LEN, Mouse, Pointer};

use crate::area::Rect;
use crate::desk::ERR_GONE;

/// How often programs may move the mouse after each key and each press or release of a button.
/// One that did so again and again would keep the user from every other window.
pub(crate) const MOVES_MAX: u32 = 4;

/// The Shift key among those that are down.
const SHIFT: char = '\u{f016}';

const ERR_READING: &str = "a read of the file waits already";
pub(crate) const ERR_CLOSED: &str = "file was closed";

/// The file that a program reads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Source {
    Mouse,
    Keyboard,
}

/// What one window was told, and what of it nobody has read.
#[derive(Default)]
struct Queues {
    mouse: Mouse,
    keyboard: Keyboard,
}

impl Queues {
    /// Put the next messages of `source` in `data`, no more than `count` bytes, and return
    /// whether there was one.
    fn take(
        &mut self,
        source: Source,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<bool, &'static str> {
        match source {
            Source::Mouse if count < MOUSE_LEN => Err(ERR_SMALL),
            Source::Mouse => {
                let message = self.mouse.take_message();
                data.extend(message.iter().flatten());
                Ok(message.is_some())
            }
            Source::Keyboard if self.keyboard.is_ready() => {
                data.resize(count.min(MESSAGES_LEN), 0);
                let len = self.keyboard.take(data)?.unwrap_or(0);
                data.truncate(len);
                Ok(true)
            }
            Source::Keyboard => Ok(false),
        }
    }
}

/// A read whose reply waits.
struct Read {
    tag: u16,
    window: u32,
    source: Source,
    count: usize,
}

/// The reply to a read that waited: its tag, and what it gives.
pub(crate) type Reply<'a> = (u16, Result<&'a [u8], &'static str>);

/// The machine's mouse and keyboard, and those of each window.
#[derive(Default)]
pub(crate) struct Inputs {
    windows: BTreeMap<u32, Box<Queues>>,
    pointer: Pointer,
    /// The window that has the mouse.
    holder: Option<u32>,
    /// How often programs have moved the mouse since the user did something.
    moves: u32,
    /// The keys that are down, and the window that has them.
    keys: String,
    current: Option<u32>,
    reads: Vec<Read>,
}

impl Inputs {
    pub fn add(&mut self, window: u32) {
        self.windows.insert(window, Box::default());
    }

    /// Forget `window`, and fail its reads.
    pub fn remove(&mut self, window: u32, reply: impl FnMut(Reply)) {
        self.windows.remove(&window);
        self.fail_reads(|read| read.window == window, ERR_GONE, reply);
        if self.holder == Some(window) {
            self.holder = None;
        }
    }

    /// Where the mouse is and what is pressed.
    pub fn pointer(&self) -> Pointer {
        self.pointer
    }

    /// Have the mouse be as `now` says, and `under` be the window whose picture is there
    /// and that would have it.
    pub fn point(&mut self, now: Pointer, under: Option<u32>, area: impl Fn(u32) -> Option<Rect>) {
        if self.pointer.held() == 0 {
            self.holder = under;
        }
        if self.pointer.held() != now.held() {
            self.moves = 0;
        }
        self.pointer = Pointer { buttons: now.held(), ..now };
        let Some(window) = self.holder else { return };
        if let (Some(queues), Some(area)) = (self.windows.get_mut(&window), area(window)) {
            queues.mouse.put(Pointer { x: now.x - area.left, y: now.y - area.top, ..now });
        }
    }

    /// Give the mouse to `window`, whose picture is at `area`, with all that `kept` has.
    pub fn give_mouse(&mut self, window: u32, area: Rect, kept: &mut Mouse) {
        self.holder = Some(window);
        let Some(queues) = self.windows.get_mut(&window) else { return };
        while let Some(then) = kept.take() {
            queues.mouse.put(Pointer { x: then.x - area.left, y: then.y - area.top, ..then });
        }
    }

    /// Tell a program that reads `mouse` of `window` that the window has another size.
    pub fn resize(&mut self, window: u32) {
        if let Some(queues) = self.windows.get_mut(&window) {
            queues.mouse.resize();
        }
    }

    /// Whether a program has `mouse` of `window` open.
    pub fn has_mouse_open(&self, window: u32) -> bool {
        self.windows.get(&window).is_some_and(|queues| queues.mouse.is_open())
    }

    /// Take the mouse from the window that has it, until all buttons are up.
    pub fn free_mouse(&mut self) {
        if let Some(window) = self.holder {
            self.take_mouse(window);
        }
    }

    /// Take the mouse from `window` until all buttons are up, if it has it.
    pub fn take_mouse(&mut self, window: u32) {
        if self.holder == Some(window) {
            self.holder = None;
            if let Some(queues) = self.windows.get_mut(&window) {
                queues.mouse.release(self.pointer.ms);
            }
        }
    }

    /// Whether a program in `window`, the current one, may move the mouse, which counts as once.
    pub fn may_move(&mut self, window: u32) -> bool {
        let is_its = self.pointer.held() == 0 || self.holder == Some(window);
        let may = is_its && self.moves < MOVES_MAX;
        self.moves += u32::from(may);
        may
    }

    /// The window that has the mouse, if no program there reads it.
    pub fn unread_mouse(&self) -> Option<u32> {
        self.holder.filter(|id| self.windows.get(id).is_some_and(|q| !q.mouse.is_open()))
    }

    /// Whether the Shift key is down.
    pub fn has_shift(&self) -> bool {
        self.keys.contains(SHIFT)
    }

    /// Do what `messages` of the keyboard say, all of them or, when one is wrong, none.
    /// `type_key` gets the characters for a window where no program reads the keyboard.
    pub fn press(
        &mut self,
        messages: &[u8],
        mut type_key: impl FnMut(u32, char),
    ) -> Result<(), &'static str> {
        let mut left = Key::parse(messages)?.1;
        while !left.is_empty() {
            left = Key::parse(left)?.1;
        }
        self.moves = 0;
        left = messages;
        while !left.is_empty() {
            let (key, after) = Key::parse(left)?;
            left = after;
            if let Key::Down(keys) | Key::Up(keys) = key {
                self.keys.clear();
                self.keys.push_str(keys);
            }
            if let Some(id) = self.current
                && let Some(queues) = self.windows.get_mut(&id)
                && let Some(typed) = queues.keyboard.write(key)
            {
                type_key(id, typed);
            }
        }
        Ok(())
    }

    /// Let go of all keys, as those of a keyboard that is gone.
    pub fn release_keys(&mut self) {
        self.keys.clear();
        if let Some(queues) = self.current.and_then(|id| self.windows.get_mut(&id)) {
            queues.keyboard.release();
        }
    }

    /// Give the keys to `current` from now on.
    pub fn follow(&mut self, current: Option<u32>) {
        if self.current == current {
            return;
        }
        if let Some(queues) = self.current.and_then(|id| self.windows.get_mut(&id)) {
            queues.keyboard.release();
        }
        self.current = current;
        if let Some(queues) = current.and_then(|id| self.windows.get_mut(&id))
            && !self.keys.is_empty()
        {
            queues.keyboard.write(Key::Up(&self.keys));
        }
    }

    /// Have a program read `source` of `window`, which one at a time can.
    pub fn open(&mut self, window: u32, source: Source) -> Result<(), &'static str> {
        let queues = self.windows.get_mut(&window).ok_or(ERR_GONE)?;
        match source {
            Source::Mouse => queues.mouse.open(),
            Source::Keyboard => queues.keyboard.open(),
        }
    }

    /// The program that read `source` of `window` does so no more.
    pub fn close(&mut self, window: u32, source: Source, reply: impl FnMut(Reply)) {
        if let Some(queues) = self.windows.get_mut(&window) {
            match source {
                Source::Mouse => queues.mouse.close(),
                Source::Keyboard => queues.keyboard.close(),
            }
        }
        let is_its = |read: &Read| read.window == window && read.source == source;
        self.fail_reads(is_its, ERR_CLOSED, reply);
    }

    /// Put what a read of up to `count` bytes gives in `data`, and return whether there was
    /// anything.
    pub fn read(
        &mut self,
        window: u32,
        source: Source,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<bool, &'static str> {
        if self.reads.iter().any(|read| read.window == window && read.source == source) {
            return Err(ERR_READING);
        }
        let queues = self.windows.get_mut(&window).ok_or(ERR_GONE)?;
        if count == 0 { Ok(true) } else { queues.take(source, count, data) }
    }

    /// Have the read with `tag`, which [`read`](Inputs::read) had nothing for, wait.
    pub fn wait(&mut self, tag: u16, window: u32, source: Source, count: usize) {
        self.reads.push(Read { tag, window, source, count });
    }

    /// Forget the read with `tag`, if it waits.  It has taken nothing.
    pub fn flush(&mut self, tag: u16) {
        self.reads.retain(|read| read.tag != tag);
    }

    /// Forget all reads.
    pub fn forget_reads(&mut self) {
        self.reads.clear();
    }

    /// Reply to the reads that there is something for now.
    pub fn answer(&mut self, mut reply: impl FnMut(Reply)) {
        let mut data = Vec::new();
        self.reads.retain(|read| {
            let Some(queues) = self.windows.get_mut(&read.window) else { return false };
            data.clear();
            match queues.take(read.source, read.count, &mut data) {
                Ok(false) => return true,
                Ok(true) => reply((read.tag, Ok(&data))),
                Err(err) => reply((read.tag, Err(err))),
            }
            false
        });
    }

    fn fail_reads(
        &mut self,
        is_one: impl Fn(&Read) -> bool,
        err: &'static str,
        mut reply: impl FnMut(Reply),
    ) {
        self.reads.retain(|read| {
            let is_kept = !is_one(read);
            if !is_kept {
                reply((read.tag, Err(err)));
            }
            is_kept
        });
    }
}
