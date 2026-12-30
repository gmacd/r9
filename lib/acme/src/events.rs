//! What happens in a window, for a program that has its `event` file open.
//!
//! A text keeps a [`Log`] of its changes while somebody is to be told of them, and nothing else
//! does: without such a program no key takes any longer.  What asks for something, as a key or a
//! request, calls [`Editor::tell_changes`] when that is done, and what buttons 2 and 3 point at
//! comes here by [`Editor::tell`] instead of being done.
//!
//! # What acme(4) leaves open
//!
//! - A change that has several parts, as those of `Edit` and of `Undo`, is told as one: all from
//!   the first part to the last is deleted, and what is there by then inserted.
//! - What takes text out and puts some in is a deletion and an insertion, in this order.  When one
//!   thing changes both the body and the tag, the body comes first.
//! - A window with the same text as another, as `Zerox` makes them, has the events of the body too,
//!   and only its own of the tag.  What the editor writes in the tag is told of as well.
//! - A text of 256 characters or more is left out of any message.
//! - A program that doesn't read can't have all memory: when [`QUEUE_MAX`] bytes wait for it, they
//!   go, and so does its hold on the window.  Its next read fails, and buttons 2 and 3 do again
//!   what they do.

use alloc::vec::Vec;
use core::ops::Range;

use edittext::{Change, NoMemory, Text};

use crate::editor::{Editor, Error, Piece, TextId, WindowId, copied};
use crate::pane::Sheet;

/// The characters from which on a text is left out of a message.
const LONG: usize = 256;

/// The most bytes that wait for a program.
pub(crate) const QUEUE_MAX: usize = 256 << 10;

/// What caused something.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Origin {
    /// A write to `body` or `tag`.
    Text = b'E' as isize,
    /// Something else that a program did.
    File = b'F' as isize,
    Keyboard = b'K' as isize,
    Mouse = b'M' as isize,
}

/// The part of a text that changes, of all its changes together.
pub(crate) struct Span {
    /// The characters in the text before.
    chars: usize,
    range: Option<Range<usize>>,
}

impl Span {
    /// Nothing of a text that is to be changed.
    pub fn new(text: &Text) -> Span {
        Span { chars: text.chars_before(text.len()), range: None }
    }

    /// Have the span also be about the next change.
    pub fn cover(&mut self, change: Change) {
        let Change { at, old, new } = change;
        let moved = |place: usize| match place {
            place if place >= at + old => place - old + new,
            place => place.min(at),
        };
        self.range = Some(match &self.range {
            Some(range) => moved(range.start).min(at)..moved(range.end).max(at + new),
            None => at..at + new,
        });
    }
}

/// A change that nobody was told of yet.
struct Logged {
    is_deletion: bool,
    /// The characters that were deleted, or that are there now.
    range: Range<usize>,
    /// What is there now, unless that is long.
    text: Vec<u8>,
}

/// The changes of a text since they were told of.
#[derive(Default)]
pub(crate) struct Log {
    list: Vec<Logged>,
    /// Whether there was no memory for one.
    is_lost: bool,
}

impl Log {
    /// Add what has changed in `text`.
    pub fn add(&mut self, text: &Text, span: Span) {
        if self.try_add(text, span).is_err() {
            self.is_lost = true;
        }
    }

    fn try_add(&mut self, text: &Text, span: Span) -> Result<(), NoMemory> {
        let Some(range) = span.range else { return Ok(()) };
        let range = whole(text, range);
        let (start, end) = (text.chars_before(range.start), text.chars_before(range.end));
        let now = text.chars_before(text.len());
        let deleted = (span.chars + (end - start)).saturating_sub(now);
        self.list.try_reserve(2)?;
        if deleted > 0 {
            let range = start..start + deleted;
            self.list.push(Logged { is_deletion: true, range, text: Vec::new() });
        }
        if end > start {
            let bytes = if end - start < LONG { copied(text.slices(range))? } else { Vec::new() };
            self.list.push(Logged { is_deletion: false, range: start..end, text: bytes });
        }
        Ok(())
    }
}

/// The characters of which `range` has a part, and those beside it that are bad bytes: these may have
/// been a part of others before.
fn whole(text: &Text, range: Range<usize>) -> Range<usize> {
    let is_bad = |at| text.char_at(at) == Some((char::REPLACEMENT_CHARACTER, 1));
    let (mut start, mut end) = (text.floor(range.start), text.floor(range.end));
    if end < range.end {
        end = text.next(end);
    }
    for _ in 0..3 {
        if start > 0 && is_bad(text.previous(start)) {
            start = text.previous(start);
        }
        if is_bad(end) {
            end = text.next(end);
        }
    }
    start..end
}

/// What button 2 was told to have pointed at, with an argument.
struct Held {
    text: TextId,
    /// Where it was clicked, and what that stands for.
    ranges: [Range<usize>; 2],
    argument: Piece,
}

/// A window whose events a program reads.
pub(crate) struct Watch {
    window: WindowId,
    queue: Vec<u8>,
    /// Whether the program didn't read, and has nothing any more, and whether that was said.
    is_lost: bool,
    is_told: bool,
    held: Option<Held>,
}

impl Watch {
    fn new(window: WindowId) -> Watch {
        Watch { window, queue: Vec::new(), is_lost: false, is_told: false, held: None }
    }

    fn lose(&mut self) {
        (self.queue, self.is_lost, self.held) = (Vec::new(), true, None);
    }

    /// Add a message, with a text in two pieces that has `count` characters.
    fn add(
        &mut self,
        origin: Origin,
        letter: u8,
        range: &Range<usize>,
        flag: u32,
        (text, count): ([&[u8]; 2], usize),
    ) {
        if self.is_lost {
            return;
        }
        let is_long = count >= LONG;
        let (text, count) = if is_long { ([&b""[..]; 2], 0) } else { (text, count) };
        let mut head = Head::default();
        let Range { start, end } = range;
        let _ = core::fmt::write(
            &mut head,
            format_args!(
                "{}{}{start} {end} {flag} {count} ",
                char::from(origin as u8),
                char::from(letter)
            ),
        );
        let len = head.len + text[0].len() + text[1].len() + 1;
        if self.queue.len() + len > QUEUE_MAX || self.queue.try_reserve(len).is_err() {
            self.lose();
            return;
        }
        self.queue.extend_from_slice(&head.bytes[..head.len]);
        text.iter().for_each(|piece| self.queue.extend_from_slice(piece));
        self.queue.push(b'\n');
    }

    fn add_log(&mut self, origin: Origin, is_tag: bool, log: &Log) {
        for Logged { is_deletion, range, text } in &log.list {
            let letter = if *is_deletion { b'D' } else { b'I' };
            let letter = if is_tag { letter.to_ascii_lowercase() } else { letter };
            let count = if *is_deletion { 0 } else { range.len() };
            self.add(origin, letter, range, 0, ([text, b""], count));
        }
        if log.is_lost {
            self.lose();
        }
    }
}

/// The start of a message: two letters and four numbers.
struct Head {
    bytes: [u8; 2 + 4 * 21],
    len: usize,
}

impl Default for Head {
    fn default() -> Head {
        Head { bytes: [0; 2 + 4 * 21], len: 0 }
    }
}

impl core::fmt::Write for Head {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len + text.len();
        self.bytes.get_mut(self.len..end).ok_or(core::fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

/// Something that a button points at.
pub(crate) struct Pointed<'a> {
    pub text: TextId,
    /// Button 2, and not 3.
    pub is_run: bool,
    /// What acme(4) has as the flag, but for that of an expansion.
    pub flag: u32,
    pub click: Option<usize>,
    /// What the button was swept over, or what the click stands for.
    pub range: Range<usize>,
    /// The argument for button 2, and where that is.
    pub argument: Option<(Piece, &'a str)>,
}

/// The flags of what buttons 2 and 3 point at.
pub(crate) const IS_OWN: u32 = 1;
pub(crate) const IS_EXPANDED: u32 = 2;
pub(crate) const IS_NAME: u32 = 4;
pub(crate) const HAS_ARGUMENT: u32 = 8;

impl Editor {
    /// Have the events of a window be kept for a program.  Only one can have them.
    pub(crate) fn watch(&mut self, id: WindowId) -> Result<(), command::Error> {
        self.desk.window(id).map_err(command::Error::from)?;
        if self.watches.iter().any(|watch| watch.window == id) {
            return Err("file in use".into());
        }
        self.watches.try_reserve(1).map_err(|_| command::ERR_NOMEM)?;
        self.watches.push(Watch::new(id));
        for text in [TextId::Tag(id), TextId::Body(id)] {
            self.desk.sheet_mut(text)?.log.get_or_insert_default();
        }
        Ok(())
    }

    /// Have buttons 2 and 3 do again what they do in a window.
    pub(crate) fn unwatch(&mut self, id: WindowId) {
        self.watches.retain(|watch| watch.window != id);
        self.end_log(id);
    }

    /// Have the texts of a window have no log if nobody is to be told of their changes.
    fn end_log(&mut self, id: WindowId) {
        if let Ok(tag) = self.desk.sheet_mut(TextId::Tag(id)) {
            tag.log = None;
        }
        let is_quiet =
            self.twins(id).is_ok_and(|mut twins| !twins.any(|twin| self.is_watched(twin)));
        if is_quiet && let Ok(body) = self.desk.sheet_mut(TextId::Body(id)) {
            body.log = None;
        }
    }

    /// Whether a program has what buttons 2 and 3 do in a window.
    pub(crate) fn is_watched(&self, id: WindowId) -> bool {
        self.watches.iter().any(|watch| watch.window == id && !watch.is_lost)
    }

    /// Tell of all changes since the last time, which `origin` caused.
    pub(crate) fn tell_changes(&mut self, origin: Origin) {
        if self.watches.is_empty() {
            return;
        }
        let Editor { desk, watches, .. } = self;
        watches.retain(|watch| desk.window(watch.window).is_ok());
        for watch in watches.iter_mut() {
            let body = desk.bodies.of(watch.window).ok().map(|body| &body.sheet);
            let tag = desk.window(watch.window).ok().map(|window| &window.tag);
            for (sheet, is_tag) in [(body, false), (tag, true)] {
                if let Some(log) = sheet.and_then(|sheet| sheet.log.as_ref()) {
                    watch.add_log(origin, is_tag, log);
                }
            }
        }
        for watch in watches.iter() {
            for text in [TextId::Tag(watch.window), TextId::Body(watch.window)] {
                if let Ok(Sheet { log: Some(log), .. }) = desk.sheet_mut(text) {
                    *log = Log::default();
                }
            }
        }
    }

    /// A window whose events have just been lost, if there is one.
    pub(crate) fn next_lost(&mut self) -> Option<WindowId> {
        let lost = self.watches.iter_mut().find(|watch| watch.is_lost && !watch.is_told)?;
        lost.is_told = true;
        let id = lost.window;
        self.end_log(id);
        Some(id)
    }

    /// Tell of what a button points at.
    pub(crate) fn tell(&mut self, pointed: Pointed) -> Result<(), Error> {
        let Pointed { text: id, is_run, flag, click, range, argument } = pointed;
        self.tell_changes(Origin::Mouse);
        let Editor { desk, watches, .. } = self;
        let Some(window) = id.window() else { return Ok(()) };
        let Some(watch) = watches.iter_mut().find(|watch| watch.window == window) else {
            return Ok(());
        };
        let text = desk.pane(id)?.into_text();
        let letter = if is_run { b'X' } else { b'L' };
        let letter =
            if matches!(id, TextId::Tag(_)) { letter.to_ascii_lowercase() } else { letter };
        let chars =
            |range: &Range<usize>| text.chars_before(range.start)..text.chars_before(range.end);
        let mut add = |range: &Range<usize>, flag| {
            let place = chars(range);
            let said = (text.slices(range.clone()), place.len());
            watch.add(Origin::Mouse, letter, &place, flag, said);
        };
        let flag = if argument.is_some() { flag | HAS_ARGUMENT } else { flag };
        let clicked = click.map_or(range.clone(), |at| at..at);
        if click.is_some() {
            add(&clicked, flag | IS_EXPANDED);
            add(&range, 0);
        } else {
            add(&range, flag);
        }
        if let Some((Piece { bytes, text, range }, place)) = &argument {
            let text = desk.pane(*text)?.into_text();
            let count = text.chars_before(range.end) - text.chars_before(range.start);
            for (said, count) in [(&bytes[..], count), (place.as_bytes(), place.chars().count())] {
                watch.add(Origin::Mouse, letter, &(0..0), 0, ([said, b""], count));
            }
        }
        watch.held =
            argument.map(|(argument, _)| Held { text: id, ranges: [clicked, range], argument });
        Ok(())
    }

    /// The argument of the last thing that button 2 was told to have pointed at, if that was
    /// `range` of `text`.
    pub(crate) fn take_argument(&mut self, text: TextId, range: &Range<usize>) -> Option<Piece> {
        let window = text.window()?;
        let watch = self.watches.iter_mut().find(|watch| watch.window == window)?;
        let held = watch.held.take_if(|held| held.text == text && held.ranges.contains(range))?;
        Some(held.argument)
    }

    /// Whether a read of the events of a window has something to give, or fails.
    pub(crate) fn has_events(&self, id: WindowId) -> bool {
        let watch = self.watches.iter().find(|watch| watch.window == id);
        watch.is_none_or(|watch| watch.is_lost || !watch.queue.is_empty())
    }

    /// The bytes that wait for the program that reads the events of a window, and nothing when that
    /// is closed.
    pub(crate) fn events(&self, id: WindowId) -> Result<&[u8], command::Error> {
        match self.watches.iter().find(|watch| watch.window == id) {
            Some(watch) if watch.is_lost => Err("events were lost, as nobody read them".into()),
            Some(watch) => Ok(&watch.queue),
            None => Ok(b""),
        }
    }

    /// Take the first `len` bytes that wait.
    pub(crate) fn take_events(&mut self, id: WindowId, len: usize) {
        if let Some(watch) = self.watches.iter_mut().find(|watch| watch.window == id) {
            watch.queue.drain(..len);
        }
    }
}
