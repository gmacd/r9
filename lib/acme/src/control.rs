//! What programs do with a window by its files `addr`, `data`, `xdata`, `ctl`, `body`, `tag` and
//! `event`, whatever carries their requests.
//!
//! # What acme(4) leaves open
//!
//! - The address is 0 at first.  It belongs to the window, whoever opens the files, and stays at
//!   its text when that changes.  In an address that is written, dot is the address of before, and
//!   there is no mark.
//! - The limit of `limit=addr` stays at its text too, until nobody has `ctl` open and somebody
//!   opens it again.
//! - A change that is too large to be undone, and takes text away, is an error the first time, as
//!   for the user, and done the second.  What only adds text is always done.
//! - A body that programs write to has no more than [`BODY_MAX`] bytes, and a tag [`TAG_MAX`].
//! - Text that is written to `body` is in sight then, unless `noscroll` was said.  What is written
//!   to `data` at the end is only if the end was, and never after `noscroll`.
//! - After `nomark` what any program changes in the window is undone together, up to `mark` or
//!   until the user changes something there.
//! - `clean` says nothing of the window's file: `Dump` keeps the text.  `dirty` does nothing for a
//!   directory and `+Errors`, which are never saved.
//! - A window that gets another name before `menu` or `nomenu` is said has what is usual for that.
//! - `del`, `get` and `put` fail where the commands say something in `+Errors`, and so fail the first
//!   time when changes, or those of somebody else to the file, would be lost.  Only the same message
//!   for the same text and file does it then.  The user is warned all the same when it is the user
//!   who asks.
//! - A read of no bytes from `data` leaves the address, and a write of none deletes what is there.
//! - Of the messages that take long, which are `get`, `put` and all of `event`, one write can have
//!   [`LONG_MAX`].
//! - `dot=addr` leaves the text alone that the user types in, and `show` brings back a window that
//!   is out of sight.
//! - The last message of a write may lack its newline.  After one that fails the others aren't
//!   done.
//! - An event that is written back does what it says also when its flag had not the bit 1: then the
//!   command is a program, and the file is opened.  With the place of the last one that had an
//!   argument it has that argument.  What goes wrong is said in `+Errors`, as if a button had been
//!   used.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use command::{ERR_NOMEM, Error as Reason};
use edittext::{Address, AddressError, Mark};
use font::WIDTH;

use crate::editor::{Editor, Error, Task, TextId, Track, WindowId, copied};
use crate::server::{ERR_WINDOWS, WINDOWS_MAX};
use crate::session::{Files, Known, Session, lossy};
use crate::wrap::TAB;

/// The most bytes of a body and of a tag that programs write to.
pub(crate) const BODY_MAX: usize = 64 << 20;
pub(crate) const TAG_MAX: usize = 8 << 10;

/// The most messages of one write that may take long.
pub(crate) const LONG_MAX: usize = 8;

/// The commands that make a window, or one for each name.
const MAKERS: [&[u8]; 2] = [b"New", b"Zerox"];

/// The name of the font that everything is drawn in.
const FONT: &str = "fixed";

/// What programs have set for a window.
pub(crate) struct Control {
    pub window: WindowId,
    addr: Option<Track>,
    limit: Option<Track>,
    /// How many times `ctl` is open.
    pub opens: usize,
    /// Whether changes are undone together.
    is_joined: bool,
    /// Whether the window doesn't follow what is written.
    is_still: bool,
    /// The text that a program was told isn't saved, and whether by `get`, and the file that it was told has changed.
    unsaved: Option<(Mark, bool)>,
    refused: Option<Known>,
}

impl Control {
    pub fn new(window: WindowId) -> Control {
        Control {
            window,
            addr: None,
            limit: None,
            opens: 0,
            is_joined: false,
            is_still: false,
            unsaved: None,
            refused: None,
        }
    }

    /// Find out whether a program may have the text be lost.  It is an error when that isn't saved,
    /// but only once for a text as it is, and for `get` and `del` each.
    fn check_saved(&mut self, editor: &mut Editor, is_get: bool) -> Result<(), Error> {
        if !editor.is_unsaved(self.window)? {
            return Ok(());
        }
        let asked = (editor.mark(self.window)?, is_get);
        let is_told = self.unsaved.replace(asked) == Some(asked);
        if is_told { Ok(()) } else { Err(Error::Unsaved(self.window)) }
    }

    fn delete(&mut self, editor: &mut Editor) -> Result<(), Error> {
        if editor.twins(self.window)?.nth(1).is_none() {
            self.check_saved(editor, false)?;
        }
        editor.close(self.window)
    }

    /// Whether a message may take long.
    pub fn is_long(line: &[u8]) -> bool {
        matches!(line.trim_ascii(), b"get" | b"put")
    }

    /// Have the address be the end of what it was, for text that belongs before a new place.
    pub fn leave_addr(&mut self, editor: &mut Editor) -> Result<(), Error> {
        let end = self.addr(editor).end;
        self.set_addr(editor, end..end)
    }

    fn body(&self) -> TextId {
        TextId::Body(self.window)
    }

    fn addr(&self, editor: &Editor) -> Range<usize> {
        self.addr.and_then(|track| editor.tracked(track).ok()).unwrap_or(0..0)
    }

    fn set_addr(&mut self, editor: &mut Editor, range: Range<usize>) -> Result<(), Error> {
        let new = editor.track(self.body(), range)?;
        if let Some(old) = self.addr.replace(new) {
            editor.untrack(old);
        }
        Ok(())
    }

    /// Have searches be in all of the text.
    pub fn end_limit(&mut self, editor: &mut Editor) {
        if let Some(limit) = self.limit.take() {
            editor.untrack(limit);
        }
    }

    /// Let go of what is kept in the text, which another window may still have.
    pub fn end(&mut self, editor: &mut Editor) {
        self.end_limit(editor);
        if let Some(addr) = self.addr.take() {
            editor.untrack(addr);
        }
    }

    /// Put `new` in place of a part of a text of the window.
    fn change(
        &self,
        editor: &mut Editor,
        text: TextId,
        range: Range<usize>,
        new: &[u8],
    ) -> Result<(), Reason> {
        let most = if matches!(text, TextId::Tag(_)) { TAG_MAX } else { BODY_MAX };
        if !new.is_empty() && editor.text(text)?.len() - range.len() + new.len() > most {
            return Err("too large".into());
        }
        if !self.is_joined {
            editor.end_group(text)?;
        }
        editor.replace(text, range, new, !self.is_still)?;
        if !self.is_joined {
            editor.end_group(text)?;
        }
        Ok(())
    }

    /// Put `new` at the end of the body or the tag.
    pub fn append(&self, editor: &mut Editor, text: TextId, new: &[u8]) -> Result<(), Reason> {
        let len = editor.text(text)?.len();
        self.change(editor, text, len..len, new)?;
        if text == self.body() && !self.is_still && !new.is_empty() {
            editor.show(text, len + new.len())?;
        }
        Ok(())
    }

    /// What `addr` says.
    pub fn said_addr(&self, editor: &Editor) -> Result<String, Reason> {
        let text = editor.text(self.body())?;
        let Range { start, end } = self.addr(editor);
        Ok(format!("{:>11} {:>11} ", text.chars_before(start), text.chars_before(end)))
    }

    /// Have the address be the one that `source` says.
    pub fn write_addr(&mut self, session: &mut Session, source: &[u8]) -> Result<(), Reason> {
        let source = source.trim_ascii();
        let address = Address::parse(source).filter(|address| address.as_bytes() == source);
        let address = address.ok_or("bad address")?;
        let Session { editor, patterns, .. } = session;
        let dot = self.addr(editor);
        let limit = self.limit.and_then(|limit| editor.tracked(limit).ok());
        let mut pane = editor.desk.pane_mut(self.body())?;
        let text = pane.text_mut();
        let limit = limit.unwrap_or(0..text.len());
        let found = text.find_address_in(&address, dot, limit, patterns);
        self.set_addr(editor, found.map_err(AddressError::as_str)?)?;
        Ok(())
    }

    /// Add up to `count` bytes from the address on to `out`, whole characters only, and have the
    /// address be after them.  They end where the address does if this `is_bounded`.
    pub fn read_data(
        &mut self,
        editor: &mut Editor,
        count: usize,
        is_bounded: bool,
        out: &mut Vec<u8>,
    ) -> Result<(), Reason> {
        let Range { start, end } = self.addr(editor);
        let text = editor.text(self.body())?;
        if count == 0 {
            return Ok(());
        }
        let end = if is_bounded { end } else { text.len() };
        let to = end.min(text.floor(start.saturating_add(count)));
        if to <= start && start < end {
            return Err("count too small for a character".into());
        }
        let pieces = text.slices(start..to);
        out.try_reserve(to - start).map_err(|_| ERR_NOMEM)?;
        pieces.iter().for_each(|piece| out.extend_from_slice(piece));
        Ok(self.set_addr(editor, to..to)?)
    }

    /// Put `new` in place of the text at the address, and have that be after it.
    pub fn write_data(&mut self, editor: &mut Editor, new: &[u8]) -> Result<(), Reason> {
        let range = self.addr(editor);
        let end = range.start + new.len();
        self.change(editor, self.body(), range, new)?;
        let _ = self.set_addr(editor, end..end);
        Ok(())
    }

    /// Do one message of `ctl`.
    pub fn command(
        &mut self,
        session: &mut Session,
        line: &[u8],
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        let id = self.window;
        let body = self.body();
        let (name, rest) = match line.iter().position(|&byte| byte == b' ') {
            Some(at) => (&line[..at], line[at..].trim_ascii()),
            None => (line, &b""[..]),
        };
        let has_value = matches!(name, b"name" | b"dump" | b"dumpdir");
        if !rest.is_empty() && !has_value {
            return Err(format!("{}: takes no argument", shown(name)).as_str().into());
        }
        let editor = &mut session.editor;
        match name {
            b"addr=dot" => self.set_addr(editor, editor.selection(body)?)?,
            b"dot=addr" => editor.set_dot(id, self.addr(editor))?,
            b"limit=addr" => {
                let limit = editor.track(body, self.addr(editor))?;
                self.end_limit(editor);
                self.limit = Some(limit);
            }
            b"clean" => editor.set_clean(id, true)?,
            b"dirty" => editor.set_clean(id, false)?,
            b"cleartag" => editor.clear_tag(id)?,
            b"del" => self.delete(editor)?,
            b"delete" => editor.close(id)?,
            b"show" => editor.show_dot(id)?,
            b"menu" => editor.set_menu(id, true)?,
            b"nomenu" => editor.set_menu(id, false)?,
            b"mark" | b"nomark" => {
                editor.end_group(body)?;
                self.is_joined = name == b"nomark";
            }
            b"scroll" | b"noscroll" => self.is_still = name == b"noscroll",
            b"name" => {
                let is_blank = |c: char| c.is_whitespace() || c.is_control();
                let name = core::str::from_utf8(rest).map_err(|_| "bad file name")?;
                if name.is_empty() || name.contains(is_blank) || name.len() > TAG_MAX / 4 {
                    return Err("bad file name".into());
                }
                editor.set_name(id, rest)?;
            }
            b"dump" => {
                editor.desk.window_mut(id)?.remake = copied([rest, b""]).map_err(Error::from)?
            }
            b"dumpdir" => {
                editor.desk.window_mut(id)?.remake_dir =
                    copied([rest, b""]).map_err(Error::from)?;
            }
            b"get" | b"put" => {
                let dir = session.directory(TextId::Tag(id));
                if name == b"put" {
                    let done = session.put_for_program(id, &dir, &mut self.refused, files);
                    return done.map_err(|fault| fault.why);
                }
                self.check_saved(&mut session.editor, true)?;
                let is_warned = session.editor.set_warned(id, true)?;
                let done = session.get(id, &dir, None, files);
                if done.is_err() {
                    session.editor.set_warned(id, is_warned)?;
                }
                done.map_err(|fault| fault.why)?;
            }
            b"" => (),
            _ => return Err(format!("{}: no such message", shown(name)).as_str().into()),
        }
        Ok(())
    }

    /// Do what an event says that a program wrote back, and return whether the editor is to end.
    pub fn act(
        &self,
        session: &mut Session,
        line: &[u8],
        files: &mut impl Files,
    ) -> Result<bool, Reason> {
        let (letter, start, end) = parsed(line).ok_or("bad event")?;
        let id = self.window;
        let text = if letter.is_ascii_uppercase() { self.body() } else { TextId::Tag(id) };
        let editor = &mut session.editor;
        let held = editor.text(text)?;
        let place = |chars: usize| held.after_chars(chars).ok_or("no such place");
        let given = place(start)?..place(end)?;
        let click = given.is_empty().then_some(given.start);
        let selection = editor.selection(text)?;
        let range = match click {
            Some(at) if selection.contains(&at) => selection,
            Some(at) => held.name_at(at),
            None => given.clone(),
        };
        let wanted = editor.piece(text, range.clone())?;
        let is_look = letter.eq_ignore_ascii_case(&b'L');
        let mut words = wanted.bytes.split(u8::is_ascii_whitespace).filter(|word| !word.is_empty());
        let is_maker = is_look || words.next().is_some_and(|name| MAKERS.contains(&name));
        let count = if is_look { 1 } else { words.count().max(1) };
        if is_maker && editor.windows().count() + count > WINDOWS_MAX {
            return Err(ERR_WINDOWS.into());
        }
        let task = if is_look {
            Some(Task::Look { wanted, click })
        } else if range.is_empty() {
            None
        } else {
            let argument = editor.take_argument(text, &given);
            let run = session.with_snarf(files, |editor, shared| {
                let run = editor.run(wanted, argument, shared);
                run.and_then(|task| editor.settle().map(|()| task))
            });
            session.heed(run).flatten()
        };
        let is_end = task.is_some_and(|task| session.perform(task, files));
        session.share_snarf(files);
        Ok(is_end)
    }
}

/// The start of a word, which may be long.
fn shown(word: &[u8]) -> String {
    lossy(&word[..word.len().min(32)])
}

/// The letter for what happened and the two places in an event without the rest.
fn parsed(line: &[u8]) -> Option<(u8, usize, usize)> {
    let (&[origin, letter], rest) = line.split_first_chunk()?;
    let mut numbers = core::str::from_utf8(rest).ok()?.split_ascii_whitespace();
    let start = numbers.next()?.parse().ok()?;
    let end = numbers.next()?.parse().ok().filter(|&end| end >= start)?;
    let is_right = b"EFKM".contains(&origin) && b"XxLl".contains(&letter);
    (is_right && numbers.next().is_none()).then_some((letter, start, end))
}

impl Session {
    /// The five numbers of a window as `index` and `ctl` have them.
    pub(crate) fn numbers(&mut self, id: WindowId) -> Result<String, Reason> {
        let is_dir = !self.editor.is_kept(id)? && self.editor.name(id)?.ends_with(b"/");
        let chars = |text: TextId| self.editor.text(text).map(|text| text.chars_before(text.len()));
        let (tag, body) = (chars(TextId::Tag(id))?, chars(TextId::Body(id))?);
        let is_unsaved = self.editor.is_unsaved(id)?;
        let [is_dir, is_unsaved] = [is_dir, is_unsaved].map(u8::from);
        Ok(format!("{:>11} {tag:>11} {body:>11} {is_dir:>11} {is_unsaved:>11} ", id.0))
    }

    /// What `ctl` says.
    pub(crate) fn said_ctl(&mut self, id: WindowId) -> Result<String, Reason> {
        let width = self.editor.desk.bodies.pane(id)?.area().width();
        Ok(format!("{}{width:>11} {FONT} {:>11} ", self.numbers(id)?, TAB * WIDTH))
    }

    /// Add a line for each text to `out`.
    pub(crate) fn list_windows(&mut self, out: &mut Vec<u8>) -> Result<(), Reason> {
        let mut ids: Vec<WindowId> = Vec::new();
        ids.try_reserve(self.editor.windows().count()).map_err(|_| ERR_NOMEM)?;
        let editor = &self.editor;
        ids.extend(editor.windows().filter(|&id| editor.used_last(id) == Ok(id)));
        ids.sort_unstable_by_key(|id| id.0);
        for id in ids {
            let numbers = self.numbers(id)?;
            let tag = self.editor.text(TextId::Tag(id))?;
            let end = tag.slices(0..tag.len()).into_iter().flatten().position(|&b| b == b'\n');
            let pieces = tag.slices(0..end.unwrap_or(tag.len()));
            let len = numbers.len() + pieces[0].len() + pieces[1].len() + 1;
            out.try_reserve(len).map_err(|_| ERR_NOMEM)?;
            for piece in [numbers.as_bytes(), pieces[0], pieces[1], b"\n"] {
                out.extend_from_slice(piece);
            }
        }
        Ok(())
    }
}
