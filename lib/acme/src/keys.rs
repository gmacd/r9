//! What the keys do, in the text under the mouse, or when it is between texts in the one where
//! something was selected or typed last.
//!
//! | Key | What |
//! |---|---|
//! | a character, Tab, Enter | takes the place of the selection |
//! | Backspace, ^H | deletes the selection and the character before it |
//! | ^W | deletes the selection, and before it what is no word and then a word |
//! | ^U | deletes the selection, and what is before it in its line |
//! | Delete | deletes the selection, or the character after the caret |
//! | Escape | selects what was typed since the mouse was used, or cuts what is selected |
//! | Left, Right | move the caret to before or after the selection's edge by a character |
//! | ^A, ^E | move the caret to the start or the end of the line |
//! | Up, Page Up, Down, Page Down | scroll by half of the rows, and leave the selection |
//! | Home, End | scroll to the start or the end, and leave the selection |
//!
//! All other control characters do nothing.  A selection that a key deletes can be pasted.
//! `rio(1)`, which `acme(1)` refers to, has all this but Delete, which it gives to programs.
//!
//! What is typed one after another is undone together.  A key that moves the caret and
//! anything that the mouse does ends that, and what Escape selects begins after it.
//!
//! What a program puts in a text while the user types there is undone by itself, so the typing
//! before it and that after it are two; Escape selects both.
//!
//! Keys that type no character are only told to be down, so [`Editor::tick`] repeats them.

use alloc::vec::Vec;

use input::Key;

use crate::editor::{Editor, Error, TextId};
use crate::mouse::Hold;
use crate::pane::{Pane, Run};

const HOME: char = '\u{f00d}';
const UP: char = '\u{f00e}';
const PAGE_UP: char = '\u{f00f}';
const LEFT: char = '\u{f011}';
const RIGHT: char = '\u{f012}';
const PAGE_DOWN: char = '\u{f013}';
const END: char = '\u{f018}';
const DOWN: char = '\u{f800}';
const ALT: char = '\u{f015}';
const CTRL: char = '\u{f017}';

/// The keys that move or scroll.
const MOVES: [char; 8] = [HOME, UP, PAGE_UP, LEFT, RIGHT, PAGE_DOWN, END, DOWN];

/// The keys that are down, of those that type nothing.
#[derive(Default)]
pub struct Keys {
    /// A bit for each of [`MOVES`].
    moves: u8,
    /// The one that went down last, if it is still.
    repeated: Option<char>,
    is_ctrl: bool,
    is_alt: bool,
}

impl Keys {
    /// Take the keys that are down now, and return the one of [`MOVES`] that wasn't before.
    fn update(&mut self, keys: &str) -> Option<char> {
        let mut moves = 0;
        let mut new = None;
        for (at, key) in MOVES.into_iter().enumerate().filter(|(_, key)| keys.contains(*key)) {
            moves |= 1 << at;
            if self.moves & 1 << at == 0 {
                new = Some(key);
            }
        }
        self.moves = moves;
        self.repeated = new.or(self.repeated).filter(|key| keys.contains(*key));
        self.is_ctrl = keys.contains(CTRL);
        self.is_alt = keys.contains(ALT);
        new
    }

    pub fn repeated(&self) -> Option<char> {
        self.repeated
    }

    pub fn is_ctrl(&self) -> bool {
        self.is_ctrl
    }

    pub fn is_alt(&self) -> bool {
        self.is_alt
    }
}

impl Editor {
    /// Take a message of the keyboard.
    pub fn key(&mut self, key: Key) -> Result<(), Error> {
        let result = match key {
            Key::Typed(c) => self.typed(c),
            Key::Up(keys) => {
                self.keys.update(keys);
                return Ok(());
            }
            Key::Down(keys) => {
                let Some(new) = self.keys.update(keys) else { return Ok(()) };
                self.ticks = 0;
                self.act(|editor, id| editor.move_by(id, new))
            }
        };
        result.and(self.settle())
    }

    /// Do once more what the key that is held does.
    pub(crate) fn repeat_key(&mut self) -> Result<(), Error> {
        match self.keys.repeated() {
            Some(key) => self.act(|editor, id| editor.move_by(id, key)),
            None => Ok(()),
        }
    }

    /// Have `act` work on the text that keys go to, if there is one in sight.
    fn act(
        &mut self,
        act: impl FnOnce(&mut Editor, TextId) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let Some(id) = self.under_mouse().or(self.last) else { return Ok(()) };
        if !self.desk.pane(id)?.is_seen() {
            return Ok(());
        }
        if !matches!(self.hold, Hold::Free) {
            self.give_up();
        }
        self.click = None;
        act(self, id)
    }

    fn typed(&mut self, c: char) -> Result<(), Error> {
        self.act(|editor, id| match c {
            '\u{1b}' => editor.escape(id),
            '\u{1}' | '\u{5}' => editor.move_in_line(id, c == '\u{5}'),
            '\u{8}' | '\u{7f}' | '\u{15}' | '\u{17}' => editor.erase(id, c),
            '\t' | '\n' => editor.insert(id, c),
            c if c.is_control() => Ok(()),
            c => editor.insert(id, c),
        })
    }

    fn insert(&mut self, id: TextId, c: char) -> Result<(), Error> {
        let selected = self.selected(id)?;
        self.enter(id);
        let era = self.era;
        let pane = self.desk.pane_mut(id)?;
        pane.begin_typing(era);
        let change = pane.edit(pane.selection(), c.encode_utf8(&mut [0; 4]).as_bytes())?;
        pane.move_to(change.range().end);
        self.keep(selected);
        Ok(())
    }

    /// Have what a key deleted be what was cut last, if it was selected.
    fn keep(&mut self, selected: Option<Vec<u8>>) {
        if let Some(bytes) = selected {
            self.set_snarf(bytes);
        }
    }

    /// Delete the selection, and what the key `c` deletes besides.
    fn erase(&mut self, id: TextId, c: char) -> Result<(), Error> {
        let selected = self.selected(id)?;
        self.enter(id);
        let era = self.era;
        let pane = self.desk.pane_mut(id)?;
        let text = pane.text();
        let selection = pane.selection();
        let (start, end) = (selection.start, selection.end);
        let range = match c {
            '\u{7f}' if selection.is_empty() => start..text.next(end),
            '\u{7f}' => selection,
            '\u{15}' => line_start(pane, start)..end,
            '\u{17}' => word_start(pane, start)..end,
            _ => text.previous(start)..end,
        };
        pane.begin_typing(era);
        let change = pane.edit(range, b"")?;
        pane.move_to(change.at);
        self.keep(selected);
        Ok(())
    }

    fn escape(&mut self, id: TextId) -> Result<(), Error> {
        self.enter(id);
        let era = self.era;
        let pane = self.desk.pane_mut(id)?;
        let selection = pane.selection();
        if !selection.is_empty() {
            return self.cut(id, Run::Single).map(drop);
        }
        if let Some(start) = pane.typed(era) {
            pane.select(start.min(selection.start)..selection.start);
            self.era += 1;
        }
        Ok(())
    }

    fn move_in_line(&mut self, id: TextId, is_to_end: bool) -> Result<(), Error> {
        self.era += 1;
        self.enter(id);
        let pane = self.desk.pane_mut(id)?;
        let selection = pane.selection();
        let at = if is_to_end {
            line_end(pane, selection.end)
        } else {
            line_start(pane, selection.start)
        };
        pane.move_to(at);
        Ok(())
    }

    /// Do what one of [`MOVES`] does.
    fn move_by(&mut self, id: TextId, key: char) -> Result<(), Error> {
        let pane = self.desk.pane_mut(id)?;
        let half = (pane.view().rows() / 2).max(1) as isize;
        match key {
            LEFT | RIGHT => {
                let selection = pane.selection();
                let text = pane.text();
                let at = if key == LEFT {
                    text.previous(selection.start)
                } else {
                    text.next(selection.end)
                };
                pane.move_to(at);
                self.era += 1;
                self.enter(id);
            }
            UP | PAGE_UP => pane.scroll(-half),
            DOWN | PAGE_DOWN => pane.scroll(half),
            HOME => pane.set_origin(0),
            _ => pane.seek(pane.text().len()),
        }
        Ok(())
    }
}

/// Where the line that `at` is in starts.
fn line_start(pane: &Pane, at: usize) -> usize {
    let text = pane.text();
    text.line(text.line_at(at)).map_or(at, |line| line.start)
}

/// Where the line that `at` is in ends, before its newline.
fn line_end(pane: &Pane, at: usize) -> usize {
    let text = pane.text();
    let end = text.line(text.line_at(at)).map_or(at, |line| line.end);
    let is_newline = end > at && text.char_before(end).is_some_and(|(c, _)| c == '\n');
    if is_newline { end - 1 } else { end }
}

/// Where the word before `at` starts, whatever is between them.
fn word_start(pane: &Pane, at: usize) -> usize {
    let text = pane.text();
    let mut start = at;
    for is_word in [false, true] {
        while let Some((_, len)) = text
            .char_before(start)
            .filter(|&(c, _)| start > 0 && (c.is_alphanumeric() || c == '_') == is_word)
        {
            start -= len;
        }
    }
    start
}
