//! The tag of a window: its name, the commands that fit its state, a bar, and what the user
//! likes.
//!
//! The editor writes what is after the name, up to the bar, and does so again when that is
//! changed.  The name is the first word, and changing it changes the window's.  When the bar is
//! deleted together with what is on both sides, what is typed in its place is the name.
//!
//! `Undo` and `Redo` are there when they would do something, and `Put` when the text isn't
//! saved and there is a name.

use alloc::vec::Vec;

use edittext::{NoMemory, Text};

use crate::pane::Pane;

/// What a new window has after the bar.
const SCRATCH: &[u8] = b" Look ";

/// The most bytes that the editor writes.
const COMMANDS_MAX: usize = 32;

/// The bytes of a new tag.
pub fn new(name: &[u8]) -> Result<Vec<u8>, NoMemory> {
    let mut tag = Vec::new();
    tag.try_reserve(name.len() + COMMANDS_MAX + SCRATCH.len())?;
    tag.extend_from_slice(name);
    tag.extend_from_slice(SCRATCH);
    Ok(tag)
}

/// Where the name ends that `tag` begins with.
pub fn name_end(tag: &Pane) -> usize {
    let mut at = 0;
    while let Some((c, len)) = tag.text().char_at(at)
        && at < tag.fixed()
        && !c.is_whitespace()
    {
        at += len;
    }
    at
}

/// What programs print has a name that ends in this.
const ERRORS: &[u8] = b"+Errors";

/// Whether a text with the name that `tag` begins with is one that is saved.  A directory, whose
/// name ends in `/`, isn't, and neither is what has [`ERRORS`] as the last part of its name.
fn is_saved_text(tag: &Pane, end: usize) -> bool {
    let text = tag.text();
    let mut start = end;
    while let Some((c, len)) = text.char_before(start)
        && c != '/'
        && start > 0
    {
        start -= len;
    }
    end == 0 || (start < end && !text.slices(start..end).iter().copied().flatten().eq(ERRORS))
}

/// Whether `body` has changes that would be lost with the window.
pub fn is_unsaved(tag: &Pane, body: &Text) -> bool {
    body.is_changed() && is_saved_text(tag, name_end(tag))
}

/// Write the commands that fit `body`, where they aren't there.
pub fn repair(tag: &mut Pane, body: &Text) -> Result<(), NoMemory> {
    let end = name_end(tag);
    let is_put = end > 0 && body.is_changed() && is_saved_text(tag, end);
    let words = [
        (" Del Snarf", true),
        (" Undo", body.can_undo()),
        (" Redo", body.can_redo()),
        (" Put", is_put),
        (" |", true),
    ];
    let mut commands = [0; COMMANDS_MAX];
    let mut len = 0;
    for (word, _) in words.iter().filter(|(_, is_there)| *is_there) {
        commands[len..len + word.len()].copy_from_slice(word.as_bytes());
        len += word.len();
    }
    let commands = &commands[..len];
    let [left, right] = tag.text().slices(end..tag.fixed());
    let old = || left.iter().chain(right);
    let old_len = left.len() + right.len();
    if old().eq(commands) {
        return Ok(());
    }
    let before = old().zip(commands).take_while(|(old, new)| old == new).count();
    let most = old_len.min(len) - before;
    let after =
        old().rev().zip(commands.iter().rev()).take(most).take_while(|(old, new)| old == new);
    let after = after.count();
    tag.change(end + before..end + old_len - after, &commands[before..len - after])?;
    tag.set_fixed(end + len);
    Ok(())
}
