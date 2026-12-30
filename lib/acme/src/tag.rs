//! The tag of a window: its name, the commands that fit its state, a bar, and what the user
//! likes.
//!
//! The editor writes what is after the name, up to the bar, and does so again when that is
//! changed.  The name is the first word, and changing it changes the window's.  When the bar is
//! deleted together with what is on both sides, what is typed in its place is the name.
//!
//! `Undo` and `Redo` are there when they would do something, and `Put` when there is a name and
//! the text isn't saved, or was saved under another name.  A program can have them not be there.

use alloc::vec::Vec;

use edittext::{NoMemory, Text};

use crate::pane::Sheet;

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
pub fn name_end(tag: &Sheet) -> usize {
    let mut at = 0;
    while let Some((c, len)) = tag.text().char_at(at)
        && at < tag.pane().fixed()
        && !c.is_whitespace()
    {
        at += len;
    }
    at
}

/// What programs print has a name that ends in this.
const ERRORS: &[u8] = b"+Errors";

/// Whether a window that is opened with this name, or gets it, has a text that is to be saved.  A
/// directory, whose name ends in `/`, isn't, and neither is what has [`ERRORS`] as the last part of
/// its name.
pub fn is_kept(name: &[u8]) -> bool {
    let start = name.iter().rposition(|&b| b == b'/').map_or(0, |at| at + 1);
    name.is_empty() || (start < name.len() && &name[start..] != ERRORS)
}

/// Write the commands that fit `body`, where they aren't there.  `file` is the name that a text
/// to be saved was opened or saved with last.  `Undo`, `Redo` and `Put` are there only with a menu.
pub fn repair(
    tag: &mut Sheet,
    body: &Text,
    file: Option<&[u8]>,
    has_menu: bool,
) -> Result<(), NoMemory> {
    let end = name_end(tag);
    let is_named = |file: &[u8]| tag.text().slices(0..end).iter().copied().flatten().eq(file);
    let is_put = end > 0 && file.is_some_and(|file| body.is_changed() || !is_named(file));
    let words = [
        (" Del Snarf", true),
        (" Undo", has_menu && body.can_undo()),
        (" Redo", has_menu && body.can_redo()),
        (" Put", has_menu && is_put),
        (" |", true),
    ];
    let mut commands = [0; COMMANDS_MAX];
    let mut len = 0;
    for (word, _) in words.iter().filter(|(_, is_there)| *is_there) {
        commands[len..len + word.len()].copy_from_slice(word.as_bytes());
        len += word.len();
    }
    let commands = &commands[..len];
    let [left, right] = tag.text().slices(end..tag.pane().fixed());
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
    let mut tag = tag.pane_mut();
    tag.change(end + before..end + old_len - after, &commands[before..len - after])?;
    tag.set_fixed(end + len);
    Ok(())
}
