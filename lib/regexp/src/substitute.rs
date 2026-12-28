//! Writing the text that takes a match's place.

use alloc::vec::Vec;

use crate::{Error, Match};

/// Add `replacement` to `out`, with what `found` matched in `text` in place of each
/// `&`, and the text of its `n`th subexpression in place of each `\n`, where `n` is a
/// digit and 0 is the whole match.  One that matched nothing gives nothing.  A `\`
/// before any other character makes it literal, a letter `n` too.  After an error
/// `out` is as it was.
pub fn substitute(
    replacement: &[u8],
    found: &Match,
    text: &[u8],
    out: &mut Vec<u8>,
) -> Result<(), Error> {
    let len = out.len();
    let written = write(replacement, found, text, out);
    if written.is_err() {
        out.truncate(len);
    }
    written
}

fn write(replacement: &[u8], found: &Match, text: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
    let group = |n| found.group(n).and_then(|range| text.get(range)).unwrap_or(b"");
    let mut rest = replacement;
    while let Some((&byte, after)) = rest.split_first() {
        rest = after;
        let piece = match byte {
            b'&' => group(0),
            b'\\' => {
                let (next, after) = rest.split_at_checked(1).ok_or(Error::TrailingBackslash)?;
                rest = after;
                if next[0].is_ascii_digit() { group(usize::from(next[0] - b'0')) } else { next }
            }
            _ => &[byte],
        };
        out.try_reserve(piece.len()).map_err(|_| Error::NoMemory)?;
        out.extend_from_slice(piece);
    }
    Ok(())
}
