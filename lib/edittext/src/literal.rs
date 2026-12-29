//! Searching for a string as it is.
//!
//! A sum over the bytes of each window is carried from one to the next, and only a window with
//! the sum of the wanted string is compared with it.  So the time grows with the length of
//! the text and hardly with that of the string, and there is no table to be kept.

use core::ops::Range;

use crate::rune;

/// What the sum so far is multiplied by for each byte.
const FACTOR: u64 = 0x9e37_79b9_7f4a_7c15;

/// Where `wanted` is in `text`: first at the place `from` or after it, or else before.  A match
/// has whole characters.
pub fn find(text: &[u8], wanted: &[u8], from: usize) -> Option<Range<usize>> {
    let before = from.saturating_add(wanted.len()).min(text.len());
    find_in(text, wanted, from..text.len()).or_else(|| find_in(text, wanted, 0..before))
}

/// The first match in `range` of `text`.
fn find_in(text: &[u8], wanted: &[u8], range: Range<usize>) -> Option<Range<usize>> {
    let len = wanted.len();
    let first = text[range.clone()].get(..len).filter(|first| !first.is_empty())?;
    let add = |sum: u64, &byte: &u8| sum.wrapping_mul(FACTOR).wrapping_add(u64::from(byte));
    let wanted_sum = wanted.iter().fold(0, add);
    let of_first = wanted.iter().fold(1, |power: u64, _| power.wrapping_mul(FACTOR));
    let is_place = |at| rune::floor(text, at) == at;
    let is_match = |found: &Range<usize>| {
        is_place(found.start) && is_place(found.end) && text[found.clone()] == *wanted
    };
    let mut sum = first.iter().fold(0, add);
    let mut at = range.start;
    loop {
        if sum == wanted_sum && is_match(&(at..at + len)) {
            return Some(at..at + len);
        }
        if at + len >= range.end {
            return None;
        }
        let old = u64::from(text[at]).wrapping_mul(of_first);
        sum = add(sum, &text[at + len]).wrapping_sub(old);
        at += 1;
    }
}
