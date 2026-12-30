//! `comm`: what two files in order have in common.

use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::NextLine;

/// Which of the three columns are printed: lines only in the first file, lines only in the
/// second, and lines in both.
pub type Columns = [bool; 3];

/// Compare the lines of two files, and give `write` each that is printed with the number of
/// tabs before it.
pub fn compare(
    [first, second]: [&mut NextLine; 2],
    columns: Columns,
    mut write: impl FnMut(usize, &[u8]),
) {
    let (mut a, mut b) = (Vec::new(), Vec::new());
    let (mut has_a, mut has_b) = (first(&mut a), second(&mut b));
    while has_a || has_b {
        let order = match (has_a, has_b) {
            (true, false) => Ordering::Less,
            (false, _) => Ordering::Greater,
            _ => a.cmp(&b),
        };
        let column = match order {
            Ordering::Less => 0,
            Ordering::Greater => 1,
            Ordering::Equal => 2,
        };
        if columns[column] {
            let tabs = columns[..column].iter().filter(|&&is_printed| is_printed).count();
            write(tabs, if order.is_gt() { &b } else { &a });
        }
        if order.is_le() {
            has_a = first(&mut a);
        }
        if order.is_ge() {
            has_b = second(&mut b);
        }
    }
}
