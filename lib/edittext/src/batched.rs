//! Changes that are made at once, compared with the same ones made one after another.

extern crate std;

use std::ops::Range;
use std::vec;
use std::vec::Vec;

use crate::testalloc::with_allocations;
use crate::tests::{LARGE, Random, rounds, starts};
use crate::{Batch, BatchError, Change, NoMemory, RECORD, Text};

fn all(text: &Text) -> Vec<u8> {
    text.slices(0..text.len()).concat()
}

/// Changes one by one, each a range and what takes its place.
type Changes = Vec<(Range<usize>, Vec<u8>)>;

/// Changes at random places of `text`, in order.
fn random_batch(random: &mut Random, text: &[u8]) -> (Batch, Changes) {
    let places = starts(text);
    let far = [2, 5, 60][random.below(3)];
    let (mut batch, mut list) = (Batch::default(), vec![]);
    let mut at = random.below(far);
    while at < places.len() {
        let end = (at + random.below(4)).min(places.len() - 1);
        let new = if random.below(3) == 0 { vec![] } else { random.bytes(3) };
        let range = places[at]..places[end];
        batch.add(range.clone(), [&new[..new.len() / 2], &new[new.len() / 2..]]).unwrap();
        list.push((range, new));
        at = end + random.below(far);
    }
    (batch, list)
}

#[test]
fn random_batches_are_as_change_after_change() {
    for seed in 0..rounds(3000, 20) {
        let mut random = Random::new(seed);
        let parts = [3, 40, 400, 9000][random.below(if cfg!(miri) { 2 } else { 4 })];
        let first = random.bytes(random_len(seed, parts));
        let mut text = Text::new(first.clone(), LARGE).unwrap();
        let mut states = vec![first];
        for _ in 0..4 {
            text.end_group();
            let mut now = states.last().unwrap().clone();
            let mut is_changed = false;
            for _ in 0..1 + random.below(2) {
                let at = random.below(now.len() + 1);
                text.change(at..at, b"").unwrap();
                text.bytes(at..now.len());
                let (batch, list) = random_batch(&mut random, &now);
                is_changed |= !batch.is_empty();
                let mut shadow = now.clone();
                let mut last = 0;
                let undoable = text.change_all(&batch, |Change { at, old, new }| {
                    assert!(at >= last);
                    last = at + new;
                    shadow.splice(at..at + old, vec![b'?'; new]);
                });
                assert_eq!(undoable, Ok(true));
                for (range, new) in list.into_iter().rev() {
                    now.splice(range, new);
                }
                assert_eq!(all(&text), now, "seed {seed}");
                let is_same = |(shadow, now): (&u8, &u8)| shadow == now || *shadow == b'?';
                assert!(shadow.len() == now.len() && shadow.iter().zip(&now).all(is_same));
                text.buffer.check();
                text.history.check();
            }
            if is_changed {
                states.push(now);
            }
        }
        let last = states.len() - 1;
        for state in states[..last].iter().rev() {
            text.undo(|_| ()).unwrap();
            assert_eq!(all(&text), *state, "seed {seed}");
            text.buffer.check();
            text.history.check();
        }
        for state in &states[1..=last] {
            text.redo(|_| ()).unwrap();
            assert_eq!(all(&text), *state, "seed {seed}");
            text.buffer.check();
        }
    }
}

fn random_len(seed: u64, parts: usize) -> usize {
    if seed.is_multiple_of(7) { 0 } else { parts }
}

/// Each history forgets the oldest, and is asked before whether it has room.
#[test]
fn a_batch_may_be_too_large_to_undo() {
    for limit in (0..30).map(|n| n * RECORD / 2) {
        let mut text = Text::new(b"abcdefgh".repeat(20), limit).unwrap();
        for n in 1..6 {
            text.end_group();
            let mut batch = Batch::default();
            for place in 0..n {
                batch.add(place * 30..place * 30 + 1, [b"xy", b"z"]).unwrap();
            }
            let before = all(&text);
            let can = text.could_undo_all(&batch);
            assert_eq!(can, n * (RECORD + 4) <= limit, "{n} {limit}");
            assert_eq!(text.change_all(&batch, |_| ()), Ok(can));
            text.history.check();
            assert_eq!(text.can_undo(), can);
            if can {
                text.undo(|_| ()).unwrap();
                assert_eq!(all(&text), before);
                text.redo(|_| ()).unwrap();
            }
        }
    }
}

#[test]
fn a_batch_is_in_order() {
    let mut batch = Batch::default();
    batch.add(3..5, [b"a", b""]).unwrap();
    assert_eq!(batch.add(4..6, [b"b", b""]), Err(BatchError::NotInOrder));
    assert_eq!(batch.add(3..3, [b"b", b""]), Err(BatchError::NotInOrder));
    batch.add(5..5, [b"c", b"d"]).unwrap();
    batch.add(5..5, [b"", b""]).unwrap();
    batch.add(5..6, [b"", b"e"]).unwrap();
    assert_eq!((batch.len(), batch.new_len()), (3, 4));
    let mut text = Text::new(b"0123456789".to_vec(), LARGE).unwrap();
    text.change_all(&batch, |_| ()).unwrap();
    assert_eq!(all(&text), b"012acde6789");
}

/// Without memory neither the text nor what can be undone is another.
#[test]
fn a_batch_without_memory_changes_nothing() {
    let mut text = Text::new(b"a".repeat(1000), LARGE).unwrap();
    text.change(0..1, b"b").unwrap();
    text.end_group();
    let before = all(&text);
    let mut batch = Batch::default();
    for at in 0..400 {
        batch.add(at * 2..at * 2 + 1, [b"long", b""]).unwrap();
    }
    let mut fails = 0;
    while with_allocations(fails, || text.change_all(&batch, |_| ())) == Err(NoMemory) {
        assert_eq!(all(&text), before);
        text.history.check();
        text.undo(|_| ()).unwrap();
        text.redo(|_| ()).unwrap();
        fails += 1;
    }
    assert!(fails > 1);
    assert_eq!(text.len(), 1000 + 3 * 400);
    let mut batch = Batch::default();
    assert_eq!(with_allocations(0, || batch.add(0..1, [b"a", b""])), Err(BatchError::NoMemory));
    assert!(batch.is_empty());
}
