//! Texts compared with a model that has a copy of every state, and what is found in them.

extern crate std;

use std::format;
use std::ops::Range;
use std::time::Instant;
use std::vec;
use std::vec::Vec;

use regexp::Regexp;

use crate::testalloc::with_allocations;
use crate::{Change, NoMemory, RECORD, Text};

/// A limit that no test comes to but those about it.
pub const LARGE: usize = 1 << 26;

/// What the random texts are made of: characters of each length, and pieces of them.
const PARTS: [&[u8]; 16] = [
    b"a",
    b"b",
    b"_",
    b" ",
    b"\n",
    b"\n",
    b"\0",
    "é".as_bytes(),
    "€".as_bytes(),
    "𝄞".as_bytes(),
    b"\xc3",
    b"\xa9",
    b"\xe2\x82",
    b"\xac",
    b"\xf0\x9d",
    b"\xff",
];

/// A generator of numbers that are not quite random, the same for the same seed.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A number below `limit`.
    pub fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % limit as u64) as usize
    }

    pub fn bytes(&mut self, parts: usize) -> Vec<u8> {
        (0..parts).flat_map(|_| PARTS[self.below(PARTS.len())]).copied().collect()
    }
}

/// How many random runs a test does: the number in the variable `EDITTEXT_ROUNDS` if there
/// is one, and `usual` if not, or `few` under Miri.
pub fn rounds(usual: u64, few: u64) -> u64 {
    match std::env::var("EDITTEXT_ROUNDS") {
        Ok(text) => text.parse().unwrap(),
        Err(_) if cfg!(miri) => few,
        Err(_) => usual,
    }
}

/// Where the characters of `text` start, and its length.
pub fn starts(text: &[u8]) -> Vec<usize> {
    let mut starts = Vec::new();
    let mut at = 0;
    for chunk in text.utf8_chunks() {
        starts.extend(chunk.valid().char_indices().map(|(offset, _)| at + offset));
        at += chunk.valid().len();
        starts.extend(at..at + chunk.invalid().len());
        at += chunk.invalid().len();
    }
    starts.push(at);
    starts
}

pub fn text(bytes: impl AsRef<[u8]>) -> Text {
    Text::new(bytes.as_ref().to_vec(), LARGE).unwrap()
}

fn all(text: &Text) -> Vec<u8> {
    text.slices(0..text.len()).concat()
}

/// A text as it was at the end of a group, and the number of the change it came from.
#[derive(Clone)]
struct State {
    bytes: Vec<u8>,
    change: usize,
}

struct Model {
    states: Vec<State>,
    now: usize,
    is_open: bool,
    /// The open group is too large for the history.
    is_lost: bool,
    changes: usize,
    saved: usize,
}

impl Model {
    fn new(bytes: Vec<u8>) -> Model {
        let states = vec![State { bytes, change: 0 }];
        Model { states, now: 0, is_open: false, is_lost: false, changes: 0, saved: 0 }
    }

    fn bytes(&self) -> &[u8] {
        &self.states[self.now].bytes
    }

    fn end_group(&mut self) {
        (self.is_open, self.is_lost) = (false, false);
    }

    fn change(&mut self, range: Range<usize>, new: &[u8]) {
        let mut state = self.states[self.now].clone();
        state.bytes.splice(range, new.iter().copied());
        self.changes += 1;
        state.change = self.changes;
        self.states.truncate(self.now + 1);
        if !core::mem::replace(&mut self.is_open, true) {
            self.now += 1;
            self.states.push(state);
        } else {
            self.states[self.now] = state;
        }
    }
}

/// Expect `text` to be what `model` says, looking closer at a few places.
fn compare(text: &Text, model: &Model, random: &mut Random) {
    let bytes = model.bytes();
    text.buffer.check();
    text.history.check();
    assert_eq!(all(text), bytes);
    assert_eq!(text.len(), bytes.len());
    assert_eq!(text.is_changed(), model.states[model.now].change != model.saved);
    assert_eq!(text.can_redo(), model.now + 1 < model.states.len());
    let starts = starts(bytes);
    let lines: Vec<&[u8]> = bytes.split_inclusive(|&byte| byte == b'\n').collect();
    let is_ended = bytes.last().is_none_or(|&byte| byte == b'\n');
    assert_eq!(text.lines(), lines.len() + usize::from(is_ended));
    assert_eq!(text.line(0), None);
    assert_eq!(text.line(text.lines() + 1), None);
    assert_eq!(text.after_chars(starts.len()), None);
    for _ in 0..4 {
        let at = random.below(bytes.len() + 3);
        let nth = starts.partition_point(|&start| start <= at) - 1;
        let floor = starts[nth];
        assert_eq!(text.floor(at), floor);
        assert_eq!(text.next(at), starts[(nth + 1).min(starts.len() - 1)]);
        assert_eq!(text.previous(at), starts[nth.saturating_sub(1)]);
        assert_eq!(text.chars_before(at), nth);
        assert_eq!(text.after_chars(nth), Some(floor));
        let after = &bytes[floor..starts[(nth + 1).min(starts.len() - 1)]];
        let c = core::str::from_utf8(after).map_or(Some('\u{fffd}'), |c| c.chars().next());
        assert_eq!(text.char_at(at), c.map(|c| (c, after.len())));
        let line = bytes[..floor].iter().filter(|&&byte| byte == b'\n').count();
        assert_eq!(text.line_at(at), line + 1);
        let start = lines[..line].iter().map(|line| line.len()).sum::<usize>();
        let end = start + lines.get(line).map_or(0, |line| line.len());
        assert_eq!(text.line(line + 1), Some(start..end));
        let to = random.below(bytes.len() + 3);
        let end = starts[starts.partition_point(|&start| start <= to) - 1].max(floor);
        let slices = text.slices(at..to);
        assert_eq!(slices.concat(), bytes[floor..end]);
        let count = |bytes: &[u8]| self::starts(bytes).len() - 1;
        assert_eq!(count(slices[0]) + count(slices[1]), count(&bytes[floor..end]));
    }
}

/// Expect `old` and `new` to be the same but for `range` of the new, which must have whole
/// characters.
fn only_changed(old: &[u8], new: &[u8], range: Range<usize>) {
    assert_eq!(old[..range.start], new[..range.start]);
    assert!(old.ends_with(&new[range.end..]));
    let starts = starts(new);
    assert!(starts.contains(&range.start) && starts.contains(&range.end));
}

/// Do `steps` random things to a text and its model.
fn run(seed: u64, parts: usize, limit: usize, steps: usize) {
    let mut random = Random::new(seed);
    let bytes = random.bytes(parts);
    let mut text = Text::new(bytes.clone(), limit).unwrap();
    let mut model = Model::new(bytes);
    let mut near = 0;
    let mut undos = 0;
    let mut marks = Vec::new();
    for _ in 0..steps {
        let memory = if random.below(4) == 0 { random.below(3) } else { usize::MAX };
        let old = model.bytes().to_vec();
        match random.below(16) {
            0 => {
                text.end_group();
                model.end_group();
            }
            1 => {
                marks.push((text.mark(), model.states[model.now].change));
                model.end_group();
            }
            7 if !marks.is_empty() => {
                let (mark, change) = marks[random.below(marks.len())];
                text.mark_saved(Some(mark));
                model.saved = change;
            }
            8 => {
                let is_done = with_allocations(0, || text.take_back(|_| ()));
                assert_eq!(is_done.is_some(), model.is_open && !model.is_lost);
                if let Some(range) = is_done {
                    model.now -= 1;
                    model.states.truncate(model.now + 1);
                    only_changed(&old, model.bytes(), range);
                }
                model.end_group();
            }
            2..6 => {
                let is_redo = random.below(3) == 0;
                let mut changes = Vec::with_capacity(steps);
                model.end_group();
                let can = if is_redo { text.can_redo() } else { text.can_undo() };
                let done = with_allocations(0, || {
                    let each = |change| changes.push(change);
                    if is_redo { text.redo(each) } else { text.undo(each) }
                });
                match done {
                    None => {
                        assert!(!can);
                        if is_redo {
                            assert_eq!(model.now + 1, model.states.len());
                        } else {
                            assert!(model.now == 0 || limit < LARGE);
                        }
                    }
                    Some(range) => {
                        assert!(can);
                        model.now = if is_redo { model.now + 1 } else { model.now - 1 };
                        only_changed(&old, model.bytes(), range);
                        let len = changes
                            .iter()
                            .fold(old.len(), |len, change: &Change| len - change.old + change.new);
                        assert_eq!(len, model.bytes().len());
                        undos += 1;
                    }
                }
            }
            6 => {
                let (from, to) = (random.below(old.len() + 1), random.below(old.len() + 1));
                let (from, to) = (text.floor(from), text.floor(to));
                assert_eq!(text.bytes(from..to), &old[from..to.max(from)]);
            }
            action => {
                let at = if action < 12 { near } else { random.below(old.len() + 3) };
                let most = if random.below(8) == 0 { old.len() + 1 } else { 4 };
                let count = if random.below(2) == 0 { 0 } else { random.below(most) };
                let most = if random.below(16) == 0 { parts + 1 } else { 4 };
                let parts = random.below(most);
                let new = random.bytes(parts);
                let start = text.floor(at);
                let end = text.floor(at + count).max(start);
                let could_undo = text.could_undo(at..at + count, new.len());
                match with_allocations(memory, || text.change(at..at + count, &new)) {
                    Err(NoMemory) => assert!(memory < 3),
                    Ok(changed) => {
                        let change = changed.change;
                        assert_eq!((change.at, change.old), (start, end - start));
                        assert_eq!(change.new, new.len());
                        near = change.range().end;
                        if change.old + change.new > 0 {
                            model.change(start..end, &new);
                            model.is_lost |= !changed.is_undoable;
                            assert_eq!(could_undo, changed.is_undoable);
                            assert_eq!(text.can_undo(), !model.is_lost);
                        }
                    }
                }
            }
        }
        compare(&text, &model, &mut random);
    }
    assert!(undos > 0 || steps < 200 || limit < LARGE);
}

#[test]
fn random_changes_are_those_of_the_model() {
    for seed in 0..rounds(200, 1) {
        run(seed, 30, LARGE, if cfg!(miri) { 25 } else { 300 });
    }
}

#[test]
fn a_full_history_forgets_whole_groups() {
    for seed in 0..rounds(200, 1) {
        let limit = [0, RECORD + 3, 6 * RECORD, 20 * RECORD][seed as usize % 4];
        run(seed, 30, limit, if cfg!(miri) { 25 } else { 300 });
    }
}

#[test]
fn random_changes_in_many_blocks_are_those_of_the_model() {
    if cfg!(miri) {
        return;
    }
    for seed in 0..rounds(20, 0) {
        run(seed, 12_000, LARGE, 60);
    }
}

#[test]
#[ignore = "takes minutes"]
fn long_random_runs_are_those_of_the_model() {
    for seed in 1000..1000 + rounds(5000, 0) {
        run(seed, 30, if seed % 2 == 0 { LARGE } else { 40 * RECORD }, 1000);
        if seed % 10 == 0 {
            run(seed, 12_000, LARGE, 200);
        }
    }
}

#[test]
fn an_empty_text_has_one_line() {
    let mut text = text("");
    assert!(text.is_empty());
    assert_eq!((text.lines(), text.line(1), text.line(2)), (1, Some(0..0), None));
    assert_eq!((text.after_chars(0), text.after_chars(1)), (Some(0), None));
    assert_eq!((text.next(0), text.previous(0), text.char_at(0)), (0, 0, None));
    assert_eq!(text.double_click(0), 0..0);
    assert_eq!(text.find_literal(b"a", 0), None);
    assert!(text.find(&Regexp::new("a*").unwrap(), 0).unwrap().range().is_empty());
    assert_eq!(text.undo(|_| ()), None);
    text.change(0..9, b"").unwrap();
    assert!(!text.can_undo() && !text.is_changed());
}

#[test]
fn a_last_newline_begins_an_empty_line() {
    let without = text("a\n\nb");
    assert_eq!([1, 2, 3, 4].map(|n| without.line(n)), [Some(0..2), Some(2..3), Some(3..4), None]);
    assert_eq!(without.line_at(4), 3);
    let with = text("a\n");
    assert_eq!([1, 2, 3].map(|n| with.line(n)), [Some(0..2), Some(2..2), None]);
    assert_eq!((with.line_at(1), with.line_at(2), with.line_at(99)), (1, 2, 2));
}

#[test]
fn a_place_inside_a_character_is_its_start() {
    let mut text = text("aéb");
    let change = text.change(2..3, b"x").unwrap().change;
    assert_eq!(change, Change { at: 1, old: 2, new: 1 });
    assert_eq!(all(&text), b"axb");
    text.undo(|_| ());
    let change = text.change(2..2, b"y").unwrap().change;
    assert_eq!(change, Change { at: 1, old: 0, new: 1 });
    assert_eq!(all(&text), "ayéb".as_bytes());
}

#[test]
fn bad_bytes_brought_together_are_a_character() {
    let mut text = text(b"-\xa9-");
    assert_eq!(text.chars_before(3), 3);
    text.change(1..1, b"\xc3").unwrap();
    assert_eq!((text.chars_before(4), text.char_at(1)), (3, Some(('é', 2))));
    assert_eq!(text.slices(0..4), [&b"-"[..], "é-".as_bytes()]);
    assert_eq!(text.undo(|_| ()), Some(1..1));
    assert_eq!(all(&text), b"-\xa9-");
    assert_eq!(text.redo(|_| ()), Some(1..3));
}

/// The places are such that the edge between blocks is before the gap or after it.
#[test]
fn a_character_may_be_in_two_blocks() {
    let rune = "𝄞".as_bytes();
    let near = if cfg!(miri) { 4094..4097 } else { 3550..4105 };
    for (at, split, is_first_there) in
        near.flat_map(|at| (1..4).flat_map(move |split| [(at, split, true), (at, split, false)]))
    {
        let (first, last) = rune.split_at(split);
        let (there, new) = if is_first_there { (first, last) } else { (last, first) };
        let mut text = text([&vec![b'a'; at][..], there, &[b'a'; 100]].concat());
        let place = if is_first_there { at + split } else { at };
        text.change(place..place, new).unwrap();
        text.buffer.check();
        assert_eq!(text.char_at(at), Some(('𝄞', 4)));
        assert_eq!(text.chars_before(at + 4), at + 1);
        text.undo(|_| ());
        text.buffer.check();
        assert_eq!(text.chars_before(at + there.len()), at + there.len());
        text.redo(|_| ());
        text.buffer.check();
    }
}

#[test]
fn typing_is_undone_by_groups() {
    let mut text = text("");
    for (at, c) in ["a", "b", "c", "d"].iter().enumerate() {
        if at == 2 {
            text.end_group();
        }
        text.change(at..at, c.as_bytes()).unwrap();
    }
    assert_eq!(text.undo(|_| ()), Some(2..2));
    assert_eq!(all(&text), b"ab");
    assert_eq!(text.undo(|_| ()), Some(0..0));
    assert_eq!(text.redo(|_| ()), Some(0..2));
    text.change(2..2, b"x").unwrap();
    assert!(!text.can_redo());
    text.undo(|_| ());
    assert_eq!(all(&text), b"ab");
}

#[test]
fn undo_gives_each_change_and_all_of_them() {
    let mut text = text("one two one");
    text.change(8..11, b"1").unwrap();
    text.change(0..3, b"1").unwrap();
    let mut changes = Vec::new();
    assert_eq!(text.undo(|change| changes.push(change)), Some(0..11));
    assert_eq!(changes, [Change { at: 0, old: 1, new: 3 }, Change { at: 8, old: 1, new: 3 }]);
}

#[test]
fn a_text_is_changed_until_it_is_as_saved() {
    let mut text = text("a");
    let mut expect = |is_changed, act: fn(&mut Text)| {
        act(&mut text);
        assert_eq!(text.is_changed(), is_changed);
    };
    expect(false, |_| ());
    expect(true, |text| assert!(text.change(1..1, b"b").is_ok()));
    expect(false, |text| assert!(text.undo(|_| ()).is_some()));
    expect(true, |text| assert!(text.redo(|_| ()).is_some()));
    expect(false, |text| {
        let mark = text.mark();
        text.mark_saved(Some(mark));
    });
    expect(true, |text| assert!(text.change(2..2, b"c").is_ok()));
    expect(false, |text| assert!(text.undo(|_| ()).is_some()));
    expect(true, |text| assert!(text.undo(|_| ()).is_some()));
    expect(true, |text| assert!(text.change(1..1, b"b").is_ok()));
    expect(true, |text| assert!(text.undo(|_| ()).is_some()));
}

#[test]
fn a_mark_is_of_the_text_it_was_taken_from() {
    let mut text = text("one");
    text.change(3..3, b" two").unwrap();
    let mark = text.mark();
    text.change(7..7, b" three").unwrap();
    text.mark_saved(Some(mark));
    assert!(text.is_changed());
    text.undo(|_| ());
    assert_eq!((all(&text), text.is_changed()), (b"one two".to_vec(), false));
    text.undo(|_| ());
    text.change(3..3, b" 2").unwrap();
    text.mark_saved(Some(mark));
    assert!(text.is_changed());
}

#[test]
fn a_mark_outlives_its_history_but_not_its_text() {
    let mut text = Text::new(b"start".to_vec(), RECORD + 1).unwrap();
    text.change(0..0, b"x").unwrap();
    let mark = text.mark();
    text.mark_saved(Some(mark));
    assert!(!text.change(0..0, b"yy").unwrap().is_undoable);
    assert!(text.is_changed() && !text.can_undo());
    text.change(0..2, b"").unwrap();
    assert!(text.is_changed());
}

#[test]
fn undo_that_finds_nothing_ends_the_group() {
    let mut text = text("");
    text.change(0..0, b"a").unwrap();
    assert_eq!(text.redo(|_| ()), None);
    text.change(1..1, b"b").unwrap();
    text.undo(|_| ());
    assert_eq!(all(&text), b"a");
    let mut text = Text::new(Vec::new(), RECORD + 1).unwrap();
    text.change(0..0, b"too long").unwrap();
    assert_eq!(text.undo(|_| ()), None);
    assert!(text.change(0..0, b"b").unwrap().is_undoable);
}

#[test]
fn a_group_that_fails_is_taken_back() {
    let mut text = text([b'.'; 100]);
    text.change(0..1, b"a").unwrap();
    text.end_group();
    let mark = text.mark();
    text.mark_saved(Some(mark));
    assert_eq!(text.take_back(|_| ()), None);
    let old = all(&text);
    text.change(0..1, b"1").unwrap();
    assert_eq!(with_allocations(0, || text.change(50..51, &[b'2'; 500])), Err(NoMemory));
    let mut changes = Vec::new();
    assert_eq!(text.take_back(|change| changes.push(change)), Some(0..1));
    assert_eq!(changes, [Change { at: 0, old: 1, new: 1 }]);
    assert_eq!(all(&text), old);
    assert!(!text.can_redo() && text.can_undo() && !text.is_changed());
}

#[test]
fn a_full_history_keeps_three_quarters() {
    let mut text = Text::new(Vec::new(), 100 * (RECORD + 1)).unwrap();
    for _ in 0..101 {
        assert!(text.change(0..0, b"a").unwrap().is_undoable);
        text.end_group();
    }
    let undos = core::iter::from_fn(|| text.undo(|_| ())).count();
    assert_eq!(undos, 75);
}

#[test]
fn typed_characters_are_one_record() {
    let mut text = Text::new(Vec::new(), RECORD + 100).unwrap();
    for at in 0..100 {
        assert!(text.change(at..at, b"a").unwrap().is_undoable);
    }
    assert!(!text.change(100..100, b"a").unwrap().is_undoable);
}

#[test]
fn the_gap_moves_the_shorter_way() {
    for (gap, moved) in [(5, 5), (20, 10), (49, 10), (51, 90), (80, 90), (95, 95)] {
        let mut text = text([b'a'; 100]);
        text.change(gap - 1..gap, b"b").unwrap();
        assert_eq!(text.slices(0..100)[0].len(), gap);
        assert_eq!(text.bytes(10..90).len(), 80);
        assert_eq!(text.slices(0..100)[0].len(), moved);
    }
}

#[test]
fn a_group_too_large_is_not_undone_in_part() {
    let mut text = Text::new(b"start".to_vec(), 4 * RECORD).unwrap();
    text.change(0..0, b"x").unwrap();
    text.end_group();
    text.change(0..0, &[b'y'; 5 * RECORD]).unwrap();
    text.change(0..0, b"z").unwrap();
    assert!(!text.can_undo() && text.is_changed());
    text.end_group();
    text.change(0..1, b"").unwrap();
    text.undo(|_| ());
    assert_eq!(text.char_at(0), Some(('z', 1)));
    assert!(!text.can_undo() && text.is_changed());
}

#[test]
fn a_range_keeps_its_text() {
    let change = Change { at: 10, old: 4, new: 2 };
    let adjusted = |range| change.adjust(range);
    assert_eq!(adjusted(2..10), 2..10);
    assert_eq!(adjusted(14..20), 12..18);
    assert_eq!(adjusted(5..20), 5..18);
    assert_eq!(adjusted(5..12), 5..10);
    assert_eq!(adjusted(12..20), 12..18);
    assert_eq!(adjusted(11..13), 10..10);
    assert_eq!(adjusted(10..14), 12..12);
    assert_eq!(adjusted(12..12), 10..10);
    assert_eq!(adjusted(14..14), 12..12);
    let put_in = Change { at: 10, old: 0, new: 3 };
    assert_eq!(put_in.adjust(10..10), 10..10);
    assert_eq!(put_in.adjust(10..12), 13..15);
    assert_eq!(put_in.adjust(8..10), 8..10);
    assert_eq!(put_in.adjust(11..11), 14..14);
    assert_eq!(put_in.adjust(5..usize::MAX), 5..usize::MAX);
    assert_eq!(put_in.adjust(usize::MAX..usize::MAX), usize::MAX..usize::MAX);
}

#[test]
fn no_memory_changes_nothing() {
    for (range, new, least) in [(3..5, 9000, 4), (3..5, 1, 2), (0..9000, 0, 2)] {
        for memory in 0.. {
            let mut text = text([b'a'; 9000]);
            let new = vec![b'x'; new];
            let done = with_allocations(memory, || text.change(range.clone(), &new));
            text.buffer.check();
            text.history.check();
            if done.is_ok() {
                assert_eq!(memory, least);
                break;
            }
            assert_eq!(all(&text), [b'a'; 9000]);
            assert!(!text.can_undo() && !text.is_changed());
            text.change(0..9000, b"b").unwrap();
            text.undo(|_| ());
            let done = with_allocations(memory, || text.change(0..0, &[b'x'; 40_000]));
            assert!(done.is_ok() || (text.can_redo() && !text.is_changed()));
        }
    }
    for memory in 0..2 {
        let bytes = vec![b'a'; 9000];
        let is_ok = with_allocations(memory, || Text::new(bytes, LARGE).is_ok());
        assert_eq!(is_ok, memory > 0);
    }
}

#[test]
fn searching_goes_round_the_end() {
    let mut text = text("foo bar foo é\nbar");
    text.change(9..9, b"").unwrap();
    text.change(6..6, b"").unwrap();
    assert_eq!(text.find_literal(b"foo", 0), Some(0..3));
    assert_eq!(text.find_literal(b"foo", 3), Some(8..11));
    assert_eq!(text.find_literal(b"foo", 11), Some(0..3));
    assert_eq!(text.find_literal(b"foo", 99), Some(0..3));
    assert_eq!(text.find_literal(b"o b", 3), Some(2..5));
    assert_eq!(text.find_literal(b"fox", 3), None);
    assert_eq!(text.find_literal(b"", 3), None);
    assert_eq!(text.find_literal(b"\xa9", 0), None);
    assert_eq!(text.find_literal(b"\xc3", 0), None);
    let regexp = Regexp::new("^bar|o+ b").unwrap();
    assert_eq!(text.find(&regexp, 3).unwrap().range(), 15..18);
    assert_eq!(text.find(&regexp, 16).unwrap().range(), 1..5);
    assert!(text.find(&Regexp::new("fox").unwrap(), 3).is_none());
}

#[test]
fn literal_searches_are_those_of_a_slow_one() {
    let mut random = Random::new(7);
    for _ in 0..rounds(3000, 30) {
        let parts = random.below(60);
        let bytes: Vec<u8> = random.bytes(parts);
        let mut text = text(&bytes);
        let starts = starts(&bytes);
        let mut place = || starts[random.below(starts.len())];
        let (from, start, end) = (place(), place(), place());
        let range = start..end.max(start);
        let wanted = &bytes[range.clone()];
        let search = |from: usize| {
            let mut found = (from..bytes.len()).map(|at| at..at + wanted.len());
            found.find(|found| {
                let is_place = |at| starts.binary_search(at).is_ok();
                bytes.get(found.clone()) == Some(wanted)
                    && [found.start, found.end].iter().all(is_place)
            })
        };
        let slow = |from| if wanted.is_empty() { None } else { search(from).or_else(|| search(0)) };
        assert_eq!(text.find_literal(wanted, from), slow(from));
        assert_eq!(text.find_again(range.clone()), slow(range.end));
    }
}

#[test]
fn text_is_found_again() {
    let mut text = text("ab ab  ab");
    assert_eq!(text.find_again(0..2), Some(3..5));
    assert_eq!(text.find_again(7..9), Some(0..2));
    assert_eq!(text.find_again(5..8), Some(5..8));
    assert_eq!(text.find_again(2..2), None);
}

#[test]
fn a_save_that_breaks_off_leaves_nothing_saved() {
    let mut text = text("one");
    assert!(!text.is_changed());
    text.mark_saved(None);
    assert!(text.is_changed());
    text.change(0..0, b"x").unwrap();
    text.undo(|_| {});
    assert!(text.is_changed());
    let mark = text.mark();
    text.mark_saved(Some(mark));
    assert!(!text.is_changed());
}

/// Expect the click at `|` in `marked` to give the text `wanted`.
fn clicked(find: fn(&Text, usize) -> Range<usize>, marked: &str, wanted: &str) {
    let at = marked.find('|').unwrap();
    let text = text(format!("{}{}", &marked[..at], &marked[at + 1..]));
    let range = find(&text, at);
    assert!(range.start <= at && at <= range.end, "{marked}");
    assert_eq!(text.slices(range).concat(), wanted.as_bytes(), "{marked}");
}

#[test]
fn a_double_click_selects() {
    let cases = [
        ("x (|a (b) c) d", "a (b) c"),
        ("x (a (b) c|) d", "a (b) c"),
        ("x (a (|b) c) d", "b"),
        ("f(|)", ""),
        ("{|\n\ta;\n}\n", "\n\ta;\n"),
        ("x <|a> y", "a"),
        ("x «|é» y", "é"),
        ("x «é|» y", "é"),
        ("x '|a b' y", "a b"),
        ("x \"a b|\" y", "a b"),
        ("x '|ab\nc' y", "ab"),
        ("x (|ab y", "ab"),
        ("x ab|) y", "ab"),
        ("one\n|two x\nthree", "two x\n"),
        ("one\ntwo x|\nthree", "two x\n"),
        ("one\ntwo x|", "two x"),
        ("one\n|\nthree", "\n"),
        ("one\n|", ""),
        ("a on|e_2 b", "one_2"),
        ("a |one b", "one"),
        ("a one| b", "one"),
        ("a né|e b", "née"),
        ("don'|t say 'x'", "t"),
        ("don|'t say 'x'", "don"),
        ("'|don't' say", "don't"),
        ("'don't|' say", "don't"),
        ("(b'a'..=b'z|')", "z"),
        ("f'|hi yo'", "hi yo"),
        ("I'm 'x|'", "x"),
        ("x 'y'|", "x 'y'"),
        ("r\"|a\"", "a"),
        ("a + | b", ""),
    ];
    for (marked, wanted) in cases {
        clicked(Text::double_click, marked, wanted);
    }
}

#[test]
fn a_click_of_button_2_finds_a_name() {
    let cases = [
        ("x /usr/gl|enda/a-b.c, y", "/usr/glenda/a-b.c"),
        ("|Put Del", "Put"),
        ("Put| Del", "Put"),
        ("(/tmp/|+Errors)", "/tmp/+Errors"),
        ("a , | b", ""),
    ];
    for (marked, wanted) in cases {
        clicked(Text::name_at, marked, wanted);
    }
}

/// Print the middle and the longest of the times that `act` takes.
pub fn time(name: &str, count: usize, mut act: impl FnMut(usize)) {
    let mut times: Vec<_> = (0..count)
        .map(|n| {
            let start = Instant::now();
            act(n);
            start.elapsed()
        })
        .collect();
    times.sort();
    std::println!("{name}: {:?}, at most {:?}", times[count / 2], times[count - 1]);
}

#[test]
#[ignore = "measures, in a release build"]
fn speed() {
    let line = "The quick brown fox jumps over the lazy d\u{f6}g (once), and\n";
    let bytes = line.repeat(10_000_000 / line.len()).into_bytes();
    let len = bytes.len();
    let mut text = Text::new(bytes.clone(), 1 << 24).unwrap();
    let mut copies: Vec<_> = (0..5).map(|_| bytes.clone()).collect();
    time("load", 5, |n| drop(Text::new(copies.pop().unwrap(), n).unwrap()));
    text.change(len / 2..len / 2, b"x").unwrap();
    time("type in the middle", 100_000, |n| {
        text.change(len / 2 + n..len / 2 + n, b"x").unwrap();
    });
    time("type at one end, then the other", 40, |n| {
        let at = if n % 2 == 0 { 0 } else { text.len() };
        text.change(at..at, b"x").unwrap();
    });
    time("undo all of that", 1, |_| assert!(text.undo(|_| ()).is_some()));
    let lines = text.lines();
    time("find a line", 10_000, |n| {
        assert!(text.line((n * 7919) % lines + 1).is_some());
    });
    time("find the line of a place", 10_000, |n| {
        assert!(text.line_at((n * 7919 * 97) % len) > 0);
    });
    time("find a character", 10_000, |n| {
        assert!(text.after_chars((n * 7919 * 97) % (len / 2)).is_some());
    });
    time("grow", 5, |_| {
        let room = text.len() / 4;
        text.buffer.reserve(room + text.len() / 4).unwrap();
        let bytes = all(&text);
        text = Text::new(bytes, 1 << 24).unwrap();
    });
    time("search for a string that isn't there", 5, |_| {
        assert_eq!(text.find_literal(b"dodo", 100), None);
    });
    let wanted = [&[b' '; 50_000][..], b"y"].concat();
    let mut blanks = Text::new(vec![b' '; 4_000_000], 0).unwrap();
    time("search 4 MB of blanks for 50,000 and a letter", 5, |_| {
        assert_eq!(blanks.find_literal(&wanted, 0), None);
    });
    let regexp = Regexp::new("dodo").unwrap();
    time("search for an expression that isn't there", 3, |_| {
        assert!(text.find(&regexp, 100).is_none());
    });
    text.change(0..0, b" (").unwrap();
    time("double click at a bracket without a partner", 5, |_| {
        assert_eq!(text.double_click(2), 2..5);
    });
    time("a thousand changes from the start to the end", 5, |_| {
        for n in 0..1000 {
            let at = text.len() / 1000 * n;
            text.change(at..at + 1, b"yz").unwrap();
        }
    });
}
