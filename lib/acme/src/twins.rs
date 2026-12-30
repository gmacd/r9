//! Two windows on one text, and more.

extern crate std;

use std::string::ToString;
use std::vec;
use std::vec::Vec;

use input::Key;

use crate::editor::TextId::{self, Body, Tag};
use crate::editor::{Error, Piece, Side, WindowId};
use crate::played::*;
use crate::tests::{Random, rounds};

impl Player {
    fn twin(&mut self, id: WindowId) -> WindowId {
        let new = self.editor.open_twin(id).unwrap();
        self.check();
        new
    }

    /// Run a command as if it were in this text.
    fn order(&mut self, text: TextId, command: &str) -> Result<(), Error> {
        let result =
            self.editor.run(Piece { bytes: command.into(), text, range: 0..0 }, None, &mut || None);
        self.editor.settle().unwrap();
        self.check();
        result.map(drop)
    }
}

#[test]
fn a_twin_has_the_name_the_selection_and_the_place() {
    let (mut p, ids) = Player::new(&[&lines(200)]);
    let one = ids[0];
    p.editor.select(Body(one), 700..705).unwrap();
    p.editor.show(Body(one), 700).unwrap();
    p.check();
    let end = p.said(Tag(one)).len();
    p.editor.change(Tag(one), end..end, b"mine").unwrap();
    let origin = p.origin(one);
    assert!(origin > 0);
    let two = p.twin(one);
    assert_eq!(p.said(Tag(two)), p.said(Tag(one)));
    assert_eq!(p.editor.selection(Body(two)), Ok(700..705));
    assert_eq!(p.origin(two), origin);
    assert_eq!(p.editor.desk.column_of(Body(two)), p.editor.desk.column_of(Body(one)));
}

/// What is typed in one is seen in the other, whose first row and selection stay at their text.
#[test]
fn a_change_moves_the_other_along() {
    let (mut p, ids) = Player::new(&[&lines(200)]);
    let one = ids[0];
    let two = p.twin(one);
    let start = p.said(Body(one)).find("line 100\n").unwrap();
    p.editor.desk.pane_mut(Body(two)).unwrap().set_origin(start);
    p.editor.select(Body(two), start..start + 8).unwrap();
    p.check();
    let place = p.at(Body(one), "line 2\n");
    p.click(1, place).type_all("new\nlines\n");
    assert_eq!(p.origin(two), start + 10);
    assert_eq!(p.selected(Body(two)), "line 100");
    assert!(p.is_filled(Tag(one)) && p.is_filled(Tag(two)));
    let place = p.at(Body(two), "line 100");
    p.click(1, place).type_all("x");
    assert_eq!(p.said(Body(one)), p.said(Body(two)));
    p.run(Tag(two), "Undo").run(Tag(one), "Undo");
    assert_eq!(p.said(Body(one)), lines(200));
    assert!(!p.is_filled(Tag(one)) && !p.is_filled(Tag(two)));
    assert!(!p.said(Tag(two)).contains("Undo") && p.said(Tag(two)).contains("Redo"));
}

#[test]
fn both_show_what_is_typed_at_a_place_that_both_show() {
    let (mut p, ids) = Player::new(&["one\ntwo\n"]);
    let two = p.twin(ids[0]);
    for id in [ids[0], two, ids[0]] {
        let place = p.at(Body(id), "two");
        p.click(1, place).type_all("a\nb\u{8}").type_all(&ESC.to_string());
        p.type_all(&ESC.to_string());
    }
    let word = p.at(Body(two), "two");
    p.click(1, word).hold(1).hold(3).hold(1).hold(5).hold(0);
    assert_eq!(p.said(Body(ids[0])), "one\ntwo\n");
}

/// A chord that is taken back leaves the other window as it was.
#[test]
fn a_chord_that_is_taken_back_leaves_the_other_selection() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let two = p.twin(ids[0]);
    p.editor.select(Body(two), 2..9).unwrap();
    let word = p.at(Body(ids[0]), "two");
    p.click(1, word).hold(1).hold(3);
    assert_eq!(p.selected(Body(two)), "e  t");
    p.hold(1).hold(5).hold(0);
    assert_eq!(p.said(Body(two)), "one two three\n");
    assert_eq!(p.selected(Body(two)), "e two t");
}

#[test]
fn typing_in_one_and_then_the_other_is_two_undos() {
    let (mut p, ids) = Player::new(&["one\ntwo\n"]);
    let two = p.twin(ids[0]);
    let [first, second] = [ids[0], two].map(|id| p.at(Body(id), "one"));
    p.go(first).type_all("a").go(second).type_all("b");
    assert_eq!(p.said(Body(two)).len(), 10);
    p.order(Tag(two), "Undo").unwrap();
    assert_eq!(p.said(Body(two)).len(), 9);
}

#[test]
fn only_the_last_window_asks_for_changes() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let one = ids[0];
    let two = p.twin(one);
    p.editor.change(Body(one), 0..0, b"x").unwrap();
    assert_eq!(p.order(Tag(one), "Del"), Ok(()));
    assert_eq!(p.editor.text(Body(one)).err(), Some(Error::Gone));
    assert_eq!(p.said(Body(two)), "xone\n");
    assert_eq!(p.order(Tag(two), "Del"), Err(Error::Unsaved(two)));
    assert_eq!(p.order(Tag(two), "Del"), Ok(()));
    assert_eq!(p.editor.desk.bodies.iter().count(), 1);
}

/// A column asks for a text only if no other column shows it, and once if it has two windows.
#[test]
fn a_column_asks_for_what_is_only_there() {
    let mut p = Player::sized(2, 1000, 800);
    let one = p.open("/a/f", "one\n");
    let two = p.editor.open_twin(one).unwrap();
    p.editor.change(Body(one), 0..0, b"x").unwrap();
    let column = p.editor.desk.column_of(Body(one)).unwrap();
    assert_eq!(p.order(TextId::Column(column), "Delcol"), Err(Error::UnsavedIn(column)));
    assert_eq!(p.editor.unsaved_in(column).unwrap().collect::<Vec<_>>(), [one]);
    p.editor.change(Body(two), 0..0, b"y").unwrap();
    let bar = p.boxed(Tag(two));
    let blank = p.editor.desk.columns.iter().last().unwrap().area;
    p.go(bar).hold(1).go((blank.left + 100, blank.top + 100)).hold(0);
    assert_ne!(p.editor.desk.column_of(Body(two)), Some(column));
    assert_eq!(p.order(TextId::Column(column), "Delcol"), Ok(()));
    assert_eq!(p.said(Body(two)), "yxone\n");
}

/// The windows that a column asks for come from the top, whichever is the oldest.
#[test]
fn a_column_names_its_windows_from_the_top() {
    let mut p = Player::sized(1, 600, 900);
    let ids = ["/c", "/a", "/b"].map(|name| p.open(name, name));
    ids.iter().for_each(|&id| p.editor.change(Body(id), 0..0, b"x").unwrap());
    let twin = p.editor.open_twin(ids[0]).unwrap();
    p.editor.set_name(twin, b"/0").unwrap();
    let column = p.editor.desk.column_of(Body(twin)).unwrap();
    p.order(TextId::Column(column), "Sort").unwrap();
    let named: Vec<_> = p.editor.unsaved_in(column).unwrap().collect();
    assert_eq!(named, [ids[0], ids[1], ids[2]]);
}

#[test]
fn a_new_name_is_that_of_all() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let two = p.twin(ids[0]);
    let end = p.said(Tag(two)).len();
    p.editor.change(Tag(two), end..end, b"own words").unwrap();
    let name = p.at(Tag(ids[0]), "file");
    p.click(1, name).type_all("my");
    assert_eq!(p.editor.name(two), Ok(&b"/a/myfile"[..]));
    assert!(p.said(Tag(two)).ends_with("own words"));
    assert!(p.said(Tag(two)).contains("Put") && p.said(Tag(ids[0])).contains("Put"));
    p.editor.set_name(two, b"/b").unwrap();
    assert_eq!(p.editor.name(ids[0]), Ok(&b"/b"[..]));
    assert_eq!(p.editor.name(ids[1]), Ok(&b"/a/file"[..]));
}

/// A name that the program gives isn't taken back by one that is being changed with the mouse.
#[test]
fn a_name_that_is_given_during_a_chord_stays() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let two = p.twin(ids[0]);
    let name = p.at(Tag(ids[0]), "/a/file");
    p.click(1, (name.0 - 1, name.1)).hold(1).hold(3);
    assert_eq!(p.editor.name(ids[0]), Ok(&b""[..]));
    p.editor.set_name(two, b"/b").unwrap();
    p.hold(0);
    assert_eq!(
        ids.iter().chain([&two]).map(|&id| p.editor.name(id).unwrap().to_vec()).collect::<Vec<_>>(),
        [b"/b", b"/b"]
    );
}

#[test]
fn a_tracked_range_outlives_the_window() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let track = p.editor.track(Body(ids[0]), 4..7).unwrap();
    let two = p.twin(ids[0]);
    assert_eq!(p.editor.home(track), Ok(Body(ids[0])));
    p.editor.close(ids[0]).unwrap();
    p.editor.change(Body(two), 0..0, b"x").unwrap();
    assert_eq!((p.editor.home(track), p.editor.tracked(track)), (Ok(Body(two)), Ok(5..8)));
    p.editor.close(two).unwrap();
    assert_eq!(p.editor.tracked(track), Err(Error::Gone));
}

/// Where the end is in sight it is after more is put in there, and only there.
#[test]
fn each_window_follows_the_end_by_itself() {
    let (mut p, ids) = Player::new(&[&lines(200)]);
    let two = p.twin(ids[0]);
    let len = p.said(Body(two)).len();
    p.editor.show(Body(two), len).unwrap();
    p.check();
    p.editor.change(Body(ids[0]), len..len, lines(50).as_bytes()).unwrap();
    p.check();
    assert_eq!(p.origin(ids[0]), 0);
    let end = p.said(Body(two)).len();
    assert!(p.editor.spot(Body(two), end).unwrap().is_some());
}

#[test]
fn windows_are_sorted_by_name() {
    let mut p = Player::sized(1, 600, 900);
    let ids = ["/b", "/c", "/a/x", "/a", "/b"].map(|name| p.open(name, name));
    let heights = |p: &Player| ids.map(|id| p.area(Body(id)).height());
    let before = heights(&p);
    let column = p.editor.desk.column_of(Body(ids[0])).unwrap();
    p.order(TextId::Column(column), "Sort").unwrap();
    let order: Vec<_> = p.editor.windows().collect();
    assert_eq!(order, [ids[3], ids[2], ids[0], ids[4], ids[1]]);
    assert_eq!(heights(&p), before);
    p.order(Tag(ids[1]), "Sort").unwrap();
    assert_eq!(p.editor.windows().collect::<Vec<_>>(), order);
    p.click(3, p.boxed(Tag(ids[1])));
    p.editor.set_name(ids[1], b"/0").unwrap();
    p.order(Tag(ids[1]), "Sort").unwrap();
    assert_eq!(p.editor.windows().next(), Some(ids[1]));
    assert!(p.area(Body(ids[1])).height() > 0);
}

/// Bytes that are whole characters however they are put together.
fn words(random: &mut Random, count: usize) -> Vec<u8> {
    let parts = ["a", " ", "\n", "é", "€", "\t", "two\n", ""];
    (0..count).flat_map(|_| parts[random.below(parts.len())].bytes()).collect()
}

/// Windows made and closed at random, with changes and undos in any of them, have the text that a
/// list of versions has.  A selection that a change doesn't touch keeps its bytes.
#[test]
fn random_twins_are_one_text() {
    for seed in 0..rounds(20, 1) {
        let mut random = Random::new(seed);
        let first = words(&mut random, 12);
        let mut p = Player::sized(2, 500, 400);
        let name = b"/a/file";
        let mut ids = vec![p.editor.open(name, first.clone(), Side::Active).unwrap()];
        let (mut versions, mut now) = (vec![first], 0);
        for step in 0..if cfg!(miri) { 20 } else { 80 } {
            let id = ids[random.below(ids.len())];
            let len = versions[now].len();
            match random.below(12) {
                0 if ids.len() < 5 => ids.push(p.editor.open_twin(id).unwrap()),
                1 if ids.len() > 1 => {
                    ids.retain(|&other| other != id);
                    p.order(Tag(id), "Del").unwrap();
                }
                2 => p.order(Tag(id), "Sort").unwrap(),
                3 | 4 => {
                    let start = random.below(len + 1);
                    p.editor.select(Body(id), start..start + random.below(9)).unwrap();
                }
                5 => p.editor.show(Body(id), random.below(len + 1)).unwrap(),
                6 | 7 => {
                    let is_redo = random.below(3) == 0;
                    let to = if is_redo { now + 1 } else { now.wrapping_sub(1) };
                    p.order(Tag(id), if is_redo { "Redo" } else { "Undo" }).unwrap();
                    now = if to < versions.len() { to } else { now };
                }
                kind => {
                    let held = |p: &Player| -> Vec<_> {
                        ids.iter().map(|&id| p.editor.selection(Body(id)).unwrap()).collect()
                    };
                    p.editor.reveal(id).unwrap();
                    let old = held(&p);
                    let old_text = versions[now].clone();
                    let is_seen = p.editor.desk.pane(Body(id)).unwrap().is_seen();
                    let (range, new) = if kind == 8 && is_seen {
                        p.editor.enter(Body(id));
                        p.pointer.x = -1;
                        p.send().unwrap();
                        p.editor.key(Key::Typed('x')).unwrap();
                        p.editor.end_group(Body(id)).unwrap();
                        (
                            old[ids.iter().position(|&other| other == id).unwrap()].clone(),
                            vec![b'x'],
                        )
                    } else {
                        let range = p.editor.selection(Body(id)).unwrap();
                        let new = words(&mut random, 4);
                        p.editor.end_group(Body(id)).unwrap();
                        p.editor.change(Body(id), range.clone(), &new).unwrap();
                        p.editor.end_group(Body(id)).unwrap();
                        (range, new)
                    };
                    let text = [&old_text[..range.start], &new, &old_text[range.end..]].concat();
                    let after = held(&p);
                    for ((&other, old), after) in ids.iter().zip(&old).zip(after) {
                        if other == id {
                            continue;
                        }
                        let added = match () {
                            _ if old.end <= range.start => None,
                            _ if old.start >= range.end && !old.is_empty() => Some(new.len()),
                            _ => continue,
                        };
                        let moved = |at| added.map_or(at, |added| at + added - range.len());
                        assert_eq!(
                            after,
                            moved(old.start)..moved(old.end),
                            "seed {seed}, step {step}"
                        );
                    }
                    if text != old_text || !range.is_empty() {
                        versions.truncate(now + 1);
                        versions.push(text);
                        now += 1;
                    }
                }
            }
            p.check();
            for &id in &ids {
                assert_eq!(p.bytes(Body(id)), versions[now], "seed {seed}, step {step}");
                let twins: Vec<_> = p.editor.twins(id).unwrap().collect();
                assert_eq!(twins.len(), ids.len());
            }
        }
    }
}
