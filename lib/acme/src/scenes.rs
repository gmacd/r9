//! What a user does, one test for each thing.  They take too long under Miri, which has the
//! random events.

extern crate std;

use std::format;
use std::string::ToString;
use std::vec;
use std::vec::Vec;

use font::HEIGHT;
use input::Key;

use crate::area::Rect;
use crate::desk::{Boxed, Hit};
use crate::editor::TextId::{self, Body, Tag};
use crate::editor::{Error, Piece, Side, Task};
use crate::look::{MARGIN, RULE};
use crate::mouse::DELAY;
use crate::played::*;
use crate::testalloc::with_allocations;
use crate::tests::{Screen, time};

#[test]
fn button_1_selects_and_double_clicks() {
    let (mut p, ids) = Player::new(&["one two (three four)\nfive\n"]);
    let body = Body(ids[0]);
    let (from, to) = (p.at(body, "ne"), p.at(body, "wo"));
    p.sweep(1, from, to);
    assert_eq!(p.selected(body), "ne t");
    p.sweep(1, to, from);
    assert_eq!(p.selected(body), "ne t");
    p.click(1, to).hold(1).go((300, 700)).hold(0);
    assert_eq!(p.selected(body), "two");
    p.hold(1).hold(0);
    assert_eq!(p.selected(body), "");
    let inside = p.at(body, "three");
    p.click(1, inside).hold(1).hold(0);
    assert_eq!(p.selected(body), "three four");
    p.click(1, inside).wait(600).hold(1).hold(0);
    assert_eq!(p.selected(body), "");
    p.pointer.ms = u32::MAX - 1015;
    p.click(1, inside).hold(1).hold(0);
    assert_eq!(p.selected(body), "three four");
}

#[test]
fn a_sweep_past_an_edge_scrolls() {
    let (mut p, ids) = Player::new(&[&lines(200)]);
    let body = Body(ids[0]);
    let from = p.at(body, "line 3\n");
    let below = p.area(body).bottom + 5;
    p.go(from).hold(1);
    assert!(!p.editor.is_repeating());
    p.go((from.0, below));
    assert!(p.editor.is_repeating());
    p.tick(10);
    assert_eq!(p.origin(ids[0]), lines(10).len());
    p.tick(300);
    assert!(p.selected(body).ends_with("line 199\n"));
    assert!(p.selected(body).starts_with("line 3\n"));
    p.go((from.0, 0)).tick(300).hold(0);
    assert_eq!(p.selected(body), "line 0\nline 1\nline 2\n");
    assert!(!p.editor.is_repeating());
}

#[test]
fn chords_cut_paste_and_snarf() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let body = Body(ids[0]);
    let word = p.at(body, "two");
    let cut = "one  three\n";
    p.click(1, word).hold(1).hold(3).hold(1).hold(0);
    assert_eq!((p.said(body).as_str(), p.editor.snarf()), (cut, &b"two"[..]));
    let start = p.at(body, "ne");
    p.click(1, start).hold(1).hold(5).hold(0);
    assert_eq!(p.said(body), "two  three\n");
    assert_eq!(p.selected(body), "two");
    p.run(Tag(ids[0]), "Undo");
    assert_eq!(p.said(body), cut);
    assert_eq!(p.selected(body), "one");
    p.run(Tag(ids[0]), "Undo");
    assert_eq!(p.said(body), "one two three\n");
    assert!(!p.is_filled(Tag(ids[0])));
}

#[test]
fn the_other_chord_takes_the_first_back() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let body = Body(ids[0]);
    let word = p.at(body, "two");
    for snarf in [[3, 1, 5, 1], [3, 5, 4, 0], [3, 3, 7, 0]] {
        p.editor.set_snarf(vec![]);
        p.click(1, word).hold(1);
        for buttons in snarf {
            p.hold(buttons);
        }
        p.hold(0);
        assert_eq!(p.said(body), "one two three\n");
        assert_eq!(p.selected(body), "two");
        assert_eq!(p.editor.snarf(), b"two");
        assert_eq!(p.editor.is_unsaved(ids[0]), Ok(false));
        assert!(!p.said(Tag(ids[0])).contains("Undo"));
    }
    p.editor.set_snarf(b"2".to_vec());
    p.click(1, word).hold(1).hold(5).hold(1);
    assert_eq!(p.said(body), "one 2 three\n");
    p.hold(3).hold(0);
    assert_eq!((p.said(body).as_str(), p.editor.snarf()), ("one two three\n", &b"2"[..]));
    assert_eq!(p.editor.is_unsaved(ids[0]), Ok(false));
}

#[test]
fn a_chord_takes_only_its_own_change_back() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let body = Body(ids[0]);
    let word = p.at(body, "two");
    p.click(1, word).hold(1).hold(3).hold(0);
    let start = p.at(body, "ne");
    p.click(1, start).wait(1000).hold(1).hold(3).hold(1).hold(5).hold(0);
    assert_eq!(p.said(body), "otwone  three\n");
    p.click(1, start).hold(1).hold(3).hold(1);
    p.editor.change(body, 8..8, b"!").unwrap();
    p.hold(5).hold(0);
    assert_eq!(p.said(body), "otwone  three\n!");
    let word = p.at(body, "three");
    p.click(1, word).hold(1).hold(3).hold(1);
    p.editor.mark(ids[0]).unwrap();
    p.hold(5).hold(1);
    assert_eq!(p.said(body), "otwone  three\n!");
    p.hold(3).hold(0);
    assert_eq!(p.said(body), "otwone  \n!");
}

#[test]
fn button_2_runs_what_it_is_swept_over() {
    let (mut p, ids) = Player::new(&["grep -n main.c x\n"]);
    let body = Body(ids[0]);
    let (from, to) = (p.at(body, "grep"), p.at(body, "main"));
    p.sweep(2, from, to);
    let Some(Task::Run { command, argument: None }) = p.task() else { panic!() };
    assert_eq!(command, Piece { bytes: b"grep -n ".to_vec(), text: body, range: 0..8 });
    let place = p.at(body, "in.c");
    p.click(2, place);
    assert_eq!(p.command(), Some(("main.c".into(), None)));
    p.sweep(1, from, to).click(2, from);
    assert_eq!(p.command(), Some(("grep -n ".into(), None)));
    let blank = (900, p.area(body).bottom - 10);
    p.click(1, blank).click(2, blank);
    assert_eq!(p.command(), None);
}

#[test]
fn a_sweep_has_its_own_colour_and_leaves_the_selection() {
    let (mut p, ids) = Player::new(&["one two three four\n"]);
    let body = Body(ids[0]);
    let (one, two, four) = (p.at(body, "one"), p.at(body, "two"), p.at(body, "four"));
    p.sweep(1, one, two);
    let plain = p.color(four);
    let selected = p.color((one.0 - 1, one.1 - 8));
    for (button, colour) in [(2, 0xffa8_1818), (4, 0xff10_6c20)] {
        p.go(one).hold(button).go(four);
        assert_eq!(p.color((one.0 - 1, one.1 - 8)), colour);
        p.hold(0);
        assert_eq!(p.color((one.0 - 1, one.1 - 8)), selected);
        assert_eq!(p.selected(body), "one ");
        assert!(p.task().is_some());
    }
    assert_ne!(plain, selected);
}

#[test]
fn a_button_1_added_to_2_gives_the_argument() {
    let (mut p, ids) = Player::new(&["one two\n", "cat main.c\n"]);
    let (other, body) = (Body(ids[0]), Body(ids[1]));
    let (one, two) = (p.at(other, "one"), p.at(other, "two"));
    let cat = p.at(body, "cat");
    p.sweep(1, one, two).go(cat).hold(2).hold(3).hold(2).hold(0);
    let Some(Task::Run { command, argument: Some(argument) }) = p.task() else { panic!() };
    assert_eq!((command.bytes, command.text), (b"cat".to_vec(), body));
    assert_eq!(argument, Piece { bytes: b"one ".to_vec(), text: other, range: 0..4 });
    let name = p.at(body, "in.c");
    p.click(1, name).go(cat).hold(2).hold(3).hold(1).hold(0);
    assert_eq!(p.command(), Some(("cat".into(), Some("main.c".into()))));
}

#[test]
fn other_buttons_give_a_sweep_up() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let word = p.at(Body(ids[0]), "two");
    for buttons in [[2, 6, 2], [4, 5, 4], [4, 6, 4], [2, 3, 7]] {
        p.click(1, word);
        for held in buttons {
            p.hold(held);
        }
        p.hold(0);
        assert_eq!(p.task(), None);
        assert_eq!(p.said(Body(ids[0])), "one two\n");
    }
    p.go(word).hold(2).type_all("x").hold(0);
    assert_eq!(p.task(), None);
}

#[test]
fn releases_that_are_left_out_are_seen() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let body = Body(ids[0]);
    let (one, two) = (p.at(body, "one"), p.at(body, "two"));
    p.go(two).hold(2).go(one);
    p.pointer.x = two.0;
    p.hold(1);
    assert_eq!(p.command(), Some(("two".into(), None)));
    p.go(one).hold(4);
    assert_eq!(p.selected(body), "one ");
    p.go(two).hold(2);
    assert!(matches!(p.task(), Some(Task::Look { wanted, .. }) if wanted.bytes == b"one "));
}

#[test]
fn button_3_looks_for_text() {
    let (mut p, ids) = Player::new(&["see main.c:12 there\n"]);
    let body = Body(ids[0]);
    let place = p.at(body, "in.c");
    p.click(4, place);
    let wanted = Piece { bytes: b"main.c".to_vec(), text: body, range: 4..10 };
    assert_eq!(p.task(), Some(Task::Look { wanted, click: Some(6) }));
    let to = p.at(body, " there");
    p.sweep(4, place, to);
    let wanted = Piece { bytes: b"in.c:12".to_vec(), text: body, range: 6..13 };
    assert_eq!(p.task(), Some(Task::Look { wanted, click: None }));
}

#[test]
fn a_mouse_with_one_button_has_the_others_by_ctrl_and_alt() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let word = p.at(Body(ids[0]), "two");
    p.editor.key(Key::Down(CTRL)).unwrap();
    p.go(word).hold(1);
    p.editor.key(Key::Up("")).unwrap();
    p.hold(0);
    assert_eq!(p.command(), Some(("two".into(), None)));
    p.editor.key(Key::Down(ALT)).unwrap();
    p.click(1, word);
    assert!(matches!(p.task(), Some(Task::Look { .. })));
}

#[test]
fn keys_go_to_the_text_under_the_mouse() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let [first, second] = [Body(ids[0]), Body(ids[1])];
    let (at, other) = (p.at(first, "one"), p.at(second, "two"));
    p.click(1, at).go(other).type_all("x");
    assert_eq!((p.said(first).as_str(), p.said(second).as_str()), ("one\n", "xtwo\n"));
    let rule = (300, p.area(Tag(ids[1])).top - 1);
    assert_eq!(p.editor.desk.hit(rule.0, rule.1), Hit::Nothing);
    p.go(rule).type_all("y");
    assert_eq!(p.said(second), "xytwo\n");
    let name = p.at(Tag(ids[0]), "file");
    p.click(1, name).type_all("my");
    assert_eq!(p.editor.name(ids[0]), Ok(&b"/a/myfile"[..]));
}

#[test]
fn a_run_of_typing_is_one_undo() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let (body, tag) = (Body(ids[0]), Tag(ids[0]));
    let word = p.at(body, "two");
    p.click(1, word).type_all("ab\u{8}c ");
    p.press(LEFT).type_all("d");
    p.click(1, word).type_all("e");
    assert_eq!(p.said(body), "one eacd two\n");
    for text in ["one acd two\n", "one ac two\n", "one two\n"] {
        p.run(tag, "Undo");
        assert_eq!(p.said(body), text);
    }
    assert!(!p.said(tag).contains("Undo"));
    p.run(tag, "Redo").run(tag, "Redo");
    assert_eq!(p.said(body), "one acd two\n");
    assert_eq!(p.selected(body), "d");
}

#[test]
fn escape_selects_what_was_typed_and_then_cuts_it() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let body = Body(ids[0]);
    let at = p.at(body, "ne");
    p.click(1, at).type_all("ab\u{8}cd");
    p.editor.change(body, 0..0, b">> ").unwrap();
    p.type_all("e").type_all(&ESC.to_string());
    assert_eq!(p.selected(body), "acde");
    p.type_all(&ESC.to_string());
    assert_eq!((p.said(body).as_str(), p.editor.snarf()), (">> one\n", &b"acde"[..]));
    p.type_all("xy").type_all(&ESC.to_string());
    assert_eq!(p.selected(body), "xy");
    p.press(RIGHT).type_all(&ESC.to_string());
    assert_eq!(p.selected(body), "");
}

#[test]
fn keys_erase_and_move() {
    let cases = [
        ("one two, |three", "\u{8}", "one two,|three"),
        ("one two, |three", "\u{17}", "one |three"),
        ("a\none two|\n", "\u{15}", "a\n|\n"),
        ("a\n|b", "\u{15}", "a\n|b"),
        ("a|bc", "\u{7f}", "a|c"),
        ("|a", "\u{8}", "|a"),
        ("a|", "\u{7f}", "a|"),
        ("a\nbcd|e\nf", "\u{1}", "a\n|bcde\nf"),
        ("a\nb|cde\nf", "\u{5}", "a\nbcde|\nf"),
        ("a\nb|", "\u{5}", "a\nb|"),
        ("a|b", LEFT, "|ab"),
        ("a|é", RIGHT, "aé|"),
        ("a|b", "\u{3}\u{0}\r", "a|b"),
    ];
    for (before, keys, after) in cases {
        let at = before.find('|').unwrap();
        let (mut p, ids) = Player::new(&[&before.replace('|', "")]);
        let body = Body(ids[0]);
        p.editor.select(body, at..at).unwrap();
        let place = p.spot(body, at);
        p.go(place);
        if keys == LEFT || keys == RIGHT {
            p.press(keys)
        } else {
            p.type_all(keys)
        };
        let mut said = p.said(body);
        said.insert(p.editor.selection(body).unwrap().end, '|');
        assert_eq!(said, after, "{before:?} {keys:?}");
    }
    let (mut p, ids) = Player::new(&["one two three"]);
    let body = Body(ids[0]);
    let place = p.at(body, "two");
    p.click(1, place).hold(1).hold(0).type_all("\u{8}");
    assert_eq!((p.said(body).as_str(), p.editor.snarf()), ("one three", &b"two"[..]));
}

#[test]
fn keys_that_scroll_leave_the_selection_and_repeat() {
    let (mut p, ids) = Player::new(&[&lines(300)]);
    let body = Body(ids[0]);
    let at = p.at(body, "line 2\n");
    p.click(1, at).press(DOWN);
    let half = p.origin(ids[0]);
    assert_eq!(half, lines(p.body(ids[0]).1 / 40).len());
    p.press(DOWN).press(PAGE_UP);
    assert_eq!(p.origin(ids[0]), half);
    p.press(END);
    assert!(p.origin(ids[0]) > lines(250).len());
    p.press(HOME);
    assert_eq!((p.origin(ids[0]), p.editor.selection(body).unwrap().start), (0, 14));
    p.editor.key(Key::Down(DOWN)).unwrap();
    assert!(p.editor.is_repeating());
    p.tick(DELAY);
    assert_eq!(p.origin(ids[0]), half);
    p.tick(3);
    assert_eq!(p.origin(ids[0]), lines(4 * (p.body(ids[0]).1 / 40)).len());
    p.editor.key(Key::Up("")).unwrap();
    assert!(!p.editor.is_repeating());
    p.type_all("x");
    assert!(p.origin(ids[0]) < 14);
}

#[test]
fn the_wheel_and_the_bar_scroll() {
    let (mut p, ids) = Player::new(&["one\n", &lines(300)]);
    let area = p.area(Body(ids[1]));
    p.go((area.left + 100, area.top + 50)).hold(16).hold(16);
    assert_eq!(p.origin(ids[1]), lines(6).len());
    let tag = p.boxed(Tag(ids[1]));
    p.go(tag).hold(8);
    assert_eq!(p.origin(ids[1]), lines(3).len());
    let bar = (area.left + 5, area.top + 100);
    p.go(bar).hold(4);
    assert_eq!(p.origin(ids[1]), lines(8).len());
    p.tick(DELAY);
    assert_eq!(p.origin(ids[1]), lines(8).len());
    p.tick(2).hold(0).tick(5);
    assert_eq!(p.origin(ids[1]), lines(18).len());
    p.click(1, bar);
    assert_eq!(p.origin(ids[1]), lines(13).len());
    p.go(bar).hold(2).go((bar.0, area.bottom + 50)).hold(0);
    assert_eq!(p.origin(ids[1]), lines(300).len());
    p.go((bar.0, area.top)).hold(2).hold(0);
    assert_eq!(p.origin(ids[1]), 0);
}

#[test]
fn a_tag_is_written_again_and_has_the_name() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let (body, tag) = (Body(ids[0]), Tag(ids[0]));
    assert_eq!(p.said(tag), "/a/file Del Snarf | Look ");
    let word = p.at(body, "one");
    p.click(1, word).type_all("x");
    assert_eq!(p.said(tag), "/a/file Del Snarf Undo Put | Look ");
    let commands = p.at(tag, "arf");
    p.click(1, commands).type_all("zz z");
    assert_eq!(p.said(tag), "/a/file Del Snarf Undo Put | Look ");
    let end = p.at(tag, " Look");
    p.click(1, end).type_all(" mine");
    assert_eq!(p.said(tag), "/a/file Del Snarf Undo Put | mine Look ");
    let end = p.at(tag, " Del");
    p.click(1, end).type_all("2");
    assert_eq!(p.editor.name(ids[0]), Ok(&b"/a/file2"[..]));
    assert_eq!(p.editor.selection(tag), Ok(8..8));
    let len = p.said(tag).len();
    p.editor.select(tag, 0..len).unwrap();
    p.type_all("new");
    assert_eq!(p.said(tag), "new Del Snarf Undo Put |");
    p.editor.set_name(ids[0], b"/lib/").unwrap();
    assert_eq!(p.said(tag), "/lib/ Del Snarf Undo Put |");
    assert!(p.is_filled(tag));
    p.editor.set_kept(ids[0], false).unwrap();
    assert_eq!(p.said(tag), "/lib/ Del Snarf Undo |");
    assert!(!p.is_filled(tag));
    p.editor.set_kept(ids[0], true).unwrap();
    p.editor.set_name(ids[0], b"").unwrap();
    assert_eq!(p.said(tag), " Del Snarf Undo |");
    assert!(p.is_filled(tag));
}

#[test]
fn tags_grow_and_shrink() {
    let (mut p, ids) = Player::new(&["one\n", "two\n", "three\n"]);
    let tag = Tag(ids[1]);
    let (_, before) = p.body(ids[1]);
    let end = p.at(tag, "Look");
    p.click(1, end).type_all(&"word ".repeat(12));
    assert_eq!(p.area(tag).height(), 2 * HEIGHT);
    assert_eq!(p.body(ids[1]).1, before - HEIGHT);
    p.type_all(&"word ".repeat(200));
    let height = p.area(tag).height();
    assert!(height > 8 * HEIGHT && height <= 12 * HEIGHT);
    let caret = p.editor.selection(tag).unwrap().start;
    p.spot(tag, caret);
    p.type_all(&ESC.to_string()).type_all(&ESC.to_string());
    assert_eq!(p.area(tag).height(), HEIGHT);
    let column = TextId::Column(p.editor.desk.column_of(tag).unwrap());
    let end = p.at(column, "New");
    p.click(1, end).type_all(&"word ".repeat(12));
    assert_eq!(p.area(column).height(), 2 * HEIGHT);
    let end = p.at(TextId::Screen, "Exit");
    p.click(1, end).type_all("\n\n");
    assert_eq!(p.area(TextId::Screen).height(), 3 * HEIGHT);
}

#[test]
fn a_click_in_the_box_grows_a_window() {
    let (mut p, ids) = Player::new(&["a\n".repeat(99).as_str(); 3]);
    let heights = |p: &Player| [ids[0], ids[1], ids[2]].map(|id| p.body(id).1);
    let before = heights(&p);
    let boxed = p.boxed(Tag(ids[1]));
    p.click(1, boxed);
    let grown = heights(&p);
    assert_eq!(grown[1], before[1] + 100);
    assert_eq!(grown.iter().sum::<usize>(), before.iter().sum());
    let boxed = p.boxed(Tag(ids[1]));
    p.click(2, boxed);
    assert_eq!(heights(&p), [0, before.iter().sum(), 0]);
    let shown = heights(&p);
    let boxed = p.boxed(Tag(ids[1]));
    p.click(4, boxed);
    assert!(p.body(ids[1]).1 > shown[1]);
    assert!(p.area(Tag(ids[0])).is_empty() && p.area(Tag(ids[2])).is_empty());
    assert!(p.is_filled(TextId::Column(p.editor.desk.column_of(Tag(ids[0])).unwrap())));
    p.editor.select(Body(ids[2]), 0..1).unwrap();
    p.check();
    assert_eq!(heights(&p), shown);
    for button in [1, 2, 4] {
        for held in [4, button] {
            let boxed = p.boxed(Tag(ids[1]));
            p.click(held, boxed);
        }
        assert_eq!(heights(&p), shown);
    }
}

#[test]
fn a_window_is_dragged_by_its_box() {
    let (mut p, ids) = Player::new(&["a\n".repeat(99).as_str(); 3]);
    let order = |p: &Player| p.editor.windows().collect::<Vec<_>>();
    let boxed = p.boxed(Tag(ids[2]));
    let before = order(&p);
    p.sweep(1, boxed, (boxed.0 + 30, boxed.1 - 40));
    assert_eq!(order(&p), before);
    let top = p.area(Tag(ids[2])).top;
    assert_eq!(top, boxed.1 - 40 + RULE);
    let target = p.area(Body(ids[0]));
    let boxed = p.boxed(Tag(ids[2]));
    p.sweep(2, boxed, (100, target.top + 60));
    assert_eq!(p.area(Tag(ids[2])).top, target.top + 60 + RULE);
    assert_eq!(p.body(ids[0]).1, 60);
    let boxed = p.boxed(Tag(ids[2]));
    let last = p.editor.desk.columns.len() - 1;
    p.sweep(4, boxed, (900, 700));
    assert_eq!(p.editor.desk.columns.get(last).windows.get(0).id, ids[2]);
    let (_, height) = p.body(ids[2]);
    assert_eq!(height, 800 - 3 * HEIGHT - 2 * RULE as usize);
    let boxed = p.boxed(Tag(ids[0]));
    p.sweep(1, boxed, (900, 25));
    let windows = &p.editor.desk.columns.get(last).windows;
    assert_eq!([windows.get(0).id, windows.get(1).id], [ids[0], ids[2]]);
}

#[test]
fn a_column_is_dragged_by_its_box() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let columns = |p: &Player| p.editor.desk.columns.iter().map(|c| c.id).collect::<Vec<_>>();
    let [first, second] = columns(&p)[..] else { panic!() };
    let boxed = p.boxed(TextId::Column(second));
    p.sweep(1, boxed, (700, 300));
    assert_eq!(columns(&p), [first, second]);
    assert_eq!(p.area(TextId::Column(second)).left, 700 + RULE + MARGIN);
    let boxed = p.boxed(TextId::Column(first));
    p.sweep(1, boxed, (400, 300));
    assert_eq!(columns(&p), [second, first]);
    assert_eq!(p.area(Body(ids[0])).left, 400 + RULE);
    let boxed = p.boxed(TextId::Column(first));
    p.sweep(1, boxed, (3, 300));
    assert_eq!(columns(&p), [first, second]);
}

#[test]
fn new_windows_go_where_there_is_room() {
    let (mut p, ids) = Player::new(&["a\n".repeat(99).as_str()]);
    let whole = p.body(ids[0]).1;
    let second = p.open("/b", &"b\n".repeat(4));
    let halved = p.body(ids[0]).1;
    assert!(halved.abs_diff(whole / 2) < 30);
    let third = p.open("/c", "c\n");
    assert_eq!(p.body(ids[0]).1, halved);
    assert_eq!(p.body(second).1, 5 * HEIGHT);
    assert!(p.body(third).1 > 0);
    let right = p.editor.open(b"/+Errors", vec![], Side::Right).unwrap();
    assert!(p.area(Body(right)).left > 400);
    let place = p.area(Body(right));
    p.click(1, (place.left + 100, place.top + 100));
    let next = p.open("/d", "d\n");
    assert!(p.area(Body(next)).left > 400);
}

#[test]
fn commands_open_and_close() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let column = |p: &Player, at: usize| TextId::Column(p.editor.desk.columns.get(at).id);
    let right = column(&p, 1);
    p.run(right, "New");
    assert_eq!(p.editor.desk.columns.get(1).windows.len(), 1);
    p.run(TextId::Screen, "Newcol");
    assert_eq!(p.editor.desk.columns.len(), 3);
    let at = p.at(TextId::Screen, "Exit");
    p.click(2, at);
    assert_eq!(p.command(), Some(("Exit".into(), None)));
    let word = p.at(Body(ids[0]), "one");
    p.click(1, word).type_all("x");
    for _ in 0..2 {
        let at = p.at(Tag(ids[0]), "Del");
        p.go(at).hold(2);
        p.pointer.buttons = 0;
        assert_eq!(p.send(), Err(Error::Unsaved(ids[0])));
        p.check();
        let word = p.at(Body(ids[0]), "one");
        p.go(word).type_all("y");
    }
    assert_eq!(p.editor.check_saved(ids[0]), Err(Error::Unsaved(ids[0])));
    assert_eq!(p.editor.check_saved(ids[0]), Ok(()));
    p.run(Tag(ids[0]), "Del");
    assert_eq!(p.editor.text(Body(ids[0])).err(), Some(Error::Gone));
    let left = column(&p, 0);
    p.run(left, "Delcol");
    assert_eq!(p.editor.close(ids[1]), Err(Error::Gone));
    while !p.editor.desk.columns.is_empty() {
        let first = column(&p, 0);
        p.run(first, "Delcol");
    }
    assert_eq!(p.editor.last(), None);
    p.open("/again", "text");
}

#[test]
fn commands_cut_and_paste_where_was_selected() {
    let (mut p, ids) = Player::new(&["one two\n", "three\n"]);
    let body = Body(ids[0]);
    let two = p.at(body, "two");
    p.click(1, two).hold(1).hold(0);
    p.run(Tag(ids[1]), "Snarf");
    let column = TextId::Column(p.editor.desk.columns.get(1).id);
    p.run(column, "Cut").run(column, "Paste");
    assert_eq!((p.said(body).as_str(), p.selected(body).as_str()), ("one two\n", "two"));
    let three = p.at(Body(ids[1]), "three");
    p.click(1, three).run(column, "Paste");
    assert_eq!(p.said(Body(ids[1])), "twothree\n");
    p.editor.change(column, 0..0, b"Undo ").unwrap();
    p.run(column, "Undo");
    assert_eq!(p.said(Body(ids[1])), "three\n");
}

#[test]
fn a_save_that_is_told_of_empties_the_box() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let word = p.at(Body(ids[0]), "one");
    p.click(1, word).type_all("x");
    let mark = p.editor.mark(ids[0]).unwrap();
    p.editor.mark_saved(ids[0], Some(mark)).unwrap();
    p.check();
    assert!(!p.is_filled(Tag(ids[0])));
    assert!(!p.said(Tag(ids[0])).contains("Put"));
    let mark = p.editor.mark(ids[0]).unwrap();
    p.type_all("y");
    p.editor.mark_saved(ids[0], Some(mark)).unwrap();
    assert!(p.is_filled(Tag(ids[0])));
    p.run(Tag(ids[0]), "Undo");
    assert!(!p.is_filled(Tag(ids[0])));
    p.editor.mark_saved(ids[0], None).unwrap();
    assert!(p.is_filled(Tag(ids[0])));
}

#[test]
fn what_a_program_prints_is_followed() {
    let (mut p, ids) = Player::new(&["start\n"]);
    let body = Body(ids[0]);
    for n in 0..100 {
        let len = p.editor.text(body).unwrap().len();
        p.editor.change(body, len..len, format!("{n}\n").as_bytes()).unwrap();
    }
    p.at(body, "99\n");
    p.press(HOME);
    let len = p.editor.text(body).unwrap().len();
    p.go((100, 300)).press(HOME);
    p.editor.change(body, len..len, b"more\n").unwrap();
    assert_eq!(p.origin(ids[0]), 0);
    p.run(Tag(ids[0]), "Undo");
    assert_eq!(p.said(body), "start\n");
}

#[test]
fn what_is_swept_stays_at_its_text() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let body = Body(ids[0]);
    let (two, three) = (p.at(body, "two"), p.at(body, "three"));
    p.go(two).hold(1).go(three);
    p.editor.change(body, 0..0, b"new ").unwrap();
    p.check();
    assert_eq!(p.selected(body), "two ");
    let three = p.at(body, "three");
    p.go(three).hold(0);
    assert_eq!(p.selected(body), "two ");
    p.go(two).hold(2);
    p.editor.close(ids[0]).unwrap();
    p.go((5, 5)).hold(0);
    assert_eq!(p.task(), None);
}

#[test]
fn windows_without_room_are_reached() {
    let mut p = Player::sized(2, 500, 300);
    for n in 0..30 {
        p.open(&format!("/{n}"), "text\n");
    }
    p.reach_all();
    for _ in 0..9 {
        p.run(TextId::Screen, "Newcol");
    }
    p.reach_all();
    p.resize(5, 5).unwrap();
    p.check();
    p.resize(3000, 1000).unwrap();
    p.check();
    assert!(p.editor.desk.columns.iter().all(|column| column.tag.pane().is_seen()));
    p.reach_all();
}

#[test]
fn no_memory_does_nothing_and_says_so() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let body = Body(ids[0]);
    let two = p.at(body, "two");
    p.click(1, two).hold(1).hold(0);
    let error = with_allocations(0, || p.editor.key(Key::Typed(ESC)));
    assert_eq!(error, Err(Error::NoMemory));
    assert_eq!((p.said(body).as_str(), p.selected(body).as_str()), ("one two\n", "two"));
    p.pointer.buttons = 2;
    p.send().unwrap();
    p.pointer.buttons = 0;
    assert_eq!(
        with_allocations(0, || p.editor.mouse(p.pointer, &mut || None)),
        Err(Error::NoMemory)
    );
    p.click(2, two);
    assert_eq!(p.command(), Some(("two".into(), None)));
    assert_eq!(with_allocations(0, || p.editor.resize(1500, 900)), Err(Error::NoMemory));
    p.pictures = [(); 2].map(|()| Screen::new(1500, 900));
    p.check();
    p.hold(0);
    p.at(body, "two");
    let count = p.editor.windows().count();
    for limit in 0.. {
        let result = with_allocations(limit, || p.editor.open(b"/new", vec![], Side::Active));
        p.check();
        if result.is_ok() {
            break;
        }
        assert_eq!(p.editor.windows().count(), count);
    }
}

#[test]
fn stale_ids_are_errors() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let gone = ids[0];
    p.editor.close(gone).unwrap();
    p.open("/new", "three\n");
    let gone_text = Body(gone);
    assert_eq!(p.editor.close(gone), Err(Error::Gone));
    assert_eq!(p.editor.change(gone_text, 0..0, b"x"), Err(Error::Gone));
    assert_eq!(p.editor.select(gone_text, 0..0), Err(Error::Gone));
    assert_eq!(p.editor.set_name(gone, b"x"), Err(Error::Gone));
    assert_eq!(p.editor.name(gone), Err(Error::Gone));
    assert_eq!(p.editor.mark(gone), Err(Error::Gone));
    assert_eq!(p.editor.mark_saved(gone, None), Err(Error::Gone));
    assert_eq!(p.editor.find(gone_text, b"o", 0), Err(Error::Gone));
}

#[test]
fn what_is_in_a_box_is_what_it_moves() {
    let (p, ids) = Player::new(&["one\n"]);
    let hit = |at: (i32, i32)| p.editor.desk.hit(at.0, at.1);
    assert_eq!(hit(p.boxed(Tag(ids[0]))), Hit::Box(Boxed::Window(ids[0])));
    assert_eq!(hit(p.boxed(TextId::Screen)), Hit::Box(Boxed::Screen));
    assert_eq!(hit((-1, 5)), Hit::Nothing);
    assert_eq!(hit((5, 800)), Hit::Nothing);
}

#[test]
#[ignore = "measures, in a release build"]
fn speed_of_the_editor() {
    let mut p = Player::sized(2, 1900, 1000);
    let text = "\tlet words = [a, quick, brown, fox]; // jumps over the lazy dog\n".repeat(20_000);
    let ids = [(); 3].map(|()| p.open("/a/file", &text));
    let body = Body(ids[0]);
    let area = p.area(body);
    p.click(1, (area.left + 300, area.top + 105));
    let draw = |p: &mut Player| {
        p.editor.draw(&mut p.pictures[0]);
        p.pictures.swap(0, 1);
    };
    time("a key", 500, |_| p.editor.key(Key::Typed('x')).unwrap());
    draw(&mut p);
    time("a key and its picture", 500, |n| {
        p.editor.key(Key::Typed(if n % 40 == 39 { '\n' } else { 'x' })).unwrap();
        draw(&mut p);
    });
    for (name, button) in [("button 1", 1), ("button 2", 2)] {
        p.pointer.buttons = button;
        p.send().unwrap();
        time(&format!("a move of a sweep with {name} and its picture"), 500, |n| {
            p.pointer.x = area.left + 100 + (n * 37 % 700) as i32;
            p.pointer.y = area.top + (n * 13 % area.height()) as i32;
            p.send().unwrap();
            draw(&mut p);
        });
        p.pointer.buttons = 0;
        p.send().unwrap();
    }
    p.tasks.clear();
    time("a window moved and its picture", 200, |n| {
        (p.pointer.x, p.pointer.y) = p.boxed(Tag(ids[2]));
        p.pointer.buttons = 1;
        p.send().unwrap();
        (p.pointer.x, p.pointer.y) = ([300, 1300][n % 2], 400 + (n * 31 % 400) as i32);
        p.pointer.buttons = 0;
        p.send().unwrap();
        draw(&mut p);
    });
    time("another size and its two pictures", 100, |n| {
        p.resize(1900 - n % 2, 1000).unwrap();
        draw(&mut p);
        draw(&mut p);
    });
}

/// Run a command by a click on it, and return its error.
fn fail(p: &mut Player, tag: TextId, command: &str) -> Result<(), Error> {
    let at = p.at(tag, command);
    p.wait(1000).go(at).hold(2);
    p.pointer.buttons = 0;
    let result = p.send();
    p.check();
    result
}

/// The tag of the column at the left.
fn left_tag(p: &Player) -> TextId {
    TextId::Column(p.editor.desk.columns.get(0).id)
}

#[test]
fn a_warning_is_for_one_text_as_it_is() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    for id in &ids {
        let at = p.spot(Body(*id), 1);
        p.click(1, at).type_all("a").press(LEFT).type_all("b");
    }
    let (first, second) = (Tag(ids[0]), Tag(ids[1]));
    assert_eq!(fail(&mut p, first, "Del"), Err(Error::Unsaved(ids[0])));
    p.run(first, "Undo");
    assert_eq!(fail(&mut p, first, "Del"), Err(Error::Unsaved(ids[0])));
    p.editor.mark_saved(ids[0], None).unwrap();
    assert_eq!(fail(&mut p, first, "Del"), Err(Error::Unsaved(ids[0])));
    let TextId::Column(column) = left_tag(&p) else { panic!() };
    assert_eq!(fail(&mut p, TextId::Column(column), "Delcol"), Err(Error::UnsavedIn(column)));
    assert!(p.editor.unsaved_in(column).unwrap().eq(ids.iter().copied()));
    assert_eq!(fail(&mut p, second, "Del"), Ok(()));
    assert_eq!(fail(&mut p, TextId::Column(column), "Delcol"), Ok(()));
    assert_eq!(p.editor.windows().count(), 0);
}

#[test]
fn what_cannot_be_undone_is_done_when_asked_again() {
    let mut p = Player::sized(1, 600, 200);
    let id = p.open("/a", "start\n");
    let body = Body(id);
    let large = "0123456789abcdef".repeat(9 << 16);
    p.editor.change(body, 0..6, large.as_bytes()).unwrap_err();
    assert_eq!(p.said(body), "start\n");
    p.editor.change(body, 0..6, large.as_bytes()).unwrap();
    p.editor.set_snarf(b"xx".to_vec());
    let at = p.spot(body, 0);
    let all = 0..large.len();
    let refused = Err(Error::TooLarge);
    p.click(1, at).hold(1);
    assert_eq!(p.editor.selection(body), Ok(all.clone()));
    for buttons in [5, 1, 3, 1] {
        p.pointer.buttons = buttons;
        assert_eq!(p.send(), if buttons == 5 { refused } else { Ok(()) });
    }
    p.hold(0);
    for key in ['a', '\u{8}', '\u{8}', 'a', 'b'] {
        assert_eq!(p.editor.key(Key::Typed(key)), Err(Error::CutFirst));
    }
    assert_eq!(p.editor.text(body).unwrap().len(), large.len());
    assert_eq!(p.editor.snarf(), b"xx");
    let tag = left_tag(&p);
    assert_eq!(fail(&mut p, tag, "Paste"), refused);
    p.click(1, at);
    p.editor.select(body, all).unwrap();
    assert_eq!(fail(&mut p, tag, "Paste"), Ok(()));
    assert_eq!(p.said(body), "xx");
    p.go(at).type_all("yz");
    assert_eq!(p.said(body), "yz");
    p.run(Tag(id), "Undo");
    assert_eq!(p.said(body), "xx");
    p.editor.change(body, 0..usize::MAX, b"").unwrap();
    p.editor.change(body, 0..0, large.as_bytes()).unwrap();
    p.editor.select(body, 0..large.len()).unwrap();
    p.go(at);
    assert_eq!(p.editor.key(Key::Typed(ESC)), refused);
    assert_eq!(p.editor.key(Key::Typed('a')), Err(Error::CutFirst));
    p.type_all(&ESC.to_string()).type_all("abc").run(Tag(id), "Undo");
    assert_eq!(p.said(body), "");
}

/// A window with one line that is too large for its history.
fn large_line(p: &mut Player) -> TextId {
    let body = Body(p.open("/a", ""));
    p.editor.change(body, 0..0, "0123456789abcdef".repeat(9 << 16).as_bytes()).unwrap();
    body
}

#[test]
fn a_gesture_that_was_refused_can_be_made_again() {
    let mut p = Player::sized(1, 600, 200);
    let body = large_line(&mut p);
    let at = p.spot(body, 0);
    for is_done in [false, true] {
        p.click(1, at).hold(1);
        p.pointer.buttons = 3;
        assert_eq!(p.send(), if is_done { Ok(()) } else { Err(Error::TooLarge) });
        p.hold(0);
        assert_eq!(p.said(body).is_empty(), is_done);
    }
}

#[test]
fn a_refusal_is_for_one_change_of_the_text_as_it_is() {
    let mut p = Player::sized(1, 600, 200);
    let body = large_line(&mut p);
    let (tag, refused) = (left_tag(&p), Err(Error::TooLarge));
    let len = p.editor.text(body).unwrap().len();
    let cut = |p: &mut Player| {
        p.editor.select(body, 0..len).unwrap();
        fail(p, tag, "Cut")
    };
    assert_eq!(cut(&mut p), refused);
    assert_eq!(p.editor.change(body, 0..len, b""), refused);
    assert_eq!(cut(&mut p), refused);
    p.editor.select(body, 1..len).unwrap();
    assert_eq!(fail(&mut p, tag, "Cut"), refused);
    assert_eq!(cut(&mut p), refused);
    p.editor.change(body, 0..1, b"x").unwrap();
    assert_eq!(cut(&mut p), refused);
    let TextId::Body(id) = body else { panic!() };
    p.run(Tag(id), "Undo");
    assert_eq!(cut(&mut p), refused);
    assert_eq!(cut(&mut p), Ok(()));
    assert_eq!(p.said(body), "");
}

#[test]
fn a_group_that_is_full_is_ended_by_what_is_put_in() {
    let mut p = Player::sized(1, 600, 200);
    let body = Body(p.open("/a", "text"));
    let part = "0123456789abcde\n".repeat(3 << 16);
    p.editor.change(body, 0..4, b"").unwrap();
    for at in 0..3 {
        p.editor.change(body, at * part.len()..at * part.len(), part.as_bytes()).unwrap();
    }
    assert!(p.editor.text(body).unwrap().can_undo());
    p.run(Tag(body.window().unwrap()), "Undo");
    assert_eq!(p.editor.text(body).unwrap().len(), 2 * part.len());
}

#[test]
fn both_ends_of_a_tracked_range_leave_out_what_is_put_there() {
    let changes = [(1..3, 4..9), (2..4, 5..9), (5..8, 2..5), (6..9, 2..6), (4..5, 2..10)];
    let ends = [(2..2, 5..11), (8..8, 2..8), (2..8, 5..5), (1..9, 1..1)];
    for (at, after) in changes.into_iter().chain(ends) {
        let (mut p, ids) = Player::new(&["0123456789\n"]);
        let body = Body(ids[0]);
        let track = p.editor.track(body, 2..8).unwrap();
        p.editor.change(body, at.clone(), b"new").unwrap();
        assert_eq!(p.editor.tracked(track), Ok(after), "{at:?}");
    }
}

#[test]
fn a_large_text_can_be_read_again_and_that_undone() {
    let mut p = Player::sized(1, 300, 200);
    let large = "0123456789abcde\n".repeat(9 << 16);
    let id = p.open("/a", &large);
    p.editor.change(Body(id), 0..large.len(), &large.as_bytes()[1..]).unwrap();
    p.run(Tag(id), "Undo");
    assert_eq!(p.editor.text(Body(id)).unwrap().len(), large.len());
}

#[test]
fn a_chord_that_is_taken_back_leaves_the_tag() {
    for (from, to) in [("Snarf", "Look"), ("/a", "Look"), (" |", "Look"), ("/a", " Del")] {
        for chords in [[3, 1, 5], [5, 1, 3]] {
            let (mut p, ids) = Player::new(&["one\n"]);
            let tag = Tag(ids[0]);
            let before = p.said(tag);
            p.editor.set_snarf(b"snarf".to_vec());
            let (from, to) = (p.at(tag, from), p.at(tag, to));
            p.wait(1000).go(from).hold(1).go(to);
            for buttons in chords {
                p.hold(buttons);
            }
            p.hold(0);
            assert_eq!(p.said(tag), before);
        }
    }
}

#[test]
fn the_same_chord_again_does_nothing() {
    let (mut p, ids) = Player::new(&["one two three\n"]);
    let body = Body(ids[0]);
    p.editor.set_snarf(b"S".to_vec());
    let word = p.at(body, "two");
    p.click(1, word).hold(1).hold(5).hold(1).hold(5);
    assert_eq!(p.said(body), "one S three\n");
    p.hold(1).hold(3).hold(0);
    assert_eq!(p.said(body), "one two three\n");
    p.click(1, word).hold(1).hold(5).hold(1);
    let mark = p.editor.mark(ids[0]).unwrap();
    p.editor.mark_saved(ids[0], Some(mark)).unwrap();
    p.hold(3);
    assert_eq!((p.said(body).as_str(), p.editor.snarf()), ("one S three\n", &b"S"[..]));
    p.hold(1).hold(5).hold(0);
    assert_eq!(p.said(body), "one S three\n");
    let word = p.at(body, "three");
    p.click(1, word).hold(1);
    p.pointer.buttons = 5;
    assert_eq!(
        with_allocations(0, || p.editor.mouse(p.pointer, &mut || None)),
        Err(Error::NoMemory)
    );
    p.hold(1).hold(3).hold(1);
    assert_eq!(p.said(body), "one S three\n");
    p.hold(5).hold(0);
    assert_eq!(p.said(body), "one S S\n");
    let word = p.at(body, "one");
    p.click(1, word).hold(1);
    p.pointer.buttons = 3;
    assert_eq!(
        with_allocations(0, || p.editor.mouse(p.pointer, &mut || None)),
        Err(Error::NoMemory)
    );
    p.hold(1).hold(5).hold(0);
    assert_eq!(p.said(body), "one S S\n");
}

#[test]
fn a_tracked_range_stays_at_its_text() {
    let (mut p, ids) = Player::new(&["keep\nb\na\nend\n"]);
    let body = Body(ids[0]);
    let track = p.editor.track(body, 5..9).unwrap();
    let other = p.editor.track(body, 0..4).unwrap();
    let at = p.at(body, "keep");
    p.click(1, at).type_all("new ");
    assert_eq!(p.editor.tracked(track), Ok(9..13));
    assert_eq!(p.editor.tracked(other), Ok(4..8));
    let (from, to) = (p.at(body, "b\n"), p.at(body, "end"));
    p.wait(1000).go(from).hold(1).go(to).hold(3);
    assert_eq!(p.editor.tracked(track), Ok(9..9));
    let late = p.editor.track(body, 9..12).unwrap();
    p.hold(1).hold(5).hold(0);
    assert_eq!(p.editor.tracked(track), Ok(9..13));
    assert_eq!(p.editor.tracked(late), Ok(13..16));
    let range = p.editor.tracked(track).unwrap();
    p.editor.change(body, range, b"a\nb\n").unwrap();
    assert_eq!(p.said(body), "new keep\na\nb\nend\n");
    assert_eq!(p.editor.tracked(track), Ok(13..13));
    p.editor.untrack(track);
    assert_eq!(p.editor.tracked(track), Err(Error::Gone));
    p.editor.close(ids[0]).unwrap();
    assert_eq!(p.editor.tracked(other), Err(Error::Gone));
    assert_eq!(p.editor.track(body, 0..0), Err(Error::Gone));
    p.editor.untrack(other);
}

#[test]
fn commands_know_the_text_that_was_used_last() {
    let (mut p, ids) = Player::new(&["aaa\n", "bbb\n"]);
    let [a, b] = [ids[0], ids[1]];
    let at = p.spot(Body(b), 1);
    p.click(1, at).hold(1).hold(3).hold(0);
    let at = p.spot(Body(a), 1);
    p.click(1, at).hold(1).hold(0);
    p.run(Tag(b), "Undo");
    p.run(Tag(b), "Snarf");
    assert_eq!((p.editor.last(), p.editor.snarf()), (Some(Body(b)), &b"bbb"[..]));
    let column = left_tag(&p);
    p.editor.change(column, 0..0, b"Del ").unwrap();
    p.run(column, "Del ");
    assert!(p.editor.windows().eq([a]));
    let before = p.said(column);
    p.run(column, "Paste").run(column, "Cut").run(column, "Del ");
    assert_eq!((p.said(column), p.editor.last()), (before, None));
    let at = p.at(Body(a), "aaa");
    p.go(at).hold(2).hold(3).hold(2).hold(0);
    assert_eq!(p.command(), Some(("aaa".into(), None)));
}

#[test]
fn new_with_arguments_is_for_the_program() {
    let (mut p, ids) = Player::new(&["New /b\n"]);
    let body = Body(ids[0]);
    let (from, to) = (p.at(body, "New"), p.at(body, "\n"));
    p.sweep(2, from, to);
    assert_eq!(p.command(), Some(("New /b".into(), None)));
    let name = p.at(body, "/b");
    p.click(1, name).go(from).hold(2).hold(3).hold(0);
    assert_eq!(p.command(), Some(("New".into(), Some("/b".into()))));
    assert_eq!(p.editor.windows().count(), 1);
}

#[test]
fn only_what_is_printed_and_directories_are_never_unsaved() {
    let names = [("/a/+page.svelte", true), ("-notes", true), ("", true), ("/a/dir/", false)];
    let more = [("+Errors", false), ("/a/+Errors", false), ("/a/x+Errors", true), ("/", false)];
    for (name, is_unsaved) in names.into_iter().chain(more) {
        let (mut p, _) = Player::new(&[]);
        let id = p.open(name, "one\n");
        let at = p.at(Body(id), "one");
        p.click(1, at).type_all("x");
        assert_eq!(p.editor.is_unsaved(id), Ok(is_unsaved), "{name}");
    }
}

#[test]
fn output_and_typing_go_on_together() {
    let (mut p, ids) = Player::new(&["start\n"]);
    let body = Body(ids[0]);
    let end = p.spot(body, 6);
    p.click(1, end).type_all("ab");
    p.editor.change(body, 8..8, b"OUT\n").unwrap();
    p.type_all("cd").type_all(&ESC.to_string());
    assert_eq!((p.said(body).as_str(), p.selected(body).as_str()), ("start\nabcdOUT\n", "abcd"));
    p.press(RIGHT).type_all("e");
    p.editor.select(body, 0..0).unwrap();
    p.type_all("fg").type_all(&ESC.to_string());
    assert_eq!(p.selected(body), "fg");
    p.run(Tag(ids[0]), "Undo");
    assert!(p.said(body).starts_with("start\nabcd") && !p.said(body).contains("fg"));
}

#[test]
fn changes_of_the_program_are_undone_by_groups() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let body = Body(ids[0]);
    for text in [&b"a"[..], b"b"] {
        p.editor.change(body, 0..0, text).unwrap();
        p.editor.change(body, 0..0, text).unwrap();
        p.editor.end_group(body).unwrap();
    }
    p.run(Tag(ids[0]), "Undo");
    assert_eq!(p.said(body), "aaone\n");
    p.run(Tag(ids[0]), "Undo");
    assert_eq!(p.said(body), "one\n");
}

#[test]
fn a_tag_that_grows_stays_in_sight() {
    let mut p = Player::sized(1, 400, 300);
    let mut ids = vec![];
    while p.editor.desk.columns.get(0).windows.is_whole() {
        ids.push(p.open("/f", "text\n"));
    }
    let id = ids.pop().unwrap();
    let id = if p.area(Tag(id)).is_empty() { ids[0] } else { id };
    let end = p.at(Tag(id), "Look");
    p.click(1, end).type_all(&"word ".repeat(20));
    assert!(p.area(Tag(id)).height() > HEIGHT);
    let caret = p.editor.selection(Tag(id)).unwrap().start;
    p.spot(Tag(id), caret);
}

#[test]
fn a_closed_window_leaves_its_room_to_the_one_before() {
    let (mut p, ids) = Player::new(&["a\n".repeat(99).as_str(); 3]);
    assert!(p.editor.windows().eq([ids[0], ids[2], ids[1]]));
    let ids = [ids[0], ids[2], ids[1]];
    let height = |p: &Player, id| p.editor.desk.window(id).unwrap().area.height();
    let heights = [ids[0], ids[1], ids[2]].map(|id| height(&p, id));
    p.editor.close(ids[1]).unwrap();
    let [first, second, third] = heights;
    assert_eq!((height(&p, ids[0]), height(&p, ids[2])), (first + second, third));
    let boxed = p.boxed(Tag(ids[2]));
    p.click(4, boxed);
    p.editor.close(ids[0]).unwrap();
    p.check();
    assert!(p.editor.desk.columns.get(0).windows.is_alone());
    let other = p.open("/b", "b\n");
    let boxed = p.boxed(Tag(other));
    p.click(4, boxed);
    assert!(p.area(Tag(ids[2])).is_empty());
    p.editor.close(other).unwrap();
    assert!(!p.editor.desk.columns.get(0).windows.is_alone());
}

#[test]
fn a_window_is_not_moved_without_memory() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let boxed = p.boxed(Tag(ids[0]));
    p.wait(1000).go(boxed).hold(1).go((900, 400));
    p.pointer.buttons = 0;
    let result = with_allocations(0, || p.editor.mouse(p.pointer, &mut || None));
    assert_eq!(result, Err(Error::NoMemory));
    p.check();
    assert_eq!(p.editor.desk.columns.get(0).windows.len(), 1);
}

#[test]
fn a_sweep_below_the_end_does_not_scroll() {
    let (mut p, ids) = Player::new(&["one\ntwo\nthree\n"]);
    let body = Body(ids[0]);
    let from = p.at(body, "one");
    p.go(from).hold(1).go((from.0, 900)).tick(20).hold(0);
    assert_eq!((p.origin(ids[0]), p.selected(body).as_str()), (0, "one\ntwo\nthree\n"));
}

#[test]
fn nothing_happens_to_a_text_out_of_sight() {
    let (mut p, ids) = Player::new(&[&lines(99), "two\n"]);
    let body = Body(ids[0]);
    let at = p.at(body, "line 1\n");
    p.click(1, at);
    let boxed = p.boxed(Tag(ids[1]));
    p.click(4, boxed);
    p.go((900, 700)).go((-5, -5)).type_all("x\u{8}y");
    assert_eq!(p.said(body), lines(99));
    p.editor.select(body, 1..1).unwrap();
    p.go(at).hold(1);
    p.editor.desk.click(Boxed::Window(ids[1]), crate::Button::Right).unwrap();
    p.editor.settle().unwrap();
    p.go((at.0, 900));
    assert!(!p.editor.is_repeating());
    p.tick(9).hold(0);
    assert_eq!(p.selected(body), "");
    p.editor.select(Body(ids[1]), 0..0).unwrap();
    p.editor.desk.click(Boxed::Window(ids[1]), crate::Button::Right).unwrap();
    p.editor.settle().unwrap();
    p.editor.change(body, 0..usize::MAX, b"short").unwrap();
    p.editor.desk.pane_mut(body).unwrap().select(900..999);
    assert_eq!(p.editor.selection(body), Ok(5..5));
}

#[test]
fn the_program_brings_things_in_sight() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    let [first, second] = [Body(ids[0]), Body(ids[1])];
    let at = p.at(second, "wo");
    p.click(1, at);
    let boxed = p.boxed(Tag(ids[1]));
    p.click(4, boxed);
    assert_eq!(p.editor.spot(first, 0), Ok(None));
    p.editor.reveal(ids[0]).unwrap();
    p.check();
    let area = p.area(first);
    assert_eq!(p.editor.spot(first, 1), Ok(Some((area.left + MARGIN + 10, area.top))));
    assert_eq!((p.editor.last(), p.editor.selection(second)), (Some(second), Ok(1..1)));
    assert_eq!(p.editor.reveal(crate::editor::WindowId(99)), Err(Error::Gone));
    let output = lines(200);
    p.editor.change(first, 0..4, b"").unwrap();
    p.editor.change(first, 0..0, output.as_bytes()).unwrap();
    assert_eq!(p.origin(ids[0]), 0);
    p.editor.show(first, output.len()).unwrap();
    p.at(first, "line 199\n");
    p.editor.change(first, output.len()..usize::MAX, b"more\nlast\n").unwrap();
    p.at(first, "last\n");
}

#[test]
fn typing_without_memory_leaves_the_snarf() {
    for key in ['x', '\u{8}'] {
        let mut is_refused = false;
        for limit in 0.. {
            let (mut p, ids) = Player::new(&["one two\n"]);
            let two = p.at(Body(ids[0]), "two");
            p.editor.set_snarf(b"S".to_vec());
            p.click(1, two).hold(1).hold(0);
            let result = with_allocations(limit, || p.editor.key(Key::Typed(key)));
            let is_done = p.said(Body(ids[0])) != "one two\n";
            assert_eq!(p.editor.snarf(), if is_done { &b"two"[..] } else { b"S" });
            is_refused |= !is_done;
            if result.is_ok() {
                break;
            }
        }
        assert!(is_refused);
    }
}

#[test]
fn a_place_is_sought_when_its_window_comes_in_sight() {
    let (mut p, ids) = Player::new(&[&lines(300), "two\n"]);
    let body = Body(ids[0]);
    let boxed = p.boxed(Tag(ids[1]));
    p.click(4, boxed);
    p.editor.show(body, lines(200).len()).unwrap();
    p.editor.change(body, 0..0, lines(90).as_bytes()).unwrap();
    p.editor.reveal(ids[0]).unwrap();
    p.at(body, "line 200\n");
}

#[test]
fn a_tag_that_has_room_again_is_seen_from_its_start() {
    let mut p = Player::sized(1, 200, 100);
    let tag = left_tag(&p);
    p.editor.change(tag, 0..0, "word ".repeat(80).as_bytes()).unwrap();
    p.editor.show(tag, 400).unwrap();
    assert_ne!(p.editor.desk.pane(tag).unwrap().view().origin(), 0);
    p.resize(1000, 800).unwrap();
    p.check();
    assert_eq!(p.editor.desk.pane(tag).unwrap().view().origin(), 0);
}

#[test]
fn ctrl_leaves_a_button_1_that_is_added() {
    let (mut p, ids) = Player::new(&["cat main.c\n"]);
    let body = Body(ids[0]);
    let (cat, name) = (p.at(body, "cat"), p.at(body, "in.c"));
    p.click(1, name).go(cat).hold(2);
    p.editor.key(Key::Down(CTRL)).unwrap();
    p.hold(3).hold(0);
    assert_eq!(p.command(), Some(("cat".into(), Some("main.c".into()))));
}

#[test]
fn a_key_ends_a_double_click() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let body = Body(ids[0]);
    let word = p.at(body, "wo");
    p.click(1, word).press(LEFT).hold(1).hold(0);
    assert_eq!(p.editor.selection(body), Ok(5..5));
}

#[test]
fn each_key_that_is_held_waits_before_it_repeats() {
    let (mut p, ids) = Player::new(&["one two\n"]);
    let body = Body(ids[0]);
    let start = p.at(body, "one");
    p.click(1, start);
    for at in 1..4 {
        p.editor.key(Key::Down(RIGHT)).unwrap();
        p.tick(DELAY);
        p.editor.key(Key::Up("")).unwrap();
        assert_eq!(p.editor.selection(body), Ok(at..at));
    }
}

#[test]
fn a_window_whose_tag_grows_by_the_program_stays_in_sight() {
    let mut p = Player::sized(1, 400, 300);
    for _ in 0..12 {
        p.open("/f", "text\n");
    }
    let ids: Vec<_> = p.editor.windows().collect();
    let is_seen = |p: &Player, id: &crate::editor::WindowId| !p.area(Body(*id)).is_empty();
    let last = *ids.iter().rfind(|id| is_seen(&p, id)).unwrap();
    let at = p.spot(Tag(last), 0);
    p.click(1, at);
    p.editor.resize(400, 300).unwrap();
    p.editor.set_name(last, "/name".repeat(40).as_bytes()).unwrap();
    p.check();
    assert!(p.area(Tag(last)).height() > HEIGHT);
}

#[test]
fn a_window_dropped_beside_the_screen_goes_to_the_nearest_column() {
    let (mut p, ids) = Player::new(&["one\n"]);
    let right = p.editor.desk.columns.get(1).id;
    let boxed = p.boxed(Tag(ids[0]));
    p.wait(1000).go(boxed).hold(1).go((5000, 300)).hold(0);
    assert_eq!(p.editor.desk.column_of(Tag(ids[0])), Some(right));
}

#[test]
fn a_window_that_is_alone_stays_so_when_one_before_it_goes() {
    let (mut p, _) = Player::new(&["one\n", "two\n", "three\n"]);
    let ids: Vec<_> = p.editor.windows().collect();
    let boxed = p.boxed(Tag(ids[1]));
    p.click(4, boxed);
    p.editor.close(ids[0]).unwrap();
    p.check();
    assert!(!p.area(Tag(ids[1])).is_empty());
    assert!(p.area(Tag(ids[2])).is_empty());
}

#[test]
fn undo_shows_the_place() {
    let (mut p, ids) = Player::new(&[&lines(300)]);
    let body = Body(ids[0]);
    let at = p.at(body, "line 1\n");
    p.click(1, at).type_all("new ");
    p.editor.show(body, lines(200).len()).unwrap();
    p.run(Tag(ids[0]), "Undo");
    p.at(body, "line 1\n");
}

#[test]
fn delcol_warns_of_all_at_once() {
    let (mut p, ids) = Player::new(&["one\n", "two\n"]);
    for id in ids {
        let at = p.spot(Body(id), 1);
        p.click(1, at).type_all("a");
    }
    let tag = left_tag(&p);
    let TextId::Column(column) = tag else { panic!() };
    assert_eq!(fail(&mut p, tag, "Delcol"), Err(Error::UnsavedIn(column)));
    assert_eq!(fail(&mut p, tag, "Delcol"), Ok(()));
}

/// The word that says what the editor is busy with is at the new end of the first row, and what is
/// drawn when it goes is on the screen.
#[test]
fn a_notice_follows_the_size() {
    let (mut p, _) = Player::new(&["one\n"]);
    p.editor.set_notice("Get").unwrap();
    p.check();
    for (width, height) in [(300, 200), (1000, 700), (14, 100), (8, 8), (700, 400)] {
        p.resize(width, height).unwrap();
        p.check();
        let area = p.editor.desk.notice.as_ref().unwrap().pane().area();
        assert_eq!(area.right, width as i32);
    }
    p.editor.set_notice("").unwrap();
    p.check();
}

/// The notice is not in line with the characters of the tag below, so one of those reaches into it.
#[test]
fn a_tag_below_a_notice_leaves_it() {
    let mut p = Player::sized(1, 407, 300);
    p.editor.change(TextId::Screen, 0..0, "word ".repeat(20).as_bytes()).unwrap();
    p.editor.set_notice("Get").unwrap();
    p.check();
    let notice = p.editor.desk.notice.as_ref().unwrap().pane().area();
    let part = Rect { left: notice.left - 5, right: notice.left, ..notice };
    let whole = Rect { left: part.left, ..notice };
    let [mut drawn, mut anew] = [(); 2].map(|()| Screen::new(407, 300));
    p.editor.draw_part(whole, &mut drawn);
    p.editor.draw_part(whole, &mut anew);
    p.editor.draw_part(part, &mut drawn);
    assert!(drawn.pixels == anew.pixels);
}
