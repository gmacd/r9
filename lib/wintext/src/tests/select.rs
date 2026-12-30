//! Selecting, cutting and pasting, and the scroll bar.

extern crate std;

use std::rc::Rc;
use std::string::String;
use std::vec::Vec;
use std::{format, vec};

use input::line::{LINE_LEN, RING_LEN};

use super::{KEPT, Note, Random, Window};
use crate::{ERR_LONG, ERR_PASTING, Terminal};

/// The pixel in the middle of the character at `column` in `row`, or right before it.
fn at(column: usize, row: usize) -> (i32, i32) {
    ((10 + column * 10) as i32, (row * 20 + 10) as i32)
}

fn selected(terminal: &Terminal) -> String {
    String::from_utf8(terminal.selected()).unwrap()
}

/// What is selected from one place to another in a window with `text`.
fn between(window: &mut Window, from: (usize, usize), to: (usize, usize)) -> String {
    window.terminal.start_selection(at(from.0, from.1));
    window.terminal.select_to(at(to.0, to.1));
    selected(&window.terminal)
}

fn paste(window: &mut Window, text: &str) -> Result<(), &'static str> {
    window.terminal.paste(Rc::from(text.as_bytes()))
}

fn send(window: &mut Window, text: &str) -> Result<(), &'static str> {
    window.terminal.send(Rc::from(text.as_bytes()))
}

#[test]
fn what_is_dragged_over_is_copied_as_it_was_written() {
    let mut window = Window::new();
    window.terminal.write("one tw\u{f6}\nabcdefghijklmnop\n\tx".as_bytes());
    assert_eq!(between(&mut window, (4, 0), (7, 0)), "tw\u{f6}");
    assert_eq!(between(&mut window, (7, 0), (4, 0)), "tw\u{f6}", "backwards");
    assert_eq!(between(&mut window, (10, 1), (2, 2)), "klmn", "a row that goes on has no newline");
    assert_eq!(between(&mut window, (5, 0), (0, 1)), "w\u{f6}\n");
    assert_eq!(between(&mut window, (11, 0), (11, 4)), "\nabcdefghijklmnop\n\tx");
    assert_eq!(between(&mut window, (3, 3), (9, 3)), "\tx");
    assert_eq!(between(&mut window, (5, 3), (9, 3)), "x");
    window.terminal.start_selection(at(3, 1));
    assert_eq!(selected(&window.terminal), "", "a click selects nothing");
}

#[test]
fn a_selection_stays_on_its_characters() {
    let mut window = Window::new();
    window.terminal.write(b"some words here\nand more\n");
    assert_eq!(between(&mut window, (5, 0), (3, 2)), "words here\nand");
    (0..100).for_each(|_| window.terminal.write(b"output\n"));
    window.terminal.scroll(-50);
    window.resize((75, 300));
    window.resize((400, 60));
    assert_eq!(selected(&window.terminal), "words here\nand");
    window.terminal.write(&[b'\n'; KEPT - 1000]);
    assert_eq!(selected(&window.terminal), "words here\nand");
    let gone = KEPT - window.terminal.text.sizes().0 + 1;
    window.terminal.write(&vec![b'\n'; gone]);
    assert_eq!(selected(&window.terminal), "and", "the first row is gone");
    window.terminal.write(&[b'\n'; 20]);
    assert_eq!(selected(&window.terminal), "");
}

#[test]
fn two_clicks_select_a_word_or_a_line_or_what_is_in_brackets() {
    let text = "say \"a b\" (c [d) e] f) 'x\nun_1-two <\n>'\n\n((";
    for (before, what) in [
        ("sa", "say \"a b\" (c [d) e] f) 'x"),
        ("say", "say"),
        ("say \"", "a b"),
        ("say \"a b", "a b"),
        ("say \"a ", "b"),
        ("say \"a b\" (", "c [d"),
        ("say \"a b\" (c [", "d) e"),
        ("say \"a b\" (c [d) e", "d) e"),
        ("say \"a b\" (c [d) e] f", "f"),
        ("say \"a b\" (c [d) e] f) '", "x"),
        ("say \"a b\" (c [d) e] f) 'x", "say \"a b\" (c [d) e] f) 'x"),
        ("say \"a b\" (c [d) e] f) 'x\nun", "un_1"),
        ("say \"a b\" (c [d) e] f) 'x\nun_1-", "two"),
        ("say \"a b\" (c [d) e] f) 'x\nun_1-two <", "\n"),
        ("say \"a b\" (c [d) e] f) 'x\nun_1-two <\n>'\n", ""),
        (text, "(("),
    ] {
        let mut window = Window::new();
        window.resize((400, 200));
        window.terminal.write(text.as_bytes());
        let row = before.matches('\n').count();
        let column = before.len() - before.rfind('\n').map_or(0, |at| at + 1);
        let what = if before == "sa" { "say" } else { what };
        window.terminal.select_around(at(column, row));
        assert_eq!(selected(&window.terminal), what, "after {before:?}");
    }
    let mut window = Window::new();
    window.terminal.write(b"first line\n% ls\n");
    window.terminal.select_around(at(0, 0));
    assert_eq!(selected(&window.terminal), "first line");
    window.terminal.select_around(at(11, 1));
    assert_eq!(selected(&window.terminal), "% ls", "no newline comes with a line");
}

#[test]
fn a_selection_stays_beside_a_tab_that_becomes_spaces() {
    let mut window = Window::new();
    window.terminal.write(b"1\tab");
    assert_eq!(between(&mut window, (8, 0), (9, 0)), "a");
    window.terminal.write(b"\r");
    assert_eq!(selected(&window.terminal), "a");
}

/// Only what is typed and not complete can be cut out.
#[test]
fn a_cut_takes_from_the_pending_line_alone() {
    let mut window = Window::new();
    window.terminal.write(b"out\n% ");
    window.type_all("ab\x01\tcde");
    assert_eq!(window.rows()[1], "% ab^A  cde");
    between(&mut window, (0, 1), (7, 1));
    assert_eq!(window.terminal.cut(), b"% ab^A\t");
    assert_eq!(window.rows()[..2], ["out", "% cde"]);
    assert_eq!(selected(&window.terminal), "");
    between(&mut window, (3, 1), (4, 1));
    assert_eq!(window.terminal.cut(), b"d");
    window.type_all("!\n");
    assert_eq!(window.rows()[1], "% ce!");
    assert_eq!(window.reads(), ["ce!\n"]);
    between(&mut window, (0, 0), (4, 1));
    assert_eq!(window.terminal.cut(), b"out\n% ce");
    assert_eq!(window.rows()[..3], ["out", "% ce!", ""], "what is not pending is taken away");
    assert_eq!(selected(&window.terminal), "out\n% ce");
}

#[test]
fn a_cut_of_half_a_control_character_takes_all_of_it() {
    let mut window = Window::new();
    window.type_all("a\x01b long enough to wrap");
    between(&mut window, (2, 0), (4, 1));
    assert_eq!(window.terminal.cut(), b"Ab long enough");
    assert_eq!(window.rows()[0], "a to wrap");
    window.type_all("\n");
    assert_eq!(window.reads(), ["a to wrap\n"]);
}

/// Where the pending line is not all in one piece at the end nothing is taken away.
#[test]
fn a_cut_leaves_a_line_with_output_in_it() {
    let mut window = Window::new();
    window.type_all("ab");
    window.terminal.write(b"output");
    window.type_all("cd");
    between(&mut window, (0, 0), (11, 0));
    assert_eq!(window.terminal.cut(), b"aboutputcd");
    assert_eq!(window.rows()[0], "aboutputcd");
    window.type_all("\n");
    assert_eq!(window.reads(), ["abcd\n"]);
    window.terminal.write(b"1234\r");
    window.type_all("xy");
    between(&mut window, (0, 1), (11, 1));
    assert_eq!(window.terminal.cut(), b"xy34");
    assert_eq!(window.rows()[1], "xy34", "it is typed over what was printed");
}

#[test]
fn no_character_that_is_pasted_is_a_key() {
    let mut window = Window::new();
    window.terminal.write(b"% ");
    let text = "a\x03b\x04\x15\x08\x7f\x1b[\u{9b}c\r\nd\re\tf\n\x04\x04g";
    paste(&mut window, text).unwrap();
    assert_eq!(window.rows(), ["% ab[c", "d", "e       f", "g", ""]);
    assert_eq!(window.reads(), ["ab[c\n", "d\n", "e\tf\n"]);
    window.type_all("\x08h\n");
    assert_eq!(window.reads(), ["h\n"], "it is edited as if it were typed");
    window.terminal.paste(Rc::from(&b"\xff\xe2\x82\n"[..])).unwrap();
    assert_eq!(window.reads(), ["??\n"]);
    window.terminal.hold_raw();
    paste(&mut window, text).unwrap();
    assert_eq!(window.reads(), ["ab[c\n", "d\n", "e\tf\n", "g"]);
}

#[test]
fn a_paste_shows_the_end() {
    let mut window = Window::new();
    window.terminal.write(&[b'\n'; 30]);
    window.terminal.scroll(-9);
    paste(&mut window, "here").unwrap();
    assert_eq!(window.rows()[4], "here");
}

#[test]
fn a_paste_with_more_than_fits_waits_for_readers() {
    let mut window = Window::new();
    let lines: Vec<_> = (0..5000).map(|n| format!("line {n}\n")).collect();
    paste(&mut window, &lines.concat()).unwrap();
    assert_eq!(paste(&mut window, "x"), Err(ERR_PASTING));
    assert_eq!(send(&mut window, "x"), Err(ERR_PASTING));
    assert!(window.type_all("keys\n\x04\x15").is_empty());
    assert!(window.reads() == lines, "something is lost, or comes between");
    paste(&mut window, "x\n").unwrap();
    assert_eq!(window.reads(), ["x\n"]);
}

#[test]
fn a_key_that_sends_a_note_ends_a_paste() {
    let text = "0123456789\n".repeat(RING_LEN);
    for (key, note) in [("\x03", Note::Interrupt), ("\x7f", Note::Hangup)] {
        let mut window = Window::new();
        paste(&mut window, &text).unwrap();
        assert_eq!(window.type_all(key), [note]);
        assert!(window.reads().is_empty());
        window.terminal.hold_raw();
        paste(&mut window, &text).unwrap();
        assert!(window.type_all(key).is_empty());
        let read = window.reads().concat();
        assert!(read.len() <= RING_LEN, "a raw terminal goes on with the paste");
    }
}

/// The rest of a line that is cut off would be another command.
#[test]
fn a_line_that_is_too_long_is_not_pasted() {
    let mut window = Window::new();
    window.type_all("ab");
    let line = "x".repeat(LINE_LEN - 2);
    let shown = window.rows();
    assert_eq!(paste(&mut window, &format!("{line}y\nrm\n")), Err(ERR_LONG));
    assert_eq!(paste(&mut window, &format!("\n{line}yyy")), Err(ERR_LONG));
    assert_eq!(window.rows(), shown);
    assert!(window.reads().is_empty());
    paste(&mut window, &format!("{line}\n{line}yy\n")).unwrap();
    assert_eq!(window.reads(), [format!("ab{line}\n"), format!("{line}yy\n")]);
    let long = format!("{}\n{line}yyy\nrm\n", "z\n".repeat(RING_LEN));
    window.terminal.hold_raw();
    paste(&mut window, &long).unwrap();
    window.terminal.end_raw();
    let read = window.reads();
    assert_eq!(read[read.len() - 1], "\n", "the start of the long line was read");
    window.type_all("\n");
    assert_eq!(window.reads(), [format!("{line}yy\n")]);
}

#[test]
fn what_is_sent_comes_before_the_line_that_is_typed() {
    let mut window = Window::new();
    window.terminal.write(b"% ");
    window.type_all("half a");
    send(&mut window, "").unwrap();
    assert!(window.reads().is_empty());
    send(&mut window, "date").unwrap();
    assert_eq!(window.rows()[..3], ["% date", "half a", ""]);
    assert_eq!(window.reads(), ["date\n"]);
    window.type_all(" line\n");
    assert_eq!(window.reads(), ["half a line\n"]);
    send(&mut window, "one\ntwo\n").unwrap();
    assert_eq!(window.reads(), ["one\n", "two\n"], "there is one newline at the end");
    window.type_all("ab");
    assert_eq!(send(&mut window, &"x".repeat(LINE_LEN + 1)), Err(ERR_LONG));
    assert_eq!(window.rows()[4], "ab", "the line is gone");
    send(&mut window, &"x".repeat(LINE_LEN)).unwrap();
    assert_eq!(window.reads().concat().len(), LINE_LEN + 1);
}

#[test]
fn what_is_sent_changes_nothing_of_the_line_that_is_typed() {
    let mut window = Window::new();
    let keys: String =
        (1..' ' as u8).filter(|b| !b"\x03\x04\x08\n\r\x15".contains(b)).map(char::from).collect();
    window.type_all(&keys);
    send(&mut window, "a\x01b").unwrap();
    assert_eq!(window.reads(), ["ab\n"]);
    window.type_all("\u{85}\n");
    assert_eq!(window.reads(), [format!("{keys}\u{85}\n")]);
}

#[test]
fn what_is_sent_leaves_what_was_printed() {
    let mut window = Window::new();
    window.terminal.write(b"% ");
    window.type_all("ab");
    window.terminal.write(b"out");
    send(&mut window, "date").unwrap();
    assert_eq!(window.reads(), ["date\n"]);
    assert_eq!(window.rows()[..3], ["% aboutdate", "ab", ""]);
    window.type_all("c\n");
    assert_eq!(window.reads(), ["abc\n"]);
}

/// What `text` types: no other control characters than newlines and tabs, and a return as newline.
fn cleaned(text: &str) -> String {
    let text = text.replace("\r\n", "\n").replace('\r', "\n");
    text.chars().filter(|&c| c == '\n' || c == '\t' || !c.is_control()).collect()
}

#[test]
fn any_text_is_pasted_whole_and_sends_no_note() {
    let pieces = ["\r", "\n", "a", "\x03", "\x7f", "\x04", "é", "€", "words\t", "\u{85}", "\x15"];
    let mut random = Random(9);
    let (rounds, len) = if cfg!(miri) { (3, 200) } else { (60, 6000) };
    for _ in 0..rounds {
        let mut window = Window::new();
        let is_raw = random.below(2) == 0;
        if is_raw {
            window.terminal.hold_raw();
        }
        let (mut wanted, mut got) = (String::new(), Vec::new());
        for _ in 0..4 {
            let mut text = String::new();
            for _ in 0..random.below(len) {
                text.push_str(pieces[random.below(pieces.len())]);
                if random.below(20) == 0 {
                    text.push('\n');
                }
            }
            if paste(&mut window, &text).is_ok() {
                wanted.push_str(&cleaned(&text));
            }
            let mut buf = vec![0; random.below(300) + 1];
            while let Some(len) = window.terminal.take(&mut buf) {
                assert!(len > 0, "a paste ends the file");
                got.extend(&buf[..len]);
            }
            window.draw();
        }
        window.type_all("\n");
        got.extend(window.reads().concat().bytes());
        assert!(String::from_utf8(got).unwrap() == wanted + "\n");
    }
}

#[test]
fn the_scroll_bar_goes_to_a_part_of_the_text() {
    let mut window = Window::new();
    (0..99).for_each(|n| window.terminal.write(format!("{n}\n").as_bytes()));
    assert!(window.terminal.has_bar_at(0) && window.terminal.has_bar_at(9));
    assert!(!window.terminal.has_bar_at(-1) && !window.terminal.has_bar_at(10));
    for (y, first) in [(50, "50"), (0, "0"), (99, "95"), (-5, "0"), (500, "95"), (10, "10")] {
        window.terminal.jump(y);
        assert_eq!(window.rows()[0], first);
    }
    assert!(window.terminal.can_scroll(-1) && window.terminal.can_scroll(1));
    window.terminal.scroll(-100);
    assert!(!window.terminal.can_scroll(-1) && window.terminal.can_scroll(1));
    window.terminal.scroll(100);
    assert!(window.terminal.can_scroll(-1) && !window.terminal.can_scroll(1));
}

#[test]
fn a_view_that_was_told_to_stay_does() {
    let mut window = Window::new();
    window.terminal.write(b"one\n");
    window.terminal.toggle_following();
    window.terminal.write(&[b'\n'; 20]);
    assert_eq!(window.rows()[0], "one");
    window.terminal.toggle_following();
    assert_eq!(window.rows()[0], "");
    window.terminal.toggle_following();
    window.terminal.write(b"last\n");
    window.type_all("k");
    assert_eq!(window.rows()[3..], ["last", "k"], "a key does not show the end");
}
