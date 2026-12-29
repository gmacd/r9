//! The text of the windows, and `cons` and `consctl`.

use alloc::collections::BTreeSet;

use super::*;
use crate::consoles::{FRAME_TEXT, WAITING_MAX};
use wintext::Terminal;

pub const NOTES: u32 = FRAME + 4;

/// A window of 100 by 60 at 10, 30, with its fid of `cons`.
fn with_console(client: &mut Client) -> [u32; 2] {
    let root = client.attach("new -r 10 30 100 60").unwrap();
    [root, client.open(root, "cons", ORDWR).unwrap()]
}

/// A client that reads `notes` too.
pub fn with_notes() -> Client {
    let mut client = Client::unopened();
    client.walk_as(FRAME, NOTES, &["notes"]).unwrap();
    client.call(&T::Open { fid: NOTES, mode: OREAD }).unwrap();
    client.open_links();
    client
}

/// Expect the window of [`with_console`] to show what `text` gives in a new terminal, with
/// its view `scrolled` rows from the end.
#[track_caller]
fn expect_text(client: &mut Client, text: &str, scrolled: isize) {
    let mut terminal = Terminal::new(100, 60);
    terminal.write(text.as_bytes());
    terminal.scroll(-scrolled);
    client.frame();
    client.say_shown();
    let mut row = [0; 100];
    for y in 0..60 {
        terminal.pixels(0, y, &mut row);
        let at = (30 + y) * WIDTH + 10;
        assert_eq!(client.buffers[client.shown].0[at..at + 100], row, "row {y}");
    }
}

fn write<'a>(fid: u32, data: &'a [u8]) -> T<'a> {
    T::Write { fid, offset: 0, data }
}

#[test]
fn the_text_is_seen_while_no_program_draws() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    client.write(cons, "one\ntwo").unwrap();
    expect_text(&mut client, "one\ntwo", 0);
    let reader = client.open(root, "fb", OREAD).unwrap();
    expect_text(&mut client, "one\ntwo", 0);
    let fb = client.open(root, "fb", OWRITE).unwrap();
    client.write(fb, "abcd").unwrap();
    client.write(cons, "\nthree").unwrap();
    assert!(client.frame());
    client.say_shown();
    assert_eq!(client.pixel(10, 30), u32::from_le_bytes(*b"abcd"));
    assert_eq!(client.pixel(11, 30), 0);
    client.write(cons, "\nfour").unwrap();
    assert!(!client.frame(), "the text is not to be seen");
    client.clunk(reader);
    client.clunk(fb);
    expect_text(&mut client, "one\ntwo\nthree\nfour", 0);
}

#[test]
fn a_character_is_drawn_alone() {
    let mut client = Client::new();
    let [_, cons] = with_console(&mut client);
    client.point(159, 119, 0);
    client.write(cons, "ab").unwrap();
    client.frame();
    for text in ["c", "\u{e9}"] {
        client.buffers.iter_mut().for_each(|buffer| buffer.0.fill(1));
        client.write(cons, text).unwrap();
        assert!(client.frame());
    }
    let drawn = client.buffers[client.shown].0.iter().filter(|&&pixel| pixel != 1).count();
    assert_eq!(drawn, 3 * font::WIDTH * font::HEIGHT, "it, the one before and the cursor");
}

/// A shell changes the label for each command, so that draws the title and not the window.
#[test]
fn a_label_draws_the_title_alone() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    client.write(cons, "text").unwrap();
    client.frame();
    for label in ["doom", "rc"] {
        client.buffers.iter_mut().for_each(|buffer| buffer.0.fill(1));
        client.put(root, "label", label).unwrap();
        assert!(client.frame());
    }
    let drawn = |at: &usize| client.buffers[client.shown].0[*at] != 1;
    let rows: BTreeSet<_> = (0..WIDTH * HEIGHT).filter(drawn).map(|at| at / WIDTH).collect();
    assert_eq!(rows.last(), Some(&29), "what is under the title is drawn");
    assert!(rows.len() >= font::HEIGHT, "the title is not drawn");
}

#[test]
fn a_line_that_is_typed_answers_a_read() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    client.write(cons, "% ").unwrap();
    assert!(client.start_read(7, cons).is_empty());
    assert!(client.press("kl|cl|K|cz|c\x08|cs|").is_empty());
    assert_eq!(client.press("c\n|cb|"), [say(7, "ls\n")]);
    expect_text(&mut client, "% ls\nb", 0);
    let kbd = client.open(root, "kbd", OREAD).unwrap();
    assert!(client.press("cx|").is_empty());
    assert_eq!(client.drain(kbd), ["cx|"]);
    client.clunk(kbd);
    client.press("c\n|c\x04|");
    assert_eq!(client.start_read(7, cons), [say(7, "b\n")]);
    assert_eq!(client.start_read(7, cons), [say(7, "")]);
    assert_eq!(client.call(&T::Read { fid: cons, offset: 0, count: 0 }).unwrap(), b"");
}

#[test]
fn keys_are_typed_in_the_current_window() {
    let mut client = Client::new();
    let [_, first] = with_console(&mut client);
    let [_, second] = with_console(&mut client);
    assert!(client.start_read(7, first).is_empty());
    assert_eq!(client.press("ca|c\n|"), []);
    assert_eq!(client.start_read(8, second), [say(8, "a\n")]);
    client.start_read(8, second);
    let all = client.attach("").unwrap();
    client.put(all, "1/wctl", "current").unwrap();
    assert_eq!(client.press("cb|c\n|"), [say(7, "b\n")]);
}

#[test]
fn reads_are_answered_in_turn() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    let other = client.open(root, "cons", OREAD).unwrap();
    for (tag, fid) in [(10, cons), (11, other), (12, cons), (13, other)] {
        assert!(client.start_read(tag, fid).is_empty());
    }
    assert_eq!(client.press("ca|c\n|"), [say(10, "a\n")]);
    assert_eq!(replies(&client.send(9, &T::Flush { oldtag: 11 })), [(9, R::Flush)]);
    let out = client.send(9, &T::Clunk { fid: cons });
    assert_eq!(replies(&out), [(12, R::Error { name: "file was closed" }), (9, R::Clunk)]);
    assert_eq!(client.press("cb|c\n|cc|c\n|"), [say(13, "b\n")]);
    assert_eq!(client.start_read(14, other), [say(14, "c\n")], "nothing typed is lost");
}

#[test]
fn what_waits_is_answered_when_the_window_goes() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    let all = client.attach("").unwrap();
    let text = [b'x'; 8000];
    (0..FRAME_TEXT / text.len()).for_each(|_| drop(client.call(&write(cons, &text)).unwrap()));
    assert!(client.send(7, &write(cons, &text)).is_empty());
    assert!(client.start_read(8, cons).is_empty());
    let ctl = client.open(all, "1/wctl", OWRITE).unwrap();
    let out = client.send(9, &write(ctl, b"delete"));
    let gone = R::Error { name: "window is gone" };
    let wanted = [(7, R::Write { count: 8000 }), (8, gone), (9, R::Write { count: 6 })];
    assert_eq!(replies(&out), wanted);
    for request in [write(cons, b"x"), T::Read { fid: cons, offset: 0, count: 9 }] {
        assert_eq!(client.call(&request).unwrap_err(), "window is gone");
    }
    client.clunk(cons);
    client.clunk(root);
}

#[test]
fn a_program_that_prints_without_end_waits_for_frames() {
    for command in ["top", "hide"] {
        let mut client = Client::new();
        let [root, cons] = with_console(&mut client);
        let kbd = client.open(root, "kbd", OREAD).unwrap();
        client.put(root, "wctl", command).unwrap();
        while client.frame() {
            client.say_shown();
        }
        for _ in 0..3 {
            let mut sent = 0;
            while !client.send(7, &write(cons, &[0; 8000])).is_empty() {
                sent += 8000;
                assert!(sent <= FRAME_TEXT, "{sent} bytes were taken for a frame");
            }
            for tag in 8..70 {
                assert!(client.send(tag, &write(cons, b"x")).is_empty());
            }
            client.press("cq|");
            assert_eq!(client.drain(kbd).len(), usize::from(command == "top"));
            client.send(FRAME_TAG, &T::Read { fid: FRAME, offset: 0, count: 100 });
            assert!(client.server.is_due());
            let mut out = Vec::new();
            client.server.compose(&mut client.buffers[1 - client.shown], &mut out);
            client.shown = 1 - client.shown;
            let tags: Vec<_> = replies(&out).iter().map(|(tag, _)| *tag).collect();
            assert_eq!(tags, [FRAME_TAG].into_iter().chain(7..70).collect::<Vec<_>>());
            assert!(!client.server.is_due());
        }
    }
}

#[test]
fn a_frame_starts_the_count_of_what_is_written_again() {
    let mut client = Client::new();
    let [_, cons] = with_console(&mut client);
    for letter in b'a'..b'f' {
        assert_eq!(client.call(&write(cons, &[letter; 8000])).unwrap(), b"8000");
        assert!(client.frame());
        client.say_shown();
    }
}

#[test]
fn there_is_an_end_to_what_waits_at_all_consoles() {
    let mut client = Client::new();
    let [_, first] = with_console(&mut client);
    let [_, second] = with_console(&mut client);
    (0..3).for_each(|tag| drop(client.send(900 + tag, &write(first, &[0; 8000]))));
    for tag in 1..WAITING_MAX as u16 {
        let out = match tag % 2 {
            0 => client.send(tag, &write(first, b"x")),
            _ => client.send(tag, &T::Read { fid: second, offset: 0, count: 9 }),
        };
        assert!(out.is_empty(), "{tag}");
    }
    assert_eq!(client.call(&write(first, b"x")).unwrap(), b"1");
    assert_eq!(client.start_read(800, second), [say(800, "too many reads of consoles wait")]);
    client.send(801, &T::Flush { oldtag: 1 });
    assert!(client.start_read(800, second).is_empty());
}

/// Requests from before a new version have no answer after it.
#[test]
fn a_new_version_forgets_what_waits_at_a_console() {
    let version = T::Version { msize: MSIZE as u32, version: VERSION };
    let agreed = [(NOTAG, R::Version { msize: MSIZE as u32, version: VERSION })];
    let mut client = with_notes();
    let [_, cons] = with_console(&mut client);
    assert!(client.start_read(7, cons).is_empty());
    assert!(client.start_read(8, NOTES).is_empty());
    assert_eq!(replies(&client.send(NOTAG, &version)), agreed);
    let [root, _] = with_console(&mut client);
    client.put(root, "consctl", "notegroup 41").unwrap();
    let ctl = client.open(root, "wctl", OWRITE).unwrap();
    assert_eq!(read_replies(&client.send(9, &write(ctl, b"delete"))), [say(9, "6")]);

    let mut client = Client::new();
    let [_, cons] = with_console(&mut client);
    (0..FRAME_TEXT / 8000).for_each(|_| drop(client.call(&write(cons, &[0; 8000])).unwrap()));
    assert!(client.send(7, &write(cons, &[0; 8000])).is_empty());
    assert_eq!(replies(&client.send(NOTAG, &version)), agreed);
}

#[test]
fn a_flushed_write_was_done() {
    let mut client = Client::new();
    let [_, cons] = with_console(&mut client);
    (0..FRAME_TEXT / 8000).for_each(|_| drop(client.call(&write(cons, &[0; 8000])).unwrap()));
    assert!(client.send(7, &write(cons, &[0; 8000])).is_empty());
    assert!(client.send(8, &write(cons, b"word")).is_empty());
    for (tag, count) in [(8, 4), (7, 8000)] {
        let out = client.send(9, &T::Flush { oldtag: tag });
        assert_eq!(replies(&out), [(tag, R::Write { count }), (9, R::Flush)]);
    }
    expect_text(&mut client, "word", 0);
}

#[test]
fn a_console_is_raw_while_a_file_holds_it() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    let [one, two] = [(); 2].map(|()| client.open(root, "consctl", OWRITE).unwrap());
    assert!(client.start_read(7, cons).is_empty());
    client.press("cp|");
    let out = client.send(9, &write(one, b"rawon\n"));
    assert_eq!(read_replies(&out), [say(9, "6"), say(7, "p")], "what was typed is ready");
    client.write(one, "rawon").unwrap();
    client.write(two, "rawon").unwrap();
    client.write(one, "rawoff").unwrap();
    client.press("c\x03|");
    assert_eq!(client.start_read(7, cons), [say(7, "\x03")]);
    client.clunk(two);
    client.press("cx|");
    assert!(client.start_read(7, cons).is_empty());
    assert_eq!(client.press("c\n|"), [say(7, "x\n")]);
    expect_text(&mut client, "px\n", 0);
}

#[test]
fn a_key_sends_a_note_to_the_group_that_asked() {
    let mut client = with_notes();
    let [root, cons] = with_console(&mut client);
    client.press("c\x03|");
    client.put(root, "consctl", "notegroup 41").unwrap();
    assert!(client.start_read(7, NOTES).is_empty());
    assert_eq!(client.start_read(8, NOTES), [say(8, "file in use")]);
    assert!(client.start_read(9, cons).is_empty());
    assert_eq!(client.press("ca|c\x03|"), [say(7, "interrupt 41")]);
    client.press("c\x7f|c\x03|c\x03|c\x7f|");
    client.put(root, "consctl", "notegroup 42\n").unwrap();
    client.press("c\x03|");
    let mut next = || client.start_read(7, NOTES);
    assert_eq!(next(), [say(7, "hangup 41")]);
    assert_eq!(next(), [say(7, "interrupt 41")], "two that are the same are one");
    assert_eq!(next(), [say(7, "interrupt 42")]);
    assert!(next().is_empty());
    assert_eq!(replies(&client.send(9, &T::Flush { oldtag: 7 })), [(9, R::Flush)]);
    client.press("c\x03|");
    assert_eq!(client.start_read(7, NOTES), [say(7, "interrupt 42")]);
}

/// The keys of notes drop what was typed in their own window before them, for a read that
/// waits and for the next, and no output, be it shown or a write that waits.
#[test]
fn a_note_drops_the_lines_of_its_window_alone() {
    for key in ["c\x03|", "c\x7f|"] {
        let mut client = Client::new();
        let [first_root, first] = with_console(&mut client);
        client.press("ca|c\n|");
        let [_, second] = with_console(&mut client);
        client.write(second, "out\n").unwrap();
        client.press("cb|c\n|c\x04|cc|");
        assert!(client.press(key).is_empty());
        assert!(client.start_read(7, second).is_empty(), "a line is left");
        assert_eq!(client.press(&format!("cd|c\n|{key}ce|c\n|")), [say(7, "e\n")]);
        for _ in 0..FRAME_TEXT / 8000 {
            client.send(8, &write(second, &[0; 8000]));
        }
        assert!(client.send(9, &write(second, &[0; 8000])).is_empty());
        assert!(client.press(key).is_empty());
        let out = client.send(11, &T::Flush { oldtag: 9 });
        assert_eq!(replies(&out)[0], (9, R::Write { count: 8000 }), "the write is lost");
        client.put(first_root, "wctl", "current").unwrap();
        assert_eq!(client.start_read(10, first), [say(10, "a\n")]);
    }
}

#[test]
fn a_window_that_is_deleted_hangs_up_on_its_programs() {
    let mut client = with_notes();
    let windows = [(); 3].map(|()| with_console(&mut client));
    client.put(windows[0][0], "consctl", "notegroup 41").unwrap();
    client.put(windows[1][0], "consctl", "notegroup 42").unwrap();
    client.clunk(windows[0][1]);
    client.clunk(windows[0][0]);
    assert!(client.start_read(7, NOTES).is_empty(), "the programs of the first closed it");
    let ctl = [1, 2].map(|at: usize| client.open(windows[at][0], "wctl", OWRITE).unwrap());
    let out = client.send(9, &write(ctl[0], b"delete"));
    assert_eq!(read_replies(&out), [say(9, "6"), say(7, "hangup 42")]);
    client.write(ctl[1], "delete").unwrap();
    assert!(client.start_read(7, NOTES).is_empty(), "nobody asked for the notes of the last");
}

#[test]
fn a_read_of_notes_has_room_for_one() {
    let mut client = with_notes();
    let short = T::Read { fid: NOTES, offset: 0, count: 31 };
    assert_eq!(client.call(&short).unwrap_err(), input::ERR_SMALL);
    assert!(client.send(7, &T::Read { fid: NOTES, offset: 0, count: 32 }).is_empty());
}

#[test]
fn a_program_with_the_keyboard_gets_the_keys_of_notes() {
    let mut client = with_notes();
    let [root, _] = with_console(&mut client);
    client.put(root, "consctl", "notegroup 41").unwrap();
    let kbd = client.open(root, "kbd", OREAD).unwrap();
    client.press("c\x03|c\x7f|");
    assert_eq!(client.drain(kbd), ["c\x03|c\x7f|"]);
    assert!(client.start_read(7, NOTES).is_empty());
}

#[test]
fn there_is_an_end_to_the_notes_that_wait() {
    let mut client = with_notes();
    let [root, _] = with_console(&mut client);
    for pid in 0..100 {
        client.put(root, "consctl", &format!("notegroup {pid}")).unwrap();
        client.press("c\x03|");
    }
    let count = (0..100).take_while(|_| !client.start_read(7, NOTES).is_empty()).count();
    assert_eq!(count, 32);
}

#[test]
fn the_wheel_moves_the_text_unless_a_program_has_the_mouse() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    let text = "a\nb\nc\nd\ne\nf\ng\nh\ni";
    client.write(cons, text).unwrap();
    client.point(120, 100, 8);
    expect_text(&mut client, text, 0);
    client.point(100, 85, 8);
    client.point(159, 119, 0);
    expect_text(&mut client, text, 3);
    client.point(100, 85, 8);
    client.point(100, 85, 16);
    client.point(159, 119, 0);
    expect_text(&mut client, text, 3);
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    client.point(100, 85, 16);
    client.point(159, 119, 0);
    expect_text(&mut client, text, 3);
    client.clunk(mouse);
    let fb = client.open(root, "fb", OWRITE).unwrap();
    client.point(100, 85, 16);
    client.clunk(fb);
    client.point(159, 119, 0);
    expect_text(&mut client, text, 3);
    client.press("cj|");
    expect_text(&mut client, &format!("{text}j"), 0);
}

/// Each click is a message with 8 or 16 in its buttons, and the next is without it.
#[test]
fn a_program_with_the_mouse_gets_each_click_of_the_wheel() {
    let mut client = Client::new();
    let [root, cons] = with_console(&mut client);
    let text = "a\nb\nc\nd\ne\nf\ng\nh\ni";
    client.write(cons, text).unwrap();
    client.point(100, 85, 0);
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    for buttons in [8, 8, 16] {
        client.point(100, 85, buttons);
    }
    assert_eq!(client.drain(mouse), ["90 55 8", "90 55 8", "90 55 16", "90 55 0"]);
    assert!(client.start_read(7, mouse).is_empty());
    assert_eq!(client.point(100, 85, 8), [say(7, "90 55 8")], "a read that waits gets it");
    assert_eq!(client.start_read(7, mouse), [say(7, "90 55 0")]);
    for buttons in [1, 9, 17] {
        client.point(100, 85, buttons);
    }
    assert_eq!(client.drain(mouse), ["90 55 1", "90 55 9", "90 55 17", "90 55 1"]);
    client.point(100, 85, 0);
    assert_eq!(client.drain(mouse), ["90 55 0"]);
    client.point(159, 119, 0);
    expect_text(&mut client, text, 0);
}

#[test]
fn a_console_refuses_what_it_does_not_know() {
    let mut client = Client::new();
    let [root, _] = with_console(&mut client);
    for text in ["", "raw", "notegroup x", "notegroup -1", "notegroup +1", "notegroup 1 2"] {
        let refused = client.put(root, "consctl", text);
        assert_eq!(refused.unwrap_err(), "bad console control message", "{text}");
    }
    let refused = client.put(root, "consctl", "notegroup");
    assert_eq!(refused.unwrap_err(), "notegroup needs a pid in a window");
    for mode in [OREAD, ORDWR] {
        assert_eq!(client.open(root, "consctl", mode).unwrap_err(), "permission denied");
    }
}

/// Whatever is asked of the consoles of windows that come and go, each request has one answer,
/// and none waits once its window is gone.
#[test]
fn every_request_has_one_answer() {
    const PIECES: [&[u8]; 12] = [
        b"\n",
        b"\r",
        b"\t",
        b"\x08",
        b"\0",
        b"\xff",
        b"\xe2\x82",
        b"rawon",
        b"rawoff",
        b"notegroup ",
        b"17",
        b"some words",
    ];
    let (seeds, rounds) = if cfg!(miri) { (1, 200) } else { (8, 4000) };
    for seed in 0..seeds {
        let mut random = Random(seed);
        let mut client = with_notes();
        let mut windows: Vec<Vec<u32>> = Vec::new();
        let mut waiting = BTreeSet::new();
        for round in 0..rounds {
            let tag = 100 + (0..).find(|tag| !waiting.contains(&(100 + tag))).unwrap();
            let mut settle = |out: &[u8]| {
                for (tag, _) in replies(out) {
                    assert!(waiting.remove(&tag), "an answer to nothing, {tag}, in {round}");
                }
            };
            if windows.is_empty() || (windows.len() < 5 && random.below(40) == 0) {
                let [root, cons] = with_console(&mut client);
                let ctl = client.open(root, "consctl", OWRITE).unwrap();
                windows.push(vec![cons, ctl, root]);
            }
            let at = random.below(windows.len());
            let fid = |random: &mut Random| windows[at][random.below(windows[at].len())];
            let pieces = (0..random.below(6)).map(|_| PIECES[random.below(PIECES.len())]);
            let mut data = pieces.collect::<Vec<_>>().concat();
            let request = match random.below(9) {
                0 | 1 => T::Read { fid: fid(&mut random), offset: 0, count: 40 },
                2 | 3 => write(fid(&mut random), &data),
                4 => {
                    data.resize(8000, b'x');
                    write(windows[at][0], &data)
                }
                5 => T::Read { fid: NOTES, offset: 0, count: 40 },
                6 => {
                    let key = ["ca|", "c\n|", "c\x03|", "c\x7f|", "c\x04|"][random.below(5)];
                    let out = client.press(key);
                    out.iter().for_each(|(tag, _)| assert!(waiting.remove(tag)));
                    continue;
                }
                7 if random.below(4) == 0 => {
                    let fid = windows[at].remove(0);
                    if windows[at].is_empty() {
                        windows.remove(at);
                    }
                    T::Clunk { fid }
                }
                7 => T::Flush { oldtag: 100 + random.below(20) as u16 },
                _ => {
                    client.send(FRAME_TAG, &T::Read { fid: FRAME, offset: 0, count: 100 });
                    let mut out = Vec::new();
                    client.server.compose(&mut client.buffers[0], &mut out);
                    let frame = message_len(&out).unwrap();
                    settle(&out[frame..]);
                    continue;
                }
            };
            let out = client.send(tag, &request);
            waiting.insert(tag);
            if let T::Flush { oldtag } = request {
                waiting.remove(&oldtag);
                let last = replies(&out).last().map(|(tag, _)| *tag);
                assert_eq!(last, Some(tag), "a flush is answered last");
                waiting.remove(&tag);
                continue;
            }
            for (tag, _) in replies(&out) {
                assert!(waiting.remove(&tag), "an answer to nothing, {tag}, in {round}");
            }
        }
        for fid in windows.concat() {
            let out = client.send(3, &T::Clunk { fid });
            replies(&out).iter().for_each(|(tag, _)| assert!(waiting.remove(tag) || *tag == 3));
        }
        client.send(3, &T::Flush { oldtag: 100 });
        assert!(waiting.len() <= 1, "only a read of notes waits: {waiting:?}");
    }
}
