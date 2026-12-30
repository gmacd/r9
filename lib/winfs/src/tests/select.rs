//! Selecting with the mouse, the scroll bar, `snarf`, `text`, and a mouse that a program moves.

use super::hand::{ask, drag, with_starter};
use super::*;
use crate::copies::{OPEN_MAX, SNARF_MAX};
use crate::inputs::MOVES_MAX;
use crate::select::{AGAIN_MS, EDGE_MS, FIRST_MS};
use ninep::msg::OTRUNC;
use wintext::{SELECTED, Terminal};

/// The pixel in the text of the window at 10, 30 that is right before the character at `column` in
/// `row`.
fn at(column: i32, row: i32) -> (i32, i32) {
    (20 + column * 10, 30 + row * 20 + 10)
}

/// A window of 100 by 60 at 10, 30, which has 9 columns and 3 rows, with its fid of `cons`, which
/// says `text`.
fn with_text(client: &mut Client, text: &str) -> [u32; 2] {
    let root = client.attach("new -r 10 30 100 60").unwrap();
    let cons = client.open(root, "cons", ORDWR).unwrap();
    client.write(cons, text).unwrap();
    [root, cons]
}

/// Press the left button at `from` and let it go at `to`, places in the text.
fn select(client: &mut Client, from: (i32, i32), to: (i32, i32)) {
    let ((x, y), (to_x, to_y)) = (at(from.0, from.1), at(to.0, to.1));
    drag(client, &[(x, y, 0), (x, y, 1), (to_x, to_y, 1), (to_x, to_y, 0)]);
}

/// What `snarf` holds after `message` to the window `root`.
fn snarf(client: &mut Client, root: u32, message: &str) -> String {
    client.put(root, "wctl", message).unwrap();
    client.get(root, "snarf").unwrap()
}

/// Expect the buffer that is shown to have what the window says, below the cursor of the mouse.
#[track_caller]
fn expect_drawn(client: &Client) {
    let window = &client.server.desk.windows()[0];
    let area = window.area;
    let cursor = client.server.desk.cursor().unwrap_or((WIDTH as i32, 0));
    let mut row = vec![0; area.width() as usize];
    for y in area.top.max(0)..area.bottom.min(HEIGHT as i32) {
        window.terminal().pixels(0, (y - area.top) as usize, &mut row);
        for x in area.left.max(0)..area.right.min(WIDTH as i32) {
            if Shape::Arrow.pixel(x - cursor.0, y - cursor.1).is_none() {
                let shown = client.pixel(x as usize, y as usize);
                assert_eq!(shown, row[(x - area.left) as usize], "at {x}, {y}");
            }
        }
    }
}

/// The first row that is in view in the window of [`with_text`], whose text is `text`.
fn first(client: &Client, text: &str) -> usize {
    let picture = |terminal: &Terminal| {
        let mut picture = vec![0; 100 * 60];
        picture.chunks_mut(100).enumerate().for_each(|(y, row)| terminal.pixels(0, y, row));
        picture
    };
    let shown = picture(client.server.desk.windows()[0].terminal());
    let mut terminal = Terminal::new(100, 60);
    terminal.write(text.as_bytes());
    terminal.scroll(isize::MIN);
    let is_it = |_: &usize| {
        let is_it = picture(&terminal) == shown;
        terminal.scroll(1);
        is_it
    };
    (0..text.len()).find(is_it).unwrap()
}

#[test]
fn text_is_selected_where_no_program_has_the_mouse() {
    let mut client = Client::new();
    let [root, cons] = with_text(&mut client, "one two\nthree");
    select(&mut client, (4, 0), (2, 1));
    client.frame();
    for (x, y, is_selected) in [(61, 31, true), (59, 31, false), (105, 31, true), (21, 51, true)] {
        assert_eq!(client.pixel(x, y) == SELECTED, is_selected, "at {x}, {y}");
    }
    assert_eq!(client.get(root, "snarf").unwrap(), "", "nothing was copied yet");
    assert_eq!(snarf(&mut client, root, "snarf"), "two\nth");
    client.write(cons, "\nmore\nand more\n").unwrap();
    assert_eq!(snarf(&mut client, root, "snarf"), "two\nth");
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    select(&mut client, (0, 0), (3, 0));
    assert_eq!(client.drain(mouse), ["10 10 1", "40 10 0"]);
    client.clunk(mouse);
    assert_eq!(snarf(&mut client, root, "snarf"), "two\nth", "it is the program's mouse");
    select(&mut client, (3, 0), (3, 0));
    assert_eq!(snarf(&mut client, root, "snarf"), "two\nth", "nothing takes nothing's place");
    let fb = client.open(root, "fb", OWRITE).unwrap();
    client.write(fb, "abcd").unwrap();
    select(&mut client, (0, 0), (3, 0));
    client.clunk(fb);
    assert_eq!(snarf(&mut client, root, "snarf"), "two\nth", "a picture was there");
    client.open(root, "fb", OWRITE).unwrap();
    select(&mut client, (0, 0), (3, 0));
    assert_eq!(snarf(&mut client, root, "snarf"), "mor", "no picture was there yet");
}

#[test]
fn the_first_click_in_a_window_only_raises_it() {
    let mut client = Client::new();
    let [root, _] = with_text(&mut client, "one two");
    client.attach("new -r 60 60 40 20").unwrap();
    select(&mut client, (0, 0), (3, 0));
    assert_eq!(client.get(root, "wctl").unwrap(), "10 30 100 60 visible current\n");
    assert_eq!(snarf(&mut client, root, "snarf"), "");
    select(&mut client, (0, 0), (3, 0));
    assert_eq!(snarf(&mut client, root, "snarf"), "one");
}

#[test]
fn a_drag_beyond_an_edge_scrolls_as_long_as_it_lasts() {
    let mut client = Client::new();
    let lines: String = (10..30).map(|n| format!("{n}\n")).collect();
    let [root, _] = with_text(&mut client, &lines);
    let (x, y) = at(1, 1);
    drag(&mut client, &[(x, y, 0), (x, y, 1)]);
    client.frame();
    client.server.set_time(1000);
    drag(&mut client, &[(x, 20, 1)]);
    let mut frames = 0;
    while client.frame() {
        frames += 1;
        client.server.set_time(1000 + frames * EDGE_MS / 2);
        assert!(frames < 100, "it does not end");
    }
    assert!(frames > 30, "it takes {frames} frames for 18 rows");
    let selected = snarf(&mut client, root, "snarf");
    assert_eq!(selected, lines[1..19 * 3 + 1], "the mouse rests, and the selection stays behind");
    drag(&mut client, &[(x, 20, 0)]);
    let selected = snarf(&mut client, root, "snarf");
    assert_eq!(selected, lines[1..19 * 3 + 1], "it goes to the first row");
    let (x, y) = at(0, 0);
    drag(&mut client, &[(x, y, 0), (x, y, 1), (x, 119, 1)]);
    let mut time = 9000;
    client.server.set_time(time);
    client.frame();
    client.server.set_time(time + EDGE_MS);
    client.frame();
    drag(&mut client, &[(x, 60, 1)]);
    while client.frame() {
        time += 1;
        assert!(time < 9100, "it goes on inside");
    }
    drag(&mut client, &[(x, 60, 0)]);
    assert!(snarf(&mut client, root, "snarf").len() < 30, "it scrolls faster than it should");
}

#[test]
fn a_drag_ends_with_what_it_was_for() {
    for how in ["hide", "delete", "mouse", "fb", "popup"] {
        let mut client = Client::new();
        let [root, _] = with_text(&mut client, &"a line\n".repeat(20));
        let (x, y) = at(0, 0);
        drag(&mut client, &[(x, y, 0), (x, y, 1), (x, 5, 1)]);
        client.frame();
        assert!(client.frame(), "it is not under way");
        match how {
            "mouse" => client.open(root, how, ORDWR).map(drop).unwrap(),
            "fb" => {
                let fb = client.open(root, how, ORDWR).unwrap();
                client.write(fb, "abcd").unwrap();
            }
            "popup" => client.attach("new -m -r 0 0 40 40").map(drop).unwrap(),
            how => client.put(root, "wctl", how).unwrap(),
        }
        let frames = (0..10).take_while(|_| client.frame()).count();
        assert!(frames < 5, "it goes on after {how}");
    }
    for how in ["popup", "sweep", "pick", "drag"] {
        let mut client = Client::new();
        let [root, _] = with_text(&mut client, &"a line\n".repeat(20));
        let (x, y) = at(0, 0);
        drag(&mut client, &[(x, y, 0), (x, y, 1), (x + 30, 5, 1)]);
        client.frame();
        assert!(client.frame(), "it is not under way");
        if how == "popup" {
            client.attach("new -m -r 0 0 40 40").unwrap();
        } else {
            ask(&mut client, how, 7);
        }
        drag(&mut client, &[(x, 5, 0), (150, 5, 2), (150, 5, 0)]);
        while client.frame() {}
        let shown = client.get(root, "wctl").unwrap();
        assert!(shown.ends_with("current\n"), "{how} is not over: {shown}");
        let selected = |client: &mut Client| {
            client.put(root, "wctl", "snarf").unwrap();
            client.get(root, "snarf").unwrap()
        };
        let before = selected(&mut client);
        assert!(!before.is_empty());
        client.point(x + 20, y + 20, 0);
        let frames = (0..10).take_while(|_| client.frame()).count();
        assert!(frames < 5, "it goes on after the release under {how}");
        assert_eq!(selected(&mut client), before, "{how}");
    }
}

#[test]
fn two_clicks_select_and_a_third_begins_anew() {
    let mut client = Client::new();
    let [root, _] = with_text(&mut client, "a word\nb");
    let (x, y) = at(4, 0);
    let click = |client: &mut Client, x, ms| {
        client.point_at(x, y, 1, ms);
        client.point_at(x + 3, y, 1, ms);
        client.point_at(x, y, 0, ms);
    };
    click(&mut client, x, 1000);
    click(&mut client, x + 3, 1499);
    assert_eq!(snarf(&mut client, root, "snarf"), "word");
    for (from, ms) in [(x, 500), (x + 4, 499)] {
        client.put(root, "snarf", "none").unwrap();
        click(&mut client, x, 5000);
        click(&mut client, from, 5000 + ms);
        assert_eq!(snarf(&mut client, root, "snarf"), "none", "that is no double click");
        client.point_at(x, 100, 1, 9000);
        client.point_at(x, 100, 0, 9000);
    }
}

#[test]
fn the_buttons_in_the_scroll_bar() {
    let mut client = with_starter();
    let lines: String = (10..90).map(|n| format!("{n}\n")).collect();
    with_text(&mut client, &lines);
    let first = |client: &Client| first(client, &lines);
    client.server.set_time(1000);
    assert_eq!(first(&client), 78);
    drag(&mut client, &[(12, 85, 0), (12, 85, 1), (12, 85, 0)]);
    assert_eq!(first(&client), 76, "by two rows, as the mouse is in the third");
    drag(&mut client, &[(12, 65, 4), (12, 65, 0)]);
    assert_eq!(first(&client), 77);
    drag(&mut client, &[(12, 60, 2), (60, 45, 2), (60, 45, 0)]);
    assert_eq!(first(&client), 81 * 15 / 60, "it follows the mouse");
    client.point(12, 32, 1);
    assert_eq!(first(&client), 19, "the first row goes by one");
    client.frame();
    client.server.set_time(1000 + FIRST_MS - 1);
    assert!(client.frame());
    assert_eq!(first(&client), 19, "it goes on too soon");
    for (ms, wanted) in [(0, 18), (AGAIN_MS - 1, 18), (AGAIN_MS, 17), (2 * AGAIN_MS, 16)] {
        client.server.set_time(1000 + FIRST_MS + ms);
        assert!(client.frame());
        assert_eq!(first(&client), wanted);
    }
    client.point(12, 32, 0);
    client.frame();
    client.server.set_time(9000);
    assert!(!client.frame(), "it goes on");
    client.attach("new -r 60 60 40 20").unwrap();
    assert_eq!(client.point(12, 85, 4)[0].1, "3 1 1\n");
    assert_eq!(first(&client), 16, "it is not the current window's");
}

#[test]
fn shift_and_the_right_button_are_the_middle_one() {
    let mut client = with_starter();
    let [_, _] = with_text(&mut client, "");
    client.press("k\u{f016}|");
    drag(&mut client, &[(150, 110, 0)]);
    assert_eq!(client.point(50, 50, 4)[0].1, "2 1 1\n");
    client.server.set_time(9000);
    client.point(150, 110, 0);
    client.start_read(1001, START);
    assert_eq!(client.point(150, 110, 4)[0].1, "3 2\n", "beside all windows");
    client.server.set_time(19000);
    client.point(150, 110, 0);
    client.start_read(1001, START);
    client.press("K|");
    assert_eq!(client.point(50, 50, 4)[0].1, "3 3 1\n");
}

#[test]
fn a_command_is_copied_from_one_window_and_run_in_another() {
    let mut client = Client::new();
    let [first, _] = with_text(&mut client, "% date\n");
    let second = client.attach("new -r 20 40 100 60").unwrap();
    let cons = client.open(second, "cons", ORDWR).unwrap();
    client.put(first, "wctl", "current").unwrap();
    client.put(first, "wctl", "top").unwrap();
    select(&mut client, (2, 0), (6, 0));
    client.put(first, "wctl", "snarf").unwrap();
    assert!(client.start_read(7, cons).is_empty());
    client.put(second, "wctl", "paste").unwrap();
    client.put(second, "wctl", "current").unwrap();
    assert_eq!(client.press("c\n|"), [say(7, "date\n")]);
    client.press("cx|");
    assert!(client.start_read(7, cons).is_empty());
    let fid = client.open(second, "wctl", OWRITE).unwrap();
    let out = client.send(8, &T::Write { fid, offset: 0, data: b"send" });
    assert!(read_replies(&out).contains(&say(7, "date\n")), "a read that waits gets it");
    client.press("cy|c\n|");
    assert_eq!(client.start_read(7, cons), [say(7, "xy\n")], "what was typed is gone");
}

/// A long paste goes on with each read, though nothing else happens.
#[test]
fn a_paste_goes_on_as_it_is_read() {
    let mut client = Client::new();
    let [root, cons] = with_text(&mut client, "");
    let text: String = (0..3000).map(|n| format!("{n}\n")).collect();
    let snarf = client.open(root, "snarf", OWRITE).unwrap();
    for (n, data) in text.as_bytes().chunks(5000).enumerate() {
        let offset = n as u64 * 5000;
        client.call(&T::Write { fid: snarf, offset, data }).unwrap();
    }
    client.clunk(snarf);
    client.put(root, "wctl", "paste").unwrap();
    assert_eq!(client.put(root, "wctl", "paste").unwrap_err(), "another paste waits for a reader");
    for n in 0..3000 {
        assert_eq!(client.start_read(7, cons), [say(7, &format!("{n}\n"))]);
    }
    assert!(client.start_read(7, cons).is_empty());
}

#[test]
fn a_popup_has_no_text_to_cut() {
    let mut client = Client::new();
    let popup = client.attach("new -m -r 0 0 40 40").unwrap();
    for message in ["cut", "snarf", "paste", "send", "scroll"] {
        assert_eq!(client.put(popup, "wctl", message).unwrap_err(), "permission denied");
    }
}

#[test]
fn snarf_is_one_for_all_windows() {
    let mut client = Client::new();
    let [first, _] = with_text(&mut client, "");
    let [second, _] = with_text(&mut client, "");
    let write = |client: &mut Client, fid, offset, data: &str| {
        client.call(&T::Write { fid, offset, data: data.as_bytes() }).map(drop)
    };
    client.put(first, "snarf", "one\n").unwrap();
    assert_eq!(client.get(second, "snarf").unwrap(), "one\n");
    let reader = client.open(second, "snarf", OREAD).unwrap();
    let writer = client.open(first, "snarf", OWRITE).unwrap();
    write(&mut client, writer, 0, "two ").unwrap();
    assert_eq!(client.get(second, "snarf").unwrap(), "one\n", "half of it is there");
    write(&mut client, writer, 4, "pieces").unwrap();
    assert_eq!(write(&mut client, writer, 11, "x").unwrap_err(), "bad offset in snarf");
    client.clunk(writer);
    assert_eq!(client.get(second, "snarf").unwrap(), "two pieces");
    assert_eq!(client.read(reader).unwrap(), "one\n", "a reader has it as it was");
    client.clunk(reader);
    let appender = client.open(first, "snarf", OWRITE).unwrap();
    write(&mut client, appender, 10, "!").unwrap();
    client.clunk(appender);
    assert_eq!(client.get(second, "snarf").unwrap(), "two pieces!");
    let idle = client.open(first, "snarf", ORDWR).unwrap();
    client.clunk(idle);
    assert_eq!(client.get(second, "snarf").unwrap(), "two pieces!", "nothing was written");
    let emptied = client.open(first, "snarf", OWRITE | OTRUNC).unwrap();
    client.clunk(emptied);
    assert_eq!(client.get(second, "snarf").unwrap(), "");
}

#[test]
fn snarf_has_a_limit_and_so_have_its_openings() {
    let mut client = Client::new();
    let [root, _] = with_text(&mut client, "text");
    client.put(root, "snarf", "before").unwrap();
    let fid = client.open(root, "snarf", OWRITE).unwrap();
    let piece = vec![b'x'; 8000];
    let room = (SNARF_MAX / 8000) as u64;
    for n in 0..room {
        client.call(&T::Write { fid, offset: n * 8000, data: &piece }).unwrap();
    }
    let more = client.call(&T::Write { fid, offset: room * 8000, data: &piece });
    assert_eq!(more.unwrap_err(), "too much text for snarf");
    assert_eq!(client.get(root, "snarf").unwrap(), "before");
    client.clunk(fid);
    client.put(root, "snarf", "after").unwrap();
    let name = |n: usize| if n.is_multiple_of(2) { "text" } else { "snarf" };
    let fids: Vec<_> = (0..OPEN_MAX).map(|n| client.open(root, name(n), OREAD).unwrap()).collect();
    let err = "too many programs have snarf or text open";
    assert_eq!(client.get(root, "snarf").unwrap_err(), err);
    client.put(root, "wctl", "paste").unwrap();
    fids.into_iter().for_each(|fid| client.clunk(fid));
    assert_eq!(client.get(root, "text").unwrap(), "textafter");
}

#[test]
fn text_is_all_that_the_window_says() {
    let mut client = Client::new();
    let [root, cons] = with_text(&mut client, "a line that wraps\n\u{e9}\t%");
    let fid = client.open(root, "text", OREAD).unwrap();
    client.write(cons, "more").unwrap();
    assert_eq!(client.read(fid).unwrap(), "a line that wraps\n\u{e9}\t%");
    let rest = T::Read { fid, offset: 18, count: 2 };
    assert_eq!(client.call(&rest).unwrap(), "\u{e9}".as_bytes());
    assert_eq!(client.open(root, "text", OWRITE).unwrap_err(), "permission denied");
}

#[test]
fn a_program_moves_the_mouse_in_the_current_window() {
    let mut client = Client::new();
    let [first, mouse, _] = with_inputs(&mut client, 10);
    let place = client.server.take_mouse_place();
    assert_eq!(place, None);
    client.put(first, "mouse", "m 5 6\n").unwrap();
    assert_eq!(client.server.take_mouse_place(), Some((15, 36)));
    assert_eq!(client.server.take_mouse_place(), None);
    assert!(client.drain(mouse).is_empty(), "the mouse has not moved yet");
    client.point(15, 36, 0);
    assert_eq!(client.drain(mouse), ["5 6 0"]);
    for bad in ["", "5 6", "m 5", "m 5 6 7", "m -1 0", "m 40 0", "m 0 20", "r 5 6", "m a b"] {
        assert_eq!(client.put(first, "mouse", bad).unwrap_err(), "bad argument", "{bad}");
    }
    let [second, ..] = with_inputs(&mut client, 40);
    let err = "window does not have the mouse there";
    assert_eq!(client.put(first, "mouse", "m 5 6").unwrap_err(), err, "not the current one");
    client.put(first, "wctl", "current").unwrap();
    assert_eq!(client.put(first, "mouse", "m 35 6").unwrap_err(), err, "another is above it");
    client.put(first, "mouse", "m 5 6").unwrap();
    client.put(second, "wctl", "current").unwrap();
    client.attach("new -m -r 0 0 40 40").unwrap();
    assert_eq!(client.put(second, "mouse", "m 5 6").unwrap_err(), err, "a popup has it");
    let mut client = Client::unopened();
    let [root, ..] = with_inputs(&mut client, 10);
    assert_eq!(client.put(root, "mouse", "m 5 6").unwrap_err(), err, "there is no mouse");
}

#[test]
fn a_program_cannot_keep_the_mouse() {
    let mut client = Client::new();
    let [root, ..] = with_inputs(&mut client, 10);
    let count = |client: &mut Client| {
        (0..100).take_while(|_| client.put(root, "mouse", "m 5 6").is_ok()).count()
    };
    assert_eq!(count(&mut client), MOVES_MAX as usize);
    client.point(100, 100, 0);
    assert_eq!(count(&mut client), 0, "the user could not get away");
    client.point(15, 36, 1);
    assert_eq!(count(&mut client), MOVES_MAX as usize);
    client.press("ka|");
    assert_eq!(count(&mut client), MOVES_MAX as usize);
}

/// Whatever happens to the text, both buffers of the screen have it as it is.
#[test]
fn every_selection_is_drawn() {
    let (seeds, rounds) = if cfg!(miri) { (1, 10) } else { (12, 250) };
    for seed in 0..seeds {
        let mut random = Random(seed);
        let mut client = Client::new();
        let [root, cons] = with_text(&mut client, "a first line\n");
        let (mut time, mut selected, mut held) = (0, 0, 0);
        for _ in 0..rounds {
            time += random.below(300) as u32;
            client.server.set_time(time);
            let area = client.server.desk.windows()[0].area;
            let x = area.left + random.below(area.width() as usize) as i32;
            let y = random.below([area.height() as usize, HEIGHT][usize::from(held != 0)]) as i32;
            let (x, y) = (x.min(159), if held != 0 { y } else { (area.top + y).min(119) });
            match random.below(12) {
                0..4 => {
                    let buttons = [1, 1, 0, 2, 4][random.below(5)];
                    client.point_at(x, y, buttons, time);
                    held = buttons;
                }
                4 => {
                    for buttons in [0, 1, 0, 1] {
                        client.point_at(x, area.top + 5, buttons, time);
                        held = buttons;
                    }
                }
                5 => {
                    client.point_at(x, y, [8, 16][random.below(2)], time);
                    held = 0;
                }
                6 => {
                    let (width, height) = (random.below(120) + 8, random.below(70) + 8);
                    let resize = format!("resize 10 30 {width} {height}");
                    client.put(root, "wctl", &resize).unwrap();
                }
                7 => {
                    let messages = ["cut", "snarf", "paste", "send", "scroll"];
                    let _ = client.put(root, "wctl", messages[random.below(5)]);
                }
                8 => {
                    drop(client.press(["cx|", "c\t|", "c\n|", "c\x08|", "c\x15|"][random.below(5)]))
                }
                9 => drop(client.drain(cons)),
                _ => {
                    let text = ["x\n", "some words\n", "\t(a)", "\x08", "\ry", "\u{e9}\n\n\n\n"];
                    let _ = client.write(cons, text[random.below(6)]);
                }
            }
            let window = &client.server.desk.windows()[0];
            selected += usize::from(!window.terminal().selected().is_empty());
            client.frame();
            client.say_shown();
            expect_drawn(&client);
        }
        assert!(selected > rounds / 10, "only {selected} times something was selected");
    }
}
