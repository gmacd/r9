//! Windows that get another size: by a message, by an edge, and by two clicks on the title.

use super::hand::{drag, with_starter};
use super::*;
use crate::hand::DOUBLE_MS;

const RESIZED: &str = "window resized";

/// A window of 40 by 20 at `x`, 30, with a program that reads its mouse: the fids of its
/// directory and of `mouse`.
fn window(client: &mut Client, x: i32) -> [u32; 2] {
    let root = client.attach(&format!("new -r {x} 30 40 20")).unwrap();
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    [root, mouse]
}

/// Where the window `root` is.
fn place(client: &mut Client, root: u32) -> String {
    let text = client.get(root, "wctl").unwrap();
    text.split(" visible").next().unwrap().into()
}

/// Click at `x`, `y`, pressing at the time `ms`.
fn click(client: &mut Client, x: i32, y: i32, ms: u32) {
    client.point_at(x, y, 1, ms);
    client.point_at(x, y, 0, ms.wrapping_add(50));
}

fn flip(fbctl: u32) -> T<'static> {
    T::Write { fid: fbctl, offset: 0, data: b"flip" }
}

#[test]
fn the_files_from_before_are_of_no_use_and_new_ones_are() {
    let mut client = Client::new();
    let [root, fb, fbctl] = doubled(&mut client);
    let old = client.segments.made.borrow()[0].clone();
    client.put(root, "wctl", "resize 20 40 30 50").unwrap();
    assert_eq!(client.get(root, "wctl").unwrap(), "20 40 30 50 visible current\n");
    assert_eq!(client.segments.live.get(), 1, "the old memory stays");
    for (fid, text) in [(fb, "abcd"), (fbctl, "double"), (fbctl, "flip"), (fbctl, "flip 0 0 1 1")] {
        assert_eq!(client.write(fid, text).unwrap_err(), RESIZED);
    }
    assert_eq!(client.read(fb).unwrap_err(), RESIZED);
    assert_eq!(client.read(fbctl).unwrap(), "30 50 120 x8r8g8b8 0\n");
    let new = client.open(root, "fb", ORDWR).unwrap();
    client.write(new, "abcd").unwrap();
    assert_eq!(client.write(fbctl, "flip").unwrap_err(), RESIZED, "it flips for another program");
    assert_eq!(client.open(root, "fb", ORDWR).unwrap_err(), "file in use");
    let fbctl = client.open(root, "fbctl", ORDWR).unwrap();
    let path = client.get(root, "fbmem").unwrap();
    client.write(fbctl, "double").unwrap();
    client.clunk(fb);
    client.frame();
    assert_eq!(client.pixel(25, 45), 0, "the text is seen when the old file is closed");
    let start: usize =
        client.read(fbctl).unwrap().split(' ').nth(4).unwrap().trim().parse().unwrap();
    old.borrow_mut().fill(0x11);
    let made = client.segments.made.borrow()[path.trim().parse::<usize>().unwrap()].clone();
    made.borrow_mut()[start..start + 120 * 50].fill(0x22);
    assert!(client.send(7, &flip(fbctl)).is_empty());
    client.frame();
    assert_eq!(client.pixel(20, 40), 0x2222_2222);
    assert_eq!(client.pixel(49, 89), 0x2222_2222);
    client.clunk(new);
    client.frame();
    assert_eq!(client.pixel(40, 80), PAPER, "the text is not seen");
}

/// Whoever had no part in a window's program gets it no sooner than without the new size.
#[test]
fn only_the_same_attach_takes_a_window_again() {
    let mut client = Client::new();
    let [root, fb, _] = doubled(&mut client);
    let all = client.attach("").unwrap();
    client.put(root, "wctl", "resize 10 30 50 20").unwrap();
    assert_eq!(client.open(all, "1/fb", ORDWR).unwrap_err(), "file in use");
    let new = client.open(root, "fb", ORDWR).unwrap();
    client.clunk(fb);
    client.put(root, "wctl", "resize 10 30 60 20").unwrap();
    assert_eq!(client.open(all, "1/fb", ORDWR).unwrap_err(), "file in use");
    client.clunk(new);
    let other = client.open(all, "1/fb", ORDWR).unwrap();
    client.put(root, "wctl", "resize 10 30 50 20").unwrap();
    assert_eq!(client.open(root, "fb", ORDWR).unwrap_err(), "file in use");
    let again = client.attach("").unwrap();
    assert_eq!(client.open(again, "1/fb", ORDWR).unwrap_err(), "file in use");
    client.clunk(other);
    client.open(root, "fb", ORDWR).unwrap();
}

/// Memory that no program has seen is good for the next one.
#[test]
fn opening_the_files_again_makes_no_memory() {
    let mut client = Client::new();
    let root = client.attach("new -r 10 30 40 20").unwrap();
    client.open(root, "fb", ORDWR).unwrap();
    client.get(root, "fbmem").unwrap();
    client.put(root, "wctl", "resize 10 30 50 20").unwrap();
    client.open(root, "fb", ORDWR).unwrap();
    assert_eq!(client.get(root, "fbmem").unwrap(), "1\n");
}

#[test]
fn a_size_that_changes_while_the_files_are_opened_is_told() {
    let mut client = Client::new();
    let root = client.attach("new -r 10 30 40 20").unwrap();
    let resize = |client: &mut Client, width| {
        client.put(root, "wctl", &format!("resize 10 30 {width} 20")).unwrap();
    };
    client.open(root, "fb", ORDWR).unwrap();
    resize(&mut client, 50);
    let fbctl = client.open(root, "fbctl", ORDWR).unwrap();
    assert_eq!(client.write(fbctl, "double").unwrap_err(), RESIZED, "fb is the older one");
    client.open(root, "fb", ORDWR).unwrap();
    client.write(fbctl, "double").unwrap();
    resize(&mut client, 60);
    client.open(root, "fb", ORDWR).unwrap();
    assert_eq!(client.write(fbctl, "double").unwrap_err(), RESIZED, "fbctl is the older one");
}

#[test]
fn a_program_that_sleeps_is_told_by_its_mouse() {
    let mut client = Client::new();
    let [root, mouse] = window(&mut client, 10);
    client.point(12, 33, 0);
    client.drain(mouse);
    assert!(client.start_read(7, mouse).is_empty());
    client.point(150, 110, 0);
    let wctl = client.open(root, "wctl", OWRITE).unwrap();
    assert!(client.tell(wctl, b"move 20 40").is_empty(), "the size is the same");
    assert!(client.tell(wctl, b"resize 10 30 40 20").is_empty(), "the size is the same");
    assert_eq!(client.tell(wctl, b"resize 10 30 50 20"), [say(7, "r 2 3 0")]);
    assert!(client.drain(mouse).is_empty(), "it is told twice");
    client.tell(wctl, b"hide");
    assert!(client.start_read(7, mouse).is_empty());
    assert_eq!(client.tell(wctl, b"resize 10 30 40 20"), [say(7, "r 2 3 0")]);
    client.tell(wctl, b"unhide");
    assert!(client.start_read(7, mouse).is_empty());
    drag(&mut client, &[(51, 25, 1), (61, 25, 1)]);
    assert_eq!(client.point(61, 25, 0), [say(7, "r 2 3 0")]);
    assert!(client.start_read(7, mouse).is_empty());
    click(&mut client, 20, 20, 1000);
    assert_eq!(client.point_at(20, 20, 1, 1100), [say(7, "r 2 3 0")]);
}

#[test]
fn a_flip_from_before_is_shown_and_answered() {
    let mut client = Client::new();
    let [root, fb, fbctl] = doubled(&mut client);
    client.write(fb, "\x01\x01\x01\x01").unwrap();
    assert!(client.send(7, &flip(fbctl)).is_empty());
    client.put(root, "wctl", "resize 10 30 80 60").unwrap();
    assert!(client.frame());
    assert_eq!(client.say_shown(), [7]);
    assert_eq!(
        [(10, 30), (11, 30), (89, 89)].map(|(x, y)| client.pixel(x, y)),
        [0x0101_0101, 0, 0]
    );
    let text = client.send(8, &flip(fbctl));
    assert_eq!(read_replies(&text), [say(8, RESIZED)]);
}

#[test]
fn a_program_whose_window_is_gone_holds_no_memory() {
    for is_told in [true, false] {
        let mut client = Client::new();
        let [root, fb, fbctl] = doubled(&mut client);
        let mouse = client.open(root, "mouse", OREAD).unwrap();
        assert!(client.start_read(7, mouse).is_empty());
        let wctl = client.open(root, "wctl", OWRITE).unwrap();
        assert_eq!(client.tell(wctl, b"resize 10 30 60 50"), [say(7, "r 0 0 0")]);
        if is_told {
            client.open(root, "fb", ORDWR).unwrap();
            client.get(root, "fbmem").unwrap();
        }
        assert!(client.start_read(7, mouse).is_empty());
        assert_eq!(client.tell(wctl, b"delete"), [say(7, "window is gone")]);
        assert_eq!(client.segments.live.get(), 0);
        for (fid, text) in [(fb, "abcd"), (fbctl, "flip"), (wctl, "resize 10 30 40 20")] {
            assert_eq!(client.write(fid, text).unwrap_err(), "window is gone");
        }
        assert_eq!(client.open(root, "fb", ORDWR).unwrap_err(), "window is gone");
        (root..=client.last_fid).for_each(|fid| drop(client.send(9, &T::Clunk { fid })));
        assert_eq!(client.attach("new").map(|_| client.segments.live.get()), Ok(1));
    }
}

#[test]
fn many_sizes_while_a_program_draws_keep_one_memory() {
    let mut random = Random(3);
    let mut client = Client::new();
    let [root, mut fb, mut fbctl] = doubled(&mut client);
    let cons = client.open(root, "cons", OWRITE).unwrap();
    for round in 0..500 {
        let [width, height] = [(); 2].map(|()| random.below(100) + 8);
        client.put(root, "wctl", &format!("resize 5 30 {width} {height}")).unwrap();
        client.write(cons, "some words\n").unwrap();
        if random.below(3) > 0 {
            let old = [fb, fbctl];
            [fb, fbctl] = ["fb", "fbctl"].map(|name| client.open(root, name, ORDWR).unwrap());
            client.get(root, "fbmem").unwrap();
            old.into_iter().for_each(|fid| client.clunk(fid));
            client.write(fbctl, "double").unwrap();
            assert!(client.send(7, &flip(fbctl)).is_empty());
        }
        client.frame();
        client.say_shown();
        assert_eq!(client.segments.live.get(), 1, "round {round}");
    }
}

#[test]
fn a_size_that_makes_no_sense_changes_nothing() {
    let mut client = Client::new();
    let [root, mouse] = window(&mut client, 10);
    for (message, error) in [
        ("resize", "bad argument"),
        ("resize 10 30 40", "bad argument"),
        ("resize 10 30 40 20 1", "bad argument"),
        ("resize 10 30 -40 20", "bad argument"),
        ("resize 10 30 x 20", "bad argument"),
        ("resize 2147483647 30 40 20", "bad argument"),
        ("resize 10 30 99999999999 20", "bad argument"),
        ("resize 10 30 7 20", "bad size or place for a window"),
        ("resize 10 30 40 0", "bad size or place for a window"),
        ("resize 10 30 4097 20", "bad size or place for a window"),
        ("resize 10 30 4096 4096", "bad size or place for a window"),
        ("resize -20000 30 40 20", "bad size or place for a window"),
        ("resize 2000000000 2000000000 40 20", "bad size or place for a window"),
    ] {
        assert_eq!(client.put(root, "wctl", message).unwrap_err(), error, "{message}");
    }
    assert_eq!(place(&mut client, root), "10 30 40 20");
    assert!(client.drain(mouse).is_empty());
    let popup = client.attach("new -m -r 0 0 40 20").unwrap();
    assert_eq!(client.put(popup, "wctl", "resize 10 30 50 20").unwrap_err(), "permission denied");
}

#[test]
fn an_edge_or_a_corner_goes_with_the_mouse() {
    for (from, to, wanted) in [
        ((9, 25), (19, 29), "20 30 30 20"),
        ((51, 25), (61, 30), "10 30 50 20"),
        ((55, 25), (65, 30), "10 30 50 20"),
        ((30, 5), (33, 1), "10 26 40 24"),
        ((30, 51), (33, 61), "10 30 40 30"),
        ((9, 5), (13, 9), "14 34 36 16"),
        ((50, 5), (60, 1), "10 26 50 24"),
        ((10, 51), (5, 61), "5 30 45 30"),
        ((51, 51), (71, 71), "10 30 60 40"),
        ((51, 25), (0, 25), "10 30 8 20"),
        ((9, 25), (150, 25), "42 30 8 20"),
    ] {
        for button in [1, 2] {
            let mut client = with_starter();
            let [root, _] = window(&mut client, 10);
            let [_, other] = window(&mut client, 100);
            client.point(from.0, from.1, button);
            let current = client.get(root, "wctl").unwrap();
            assert!(current.ends_with("visible current\n"), "the window is not raised");
            client.point(to.0, to.1, button);
            assert_eq!(place(&mut client, root), "10 30 40 20", "it does not wait");
            client.frame();
            let numbers: Vec<_> = wanted.split(' ').map(|n| n.parse::<usize>().unwrap()).collect();
            let [left, top, width, height] = numbers[..] else { unreachable!() };
            for (x, y) in [(left, top), (left + width - 1, top + height - 1)] {
                let is_under_cursor =
                    (0..20).contains(&(x as i32 - to.0)) && (0..20).contains(&(y as i32 - to.1));
                assert!(is_under_cursor || client.pixel(x, y) == 0xffe0_4040, "no outline");
            }
            client.point(to.0, to.1, 0);
            assert_eq!(place(&mut client, root), wanted, "{from:?} with {button}");
            assert!(client.drain(other).is_empty());
            client.frame();
            let row = &client.buffers[client.shown].0;
            assert!(!row.contains(&0xffe0_4040), "the outline stays");
        }
    }
}

#[test]
fn an_edge_that_is_given_up_stays() {
    for how in ["click", "button", "hidden", "mouse", "popup"] {
        let mut client = Client::new();
        let [root, mouse] = window(&mut client, 10);
        client.point(51, 25, 1);
        client.point(53, 27, 1);
        if how != "click" {
            client.point(80, 25, 1);
        }
        match how {
            "click" => {}
            "button" => drop(client.point(80, 25, 5)),
            "hidden" => client.put(root, "wctl", "hide").unwrap(),
            "mouse" => drop(client.send(9, &T::Remove { fid: MOUSE })),
            _ => {
                let popup = client.attach("new -m -r 0 0 20 20").unwrap();
                client.clunk(popup);
            }
        }
        if how != "mouse" {
            client.point(if how == "click" { 53 } else { 90 }, 27, 0);
        }
        client.put(root, "wctl", "unhide").unwrap();
        assert_eq!(place(&mut client, root), "10 30 40 20", "{how}");
        assert!(client.drain(mouse).is_empty());
        client.frame();
        assert!(!client.buffers[client.shown].0.contains(&0xffe0_4040), "the outline stays: {how}");
    }
}

#[test]
fn a_window_above_has_the_place_before_an_edge_below() {
    let mut client = Client::new();
    let [below, _] = window(&mut client, 10);
    let [above, mouse] = window(&mut client, 40);
    client.point(51, 40, 1);
    assert_eq!(client.drain(mouse), ["11 10 1"]);
    drag(&mut client, &[(61, 40, 1), (61, 40, 0)]);
    assert_eq!(place(&mut client, below), "10 30 40 20");
    drag(&mut client, &[(35, 25, 1), (25, 25, 0)]);
    assert_eq!(place(&mut client, above), "30 30 50 20", "the edge is only on the border");
}

#[test]
fn the_left_button_moves_a_window_by_its_title() {
    let mut client = Client::new();
    let [root, mouse] = window(&mut client, 10);
    let [_, other] = window(&mut client, 60);
    drag(&mut client, &[(30, 15, 1), (33, 18, 1), (30, 12, 0)]);
    assert_eq!(client.get(root, "wctl").unwrap(), "10 30 40 20 visible current\n");
    drag(&mut client, &[(5, 100, 1), (5, 100, 0), (30, 15, 1), (34, 15, 1)]);
    assert_eq!(place(&mut client, root), "14 30 40 20");
    drag(&mut client, &[(31, 16, 1), (31, 16, 0)]);
    assert_eq!(place(&mut client, root), "11 31 40 20", "it does not go on by less");
    assert!(client.drain(mouse).is_empty() && client.drain(other).is_empty());
}

/// The place of a window that fills the screen.
const WHOLE: &str = "2 26 156 92";

#[test]
fn two_clicks_on_the_title_fill_the_screen_and_go_back() {
    let mut client = Client::new();
    let [root, mouse] = window(&mut client, 10);
    let [other, _] = window(&mut client, 60);
    for y in [15, 0] {
        for wanted in [WHOLE, "10 30 40 20"] {
            let y = if wanted == WHOLE { 15 } else { y };
            click(&mut client, 30, y, 1000);
            click(&mut client, 31, y, 1000 + DOUBLE_MS - 1);
            assert_eq!(place(&mut client, root), wanted);
        }
    }
    let told = client.drain(mouse);
    assert_eq!(told, ["r 0 0 0"], "it is told of the clicks");
    assert_eq!(place(&mut client, other), "60 30 40 20");
    click(&mut client, 30, 15, 5000);
    click(&mut client, 30, 15, 5000 + DOUBLE_MS);
    assert_eq!(place(&mut client, root), "10 30 40 20", "two clicks that are too far apart");
    click(&mut client, 30, 15, 5000 + 2 * DOUBLE_MS - 1);
    assert_eq!(place(&mut client, root), WHOLE);
    click(&mut client, 30, 15, 5000 + 2 * DOUBLE_MS);
    assert_eq!(place(&mut client, root), WHOLE, "a third click is one more");
    client.point_at(150, 100, 0, 9000);
    click(&mut client, 30, 15, u32::MAX - 100);
    click(&mut client, 30, 15, 100);
    assert_eq!(place(&mut client, root), "10 30 40 20", "the time went round");
}

#[test]
fn other_things_between_two_clicks_make_them_two() {
    for between in ["move", "press", "button", "other", "hide"] {
        let mut client = Client::new();
        let [root, _] = window(&mut client, 10);
        window(&mut client, 110);
        client.point_at(30, 15, 1, 1000);
        match between {
            "move" => drop(drag(&mut client, &[(40, 15, 1), (30, 15, 1)])),
            "button" => drop(client.point_at(30, 15, 5, 1010)),
            _ => {}
        }
        client.point_at(30, 15, 0, 1050);
        match between {
            "press" => click(&mut client, 5, 100, 1060),
            "other" => click(&mut client, 120, 15, 1060),
            "hide" => {
                client.put(root, "wctl", "hide").unwrap();
                client.put(root, "wctl", "unhide").unwrap();
            }
            _ => {}
        }
        click(&mut client, 30, 15, 1200);
        assert_eq!(place(&mut client, root), "10 30 40 20", "{between}");
    }
}

#[test]
fn two_clicks_that_are_apart_are_two() {
    for (x, y, wanted) in [(33, 12, WHOLE), (34, 15, "10 30 40 20"), (30, 11, "10 30 40 20")] {
        let mut client = Client::new();
        let [root, _] = window(&mut client, 10);
        click(&mut client, 30, 15, 1000);
        click(&mut client, x, y, 1100);
        assert_eq!(place(&mut client, root), wanted, "{x} {y}");
    }
}

#[test]
fn a_size_that_a_program_gives_ends_the_hold_of_an_edge() {
    let mut client = Client::new();
    let [root, mouse] = window(&mut client, 10);
    drag(&mut client, &[(51, 25, 1), (61, 25, 1)]);
    client.put(root, "wctl", "resize 10 30 70 20").unwrap();
    client.frame();
    assert!(!client.buffers[client.shown].0.contains(&0xffe0_4040), "the outline stays");
    drag(&mut client, &[(71, 25, 1), (71, 25, 0)]);
    assert_eq!(place(&mut client, root), "10 30 70 20");
    assert_eq!(client.drain(mouse), ["r 0 0 0"]);
    drag(&mut client, &[(81, 25, 1), (91, 25, 1)]);
    client.put(root, "wctl", "resize 20 30 70 20").unwrap();
    client.point(101, 25, 0);
    assert_eq!(place(&mut client, root), "20 30 90 20", "a move ends it");
}

/// A window that fills the screen goes back to its old place after it was moved or hidden, and
/// when it was given a size it fills the screen again and goes back to that.
#[test]
fn a_window_goes_back_to_the_last_size_it_was_given() {
    let mut client = Client::new();
    let [root, _] = window(&mut client, 10);
    let mut time = 1000;
    let mut toggle = |client: &mut Client, x, y| {
        time += 5000;
        click(client, x, y, time);
        click(client, x, y, time + 100);
        place(client, root)
    };
    assert_eq!(toggle(&mut client, 30, 15), WHOLE);
    drag(&mut client, &[(30, 15, 1), (50, 35, 1), (50, 35, 0)]);
    assert_eq!(place(&mut client, root), "22 46 156 92");
    for command in ["hide", "unhide", "current"] {
        client.put(root, "wctl", command).unwrap();
    }
    assert_eq!(toggle(&mut client, 50, 35), "10 30 40 20");
    assert_eq!(toggle(&mut client, 30, 15), WHOLE);
    client.put(root, "wctl", "resize 20 40 50 60").unwrap();
    assert_eq!(toggle(&mut client, 40, 25), WHOLE);
    client.put(root, "wctl", "resize 2 26 156 92").unwrap();
    client.put(root, "wctl", "resize 3 27 156 92").unwrap();
    assert_eq!(toggle(&mut client, 40, 15), "20 40 50 60", "the same size is no other");
    assert_eq!(toggle(&mut client, 40, 25), WHOLE);
    drag(&mut client, &[(159, 70, 1), (149, 70, 1), (159, 70, 0)]);
    assert_eq!(toggle(&mut client, 40, 15), "20 40 50 60", "an edge that is where it was");
}

#[test]
fn a_line_that_is_typed_stays_whole_with_another_size() {
    let mut client = Client::new();
    let root = client.attach("new -r 10 30 100 60").unwrap();
    let cons = client.open(root, "cons", ORDWR).unwrap();
    client.press("ca|cb|cc|cd|ce|cf|");
    client.put(root, "wctl", "resize 10 30 50 60").unwrap();
    client.frame();
    let cursor = |client: &Client, column: usize, row: usize| {
        (0..20).all(|y| client.pixel(20 + column * 10, 30 + row * 20 + y) == 0xffff_ffff)
    };
    assert!(cursor(&client, 2, 1), "the cursor is not after the fold");
    client.press("c\x08|cg|c\n|");
    assert_eq!(client.start_read(7, cons), [say(7, "abcdeg\n")]);
}
