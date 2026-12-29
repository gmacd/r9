//! What the mouse does for popups, questions, scripts and borders.

use super::*;
use crate::hand::KEEP_MS;

/// The tag of the read of `start`, by the process that runs the scripts.
const START_TAG: u16 = 1001;

/// A client whose scripts are started: `start` is open and a read of it waits.
fn with_starter() -> Client {
    let mut client = Client::new();
    client.server.set_time(1000);
    client.call(&T::Open { fid: START, mode: ORDWR }).unwrap();
    assert!(client.start_read(START_TAG, START).is_empty());
    client
}

fn told(text: &str) -> Vec<(u16, String)> {
    vec![say(START_TAG, text)]
}

/// Open `name` beside the windows and start a read of it with the tag `tag`.
fn ask(client: &mut Client, name: &str, tag: u16) -> u32 {
    let root = client.attach("").unwrap();
    let fid = client.open(root, name, OREAD).unwrap();
    assert!(client.start_read(tag, fid).is_empty());
    fid
}

/// The replies when the mouse goes along `path`, of places and buttons.
fn drag(client: &mut Client, path: &[(i32, i32, u32)]) -> Vec<(u16, String)> {
    path.iter().flat_map(|&(x, y, buttons)| client.point(x, y, buttons)).collect()
}

/// Expect the window `root`, which is the current one at 10, 30, to be told of the mouse.
fn expect_mouse(client: &mut Client, mouse: u32) {
    drag(client, &[(100, 110, 0), (12, 33, 0)]);
    client.drain(mouse);
    drag(client, &[(13, 34, 1), (13, 34, 0)]);
    assert_eq!(client.drain(mouse), ["3 4 1", "3 4 0"], "the window has no mouse");
}

#[test]
fn a_sweep_gives_its_rectangle_once() {
    for (from, to) in [((20, 30), (59, 89)), ((59, 89), (20, 30)), ((59, 30), (20, 89))] {
        let mut client = Client::new();
        let [_, mouse, _] = with_inputs(&mut client, 10);
        let sweep = ask(&mut client, "sweep", 7);
        assert!(drag(&mut client, &[(from.0, from.1, 0), (from.0, from.1, 4)]).is_empty());
        assert!(client.point(70, 70, 4).is_empty());
        assert_eq!(client.point(to.0, to.1, 0), [say(7, "20 30 40 60\n")]);
        let after = T::Read { fid: sweep, offset: 12, count: 100 };
        assert!(client.call(&after).unwrap().is_empty(), "a reader finds no end");
        assert_eq!(client.read(sweep).unwrap(), "20 30 40 60\n");
        assert!(client.drain(mouse).is_empty(), "a window was told of the sweep");
        expect_mouse(&mut client, mouse);
    }
}

#[test]
fn a_click_is_no_sweep() {
    let mut client = Client::new();
    ask(&mut client, "sweep", 7);
    assert!(drag(&mut client, &[(20, 30, 4), (20, 30, 0), (50, 50, 4), (90, 56, 0)]).is_empty());
    let swept = drag(&mut client, &[(20, 30, 4), (27, 37, 0)]);
    assert_eq!(swept, [say(7, "20 30 8 8\n")]);
}

#[test]
fn another_button_gives_up() {
    for name in ["sweep", "pick"] {
        for path in [&[(12, 33, 1)][..], &[(12, 33, 2)], &[(12, 33, 4), (30, 45, 5)]] {
            let mut client = Client::new();
            let [_, mouse, _] = with_inputs(&mut client, 10);
            let fid = ask(&mut client, name, 7);
            assert_eq!(drag(&mut client, path), [say(7, "")], "{name}");
            assert!(drag(&mut client, &[(15, 35, 4), (15, 35, 0)]).is_empty());
            assert!(client.drain(mouse).is_empty(), "a window was told of it");
            assert_eq!(client.read(fid).unwrap(), "", "it is asked again");
            expect_mouse(&mut client, mouse);
        }
    }
}

#[test]
fn a_pick_gives_the_window_that_was_clicked() {
    let mut client = Client::new();
    with_inputs(&mut client, 10);
    let [_, second, _] = with_inputs(&mut client, 60);
    let pick = ask(&mut client, "pick", 7);
    let beside = [(150, 110, 4), (12, 33, 0), (12, 33, 4), (62, 33, 0), (62, 33, 4), (150, 110, 0)];
    assert!(drag(&mut client, &beside).is_empty());
    assert!(client.point(12, 10, 4).is_empty(), "it was answered at the press");
    assert_eq!(client.point(12, 33, 0), [say(7, "1\n")], "a title is of its window");
    client.clunk(pick);
    assert!(client.drain(second).is_empty());
    ask(&mut client, "pick", 7);
    client.point(62, 33, 4);
    assert_eq!(client.point(62, 33, 0), [say(7, "2\n")]);
}

#[test]
fn a_window_that_goes_while_it_is_clicked_is_not_picked() {
    let mut client = Client::new();
    let [root, mouse, kbd] = with_inputs(&mut client, 10);
    ask(&mut client, "pick", 7);
    client.point(12, 33, 4);
    [root, mouse, kbd].iter().for_each(|&fid| client.clunk(fid));
    let [_, mouse, _] = with_inputs(&mut client, 10);
    assert!(client.point(12, 33, 0).is_empty());
    client.point(12, 33, 4);
    assert_eq!(client.point(12, 33, 0), [say(7, "2\n")]);
    expect_mouse(&mut client, mouse);
}

#[test]
fn a_question_ends_with_its_reader() {
    for name in ["sweep", "pick"] {
        for is_flushed in [true, false] {
            for is_pressed in [true, false] {
                let mut client = Client::new();
                let [_, mouse, _] = with_inputs(&mut client, 10);
                let fid = ask(&mut client, name, 7);
                client.point(100, 80, 4 * u32::from(is_pressed));
                if is_flushed {
                    let out = client.send(9, &T::Flush { oldtag: 7 });
                    assert_eq!(replies(&out), [(9, R::Flush)]);
                } else {
                    let out = client.send(9, &T::Clunk { fid });
                    assert_eq!(read_error(&out), [(7, "file was closed")]);
                }
                client.frame();
                check_marks(&client, 100, 80);
                assert!(client.point(20, 20, 0).is_empty());
                expect_mouse(&mut client, mouse);
                if is_flushed {
                    assert!(client.start_read(7, fid).is_empty(), "it cannot be asked again");
                } else {
                    ask(&mut client, name, 7);
                }
            }
        }
    }
}

/// The errors in `out`, with their tags.
fn read_error(out: &[u8]) -> Vec<(u16, &str)> {
    let error = |(tag, reply)| match reply {
        R::Error { name } => Some((tag, name)),
        _ => None,
    };
    replies(out).into_iter().filter_map(error).collect()
}

/// Expect the arrow at `x`, `y` and no cross.
#[track_caller]
fn check_marks(client: &Client, x: usize, y: usize) {
    assert_eq!(client.pixel(x, y), 0xff00_0000);
    assert_eq!(client.pixel(x - 4, y), BACKGROUND, "the cross stays");
}

#[test]
fn a_question_has_one_reader() {
    let mut client = Client::new();
    let root = client.attach("").unwrap();
    for name in ["sweep", "pick"] {
        let fid = ask(&mut client, name, 7);
        assert_eq!(client.open(root, name, OREAD).unwrap_err(), "file in use");
        assert_eq!(client.open(root, name, OWRITE).unwrap_err(), "permission denied");
        assert_eq!(client.start_read(8, fid), [say(8, "a read of the file waits already")]);
        client.clunk(fid);
    }
}

#[test]
fn two_questions_are_asked_one_after_the_other() {
    let mut client = Client::new();
    with_inputs(&mut client, 10);
    ask(&mut client, "pick", 7);
    ask(&mut client, "sweep", 8);
    let click = [(12, 33, 4), (50, 60, 0), (12, 33, 4), (12, 33, 0)];
    assert_eq!(drag(&mut client, &click), [say(7, "1\n")]);
    assert_eq!(drag(&mut client, &[(12, 33, 4), (51, 62, 0)]), [say(8, "12 33 40 30\n")]);
}

#[test]
fn without_a_mouse_nobody_waits_for_it() {
    let mut client = Client::new();
    let sweep = ask(&mut client, "sweep", 7);
    let pick = ask(&mut client, "pick", 8);
    client.point(50, 50, 4);
    let mut out = read_replies(&client.send(9, &T::Remove { fid: MOUSE }));
    out.sort_unstable();
    assert_eq!(out, [say(7, ""), say(8, ""), say(9, "permission denied")]);
    client.clunk(sweep);
    client.clunk(pick);
    let root = client.attach("").unwrap();
    assert_eq!(client.get(root, "sweep").unwrap(), "");
    client.attach("new -m -r 0 0 20 20").unwrap();
    assert_eq!(client.get(root, "1/wctl").unwrap(), "70 50 20 20 visible\n");
}

#[test]
fn a_sweep_is_outlined_above_the_windows() {
    let mut random = Random(5);
    let mut client = Client::new();
    let mut world = World::default();
    for _ in 0..3 {
        let model = new_model(&mut client, &mut random);
        world.current = Some(model.root);
        world.models.push(model);
    }
    let mut sweep = ask(&mut client, "sweep", 7);
    world.cross = true;
    let place = |random: &mut Random| {
        (random.below(WIDTH) as i32, random.below(HEIGHT) as i32, 4 * (random.below(8) > 0) as u32)
    };
    let mut from = None;
    for _ in 0..200 {
        let (x, y, buttons) = place(&mut random);
        let is_over = !client.point(x, y, buttons).is_empty();
        from = (buttons != 0).then(|| from.unwrap_or((x, y)));
        world.outline = from.map(|from| Rect::between(from, (x, y)));
        (world.cursor, world.cross) = (Some((x, y)), !is_over);
        let model = &mut world.models[random.below(3)];
        draw(&mut client, model, &mut random, 9);
        client.frame();
        check_picture(&client, &world);
        client.say_shown();
        if is_over {
            client.clunk(sweep);
            sweep = ask(&mut client, "sweep", 7);
            world.cross = true;
        }
    }
}

#[test]
fn a_popup_is_around_the_mouse_and_on_the_screen() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let places = [((80, 60), "60 45"), ((0, 0), "0 0"), ((159, 119), "120 90"), ((5, 100), "0 85")];
    for (id, ((x, y), place)) in (1..).zip(places) {
        client.point(x, y, 0);
        let root = client.attach("new -r 9 9 40 30 -m -l menu").unwrap();
        let wctl = client.get(all, &format!("{id}/wctl")).unwrap();
        assert_eq!(wctl, format!("{place} 40 30 visible\n"));
        client.clunk(root);
    }
    for size in ["161 20", "20 121", "160 120", "121 81", "0 5", "2147483647 2147483647"] {
        let refused = client.attach(&format!("new -m -r 0 0 {size}"));
        assert_eq!(refused.unwrap_err(), "bad size or place for a window", "{size}");
    }
    client.attach("new -m").unwrap();
    assert_eq!(client.attach("new -m").unwrap_err(), "there is a popup already");
}

#[test]
fn a_popup_stays_above_and_never_has_the_keys() {
    let mut client = Client::new();
    let [first, _, _] = with_inputs(&mut client, 10);
    client.point(30, 40, 0);
    let popup = client.attach("new -m -r 0 0 20 20").unwrap();
    let kbd = client.open(popup, "kbd", OREAD).unwrap();
    let [second, _, second_kbd] = with_inputs(&mut client, 12);
    client.put(first, "wctl", "top").unwrap();
    client.press("ca|");
    assert_eq!(client.drain(second_kbd), ["ca|"]);
    client.frame();
    assert_eq!(client.pixel(22, 32), 0, "it is not the highest");
    assert_eq!(client.pixel(11, 28), 0xff70_7880);
    for command in ["move 0 0", "top", "bottom", "current", "hide", "unhide", "x", ""] {
        let refused = client.put(popup, "wctl", command);
        assert_eq!(refused.unwrap_err(), "permission denied", "{command}");
    }
    for root in [first, second] {
        client.put(root, "wctl", "hide").unwrap();
    }
    client.press("cb|");
    assert!(client.drain(kbd).is_empty(), "it became the current one");
    client.put(popup, "wctl", "delete\n").unwrap();
    client.attach("new -m").unwrap();
}

#[test]
fn a_popup_has_room_beside_the_most_windows() {
    let mut client = Client::new();
    for _ in 0..WINDOWS_MAX {
        client.attach("new -r 0 0 5 5").unwrap();
    }
    assert_eq!(client.attach("new").unwrap_err(), "too many windows");
    client.attach("new -m").unwrap();
    assert_eq!(client.attach("new").unwrap_err(), "too many windows");
}

/// Make a popup of 20 by 20 and open its `mouse`: the fids of both.
fn popup(client: &mut Client) -> [u32; 2] {
    let root = client.attach("new -m -r 0 0 20 20").unwrap();
    [root, client.open(root, "mouse", OREAD).unwrap()]
}

#[test]
fn a_popup_has_the_mouse_until_it_goes() {
    let mut client = Client::new();
    let [_, window, _] = with_inputs(&mut client, 10);
    client.point(12, 33, 1);
    let [root, mouse] = popup(&mut client);
    drag(&mut client, &[(150, 110, 1), (12, 33, 0), (12, 34, 0), (12, 34, 4)]);
    assert_eq!(client.drain(window), ["2 3 1", "2 3 0"], "the window did not let go");
    assert_eq!(client.drain(mouse), ["10 10 1", "10 10 0", "10 11 4"]);
    client.clunk(mouse);
    client.clunk(root);
    client.point(14, 34, 5);
    assert!(client.drain(window).is_empty(), "the press was not for the window");
    client.point(14, 34, 0);
    expect_mouse(&mut client, window);
}

#[test]
fn a_popup_that_nobody_reads_goes_with_a_click_beside_it() {
    for (opens, reads) in [(false, false), (true, false), (true, true)] {
        let mut client = Client::new();
        let [_, window, _] = with_inputs(&mut client, 10);
        client.point(100, 90, 4);
        let root = client.attach("new -m -r 0 0 20 20").unwrap();
        let mouse = opens.then(|| client.open(root, "mouse", OREAD).unwrap());
        client.point(12, 33, 0);
        client.point(100, 90, 1);
        client.point(100, 90, 0);
        assert!(client.get(root, "wctl").is_ok(), "a click in it removed it");
        if let Some(mouse) = mouse.filter(|_| reads) {
            client.drain(mouse);
            assert!(client.start_read(7, mouse).is_empty());
        }
        let out = client.point(12, 33, 1);
        let gone = [say(7, "window is gone")];
        assert_eq!(out, gone[..usize::from(reads)]);
        assert_eq!(client.get(root, "wctl").unwrap_err(), "window is gone");
        client.point(12, 34, 0);
        assert!(client.drain(window).is_empty(), "the window was told of that click");
        expect_mouse(&mut client, window);
    }
}

#[test]
fn a_script_is_told_the_button_and_the_window() {
    let mut client = with_starter();
    client.attach("new -r 10 30 40 20").unwrap();
    let [_, _, _] = with_inputs(&mut client, 60);
    let cases = [
        ((12, 33, 4), "3 1\n"),
        ((12, 33, 2), "2 1\n"),
        ((150, 110, 4), "3\n"),
        ((150, 110, 2), "2\n"),
        ((12, 33, 6), ""),
        ((12, 33, 8), ""),
        ((62, 33, 4), ""),
        ((62, 33, 2), ""),
        ((12, 10, 2), ""),
        ((12, 10, 4), ""),
    ];
    for ((x, y, buttons), text) in cases {
        let mut replies = client.point(x, y, buttons);
        replies.extend(client.point(x, y, 0));
        if text.is_empty() {
            assert!(replies.is_empty(), "{replies:?} at {x}, {y}, {buttons}");
        } else {
            assert_eq!(replies, told(text));
            assert!(client.start_read(START_TAG, START).is_empty());
            client.write(START, "none").unwrap();
        }
    }
}

#[test]
fn a_quick_click_is_kept_for_the_popup() {
    let mut client = with_starter();
    let [_, window, _] = with_inputs(&mut client, 10);
    assert_eq!(client.point(100, 90, 4), told("3\n"));
    drag(&mut client, &[(104, 92, 4), (105, 93, 0), (12, 33, 0)]);
    client.server.set_time(1000 + KEEP_MS - 1);
    let root = client.attach("new -m -r 0 0 20 20").unwrap();
    assert_eq!(client.get(root, "wctl").unwrap(), "90 80 20 20 visible\n");
    client.point(13, 34, 0);
    client.server.set_time(1000 + 5 * KEEP_MS);
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    assert_eq!(client.drain(mouse), ["10 10 4", "15 13 0", "-77 -46 0"]);
    client.point(14, 34, 0);
    assert_eq!(client.drain(mouse), ["-76 -46 0"]);
    assert!(client.drain(window).is_empty());
    client.clunk(mouse);
    assert!(client.get(root, "wctl").is_ok(), "it ended with its mouse");
    client.clunk(root);
    expect_mouse(&mut client, window);
}

#[test]
fn a_popup_that_never_comes_leaves_the_mouse() {
    for (is_held, start) in [(true, 1000), (false, 1000), (false, u32::MAX - 5)] {
        let mut client = with_starter();
        let [_, window, _] = with_inputs(&mut client, 10);
        client.server.set_time(start);
        client.point(100, 90, 4);
        assert!(client.start_read(START_TAG, START).is_empty());
        client.point(12, 33, 4 * u32::from(is_held));
        client.server.set_time(start.wrapping_add(KEEP_MS - 1));
        client.point(13, 33, 4 * u32::from(is_held));
        assert!(client.drain(window).is_empty());
        client.server.set_time(start.wrapping_add(KEEP_MS));
        client.point(14, 33, 0);
        let first = if is_held { vec![] } else { vec!["4 3 0"] };
        assert_eq!(client.drain(window), first);
        expect_mouse(&mut client, window);
        let [_, mouse] = popup(&mut client);
        assert!(client.drain(mouse).is_empty(), "it got what is over");
    }
}

#[test]
fn a_script_that_cannot_run_leaves_the_mouse_at_once() {
    let mut client = with_starter();
    let [_, window, _] = with_inputs(&mut client, 10);
    client.point(100, 90, 4);
    client.write(START, "none\n").unwrap();
    client.point(100, 90, 0);
    expect_mouse(&mut client, window);
    client.point(100, 90, 4);
    client.write(START, "none").unwrap();
    client.point(100, 90, 0);
    client.point(12, 33, 0);
    assert!(client.drain(window).is_empty(), "none was said of a press that was not told");
    assert_eq!(client.start_read(START_TAG, START), told("3\n"));
    assert_eq!(client.write(START, "some").unwrap_err(), "bad argument");
    client.write(START, "none").unwrap();
    expect_mouse(&mut client, window);
}

#[test]
fn without_a_starter_no_press_is_kept() {
    let mut client = with_starter();
    let [_, window, _] = with_inputs(&mut client, 10);
    client.point(100, 90, 4);
    assert!(client.start_read(START_TAG, START).is_empty());
    let out = client.send(9, &T::Clunk { fid: START });
    assert_eq!(read_error(&out), [(START_TAG, "file was closed")]);
    client.point(100, 90, 0);
    expect_mouse(&mut client, window);
    drag(&mut client, &[(100, 90, 4), (100, 90, 0)]);
    expect_mouse(&mut client, window);
}

#[test]
fn one_script_at_a_time_is_told() {
    let mut client = with_starter();
    assert_eq!(client.point(100, 90, 4), told("3\n"));
    assert!(client.start_read(START_TAG, START).is_empty());
    assert!(drag(&mut client, &[(100, 90, 0), (100, 90, 2), (100, 90, 0)]).is_empty());
    let [root, mouse] = popup(&mut client);
    assert_eq!(client.drain(mouse), ["10 10 4", "10 10 0", "10 10 2", "10 10 0"]);
    assert!(drag(&mut client, &[(100, 90, 4), (100, 90, 0)]).is_empty());
    client.clunk(mouse);
    client.clunk(root);
    assert_eq!(client.point(100, 90, 2), told("2\n"));
}

#[test]
fn a_question_waits_for_the_popup_to_go() {
    let mut client = with_starter();
    client.point(100, 90, 4);
    let [root, mouse] = popup(&mut client);
    ask(&mut client, "sweep", 7);
    client.point(100, 90, 0);
    assert_eq!(client.drain(mouse), ["10 10 4", "10 10 0"]);
    client.frame();
    assert_eq!(client.pixel(100, 90), 0xff00_0000, "the cross is there before the question");
    client.clunk(mouse);
    client.clunk(root);
    client.frame();
    assert_eq!(client.pixel(100, 90), 0xffff_ffff, "there is no cross");
    assert_eq!(drag(&mut client, &[(10, 10, 4), (29, 29, 0)]), [say(7, "10 10 20 20\n")]);
}

#[test]
fn a_border_moves_its_window() {
    let mut client = with_starter();
    let [root, mouse, _] = with_inputs(&mut client, 10);
    let [second, _, _] = with_inputs(&mut client, 60);
    assert!(drag(&mut client, &[(9, 35, 4), (29, 45, 4)]).is_empty());
    assert_eq!(client.get(root, "wctl").unwrap(), "30 40 40 20 visible\n");
    client.point(0, 0, 5);
    assert_eq!(client.get(root, "wctl").unwrap(), "1 -5 40 20 visible\n");
    client.point(12, 40, 1);
    client.point(90, 40, 1);
    client.point(90, 40, 0);
    assert_eq!(client.get(root, "wctl").unwrap(), "13 35 40 20 visible\n");
    assert_eq!(client.get(second, "wctl").unwrap(), "60 30 40 20 visible current\n");
    drag(&mut client, &[(15, 15, 4), (16, 16, 0)]);
    assert_eq!(client.get(root, "wctl").unwrap(), "14 36 40 20 visible\n", "not by its title");
    assert!(client.drain(mouse).is_empty());
    client.point(13, 40, 4);
    client.put(root, "wctl", "hide").unwrap();
    client.put(root, "wctl", "unhide").unwrap();
    client.point(50, 80, 4);
    assert_eq!(client.get(root, "wctl").unwrap(), "14 36 40 20 visible\n");
}

#[test]
fn the_hidden_windows_are_named() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let make = |client: &mut Client, label| client.attach(&format!("new -l {label}")).unwrap();
    let [one, two, three] = ["one", "two words", "three"].map(|label| make(&mut client, label));
    assert_eq!(client.get(all, "hidden").unwrap(), "");
    for root in [three, two] {
        client.put(root, "wctl", "hide").unwrap();
    }
    assert_eq!(client.get(all, "hidden").unwrap(), "two words\nthree\n");
    client.put(two, "wctl", "unhide").unwrap();
    client.put(one, "wctl", "hide").unwrap();
    client.clunk(three);
    assert_eq!(client.get(all, "hidden").unwrap(), "one\n");
}

#[test]
fn whatever_clients_do_the_mouse_comes_back() {
    let mut random = Random(11);
    for _ in 0..300 {
        let mut client = with_starter();
        let mut time = 1000;
        let [_, window, _] = with_inputs(&mut client, 10);
        let all = client.attach("").unwrap();
        for tag in 10..60 {
            match random.below(9) {
                0 => drop(client.attach("new -m -r 0 0 20 20")),
                1 | 2 => {
                    let name = ["sweep", "pick"][random.below(2)];
                    if let Ok(fid) = client.open(all, name, OREAD) {
                        client.start_read(tag, fid);
                    }
                }
                3 => drop(client.send(9, &T::Flush { oldtag: tag - random.below(9) as u16 })),
                4 => {
                    client.send(START_TAG, &T::Read { fid: START, offset: 0, count: 20 });
                }
                5 => time += random.below(900) as u32,
                _ => {
                    let buttons = [0, 1, 2, 4, 4, 5][random.below(6)];
                    client.point(random.below(WIDTH) as i32, random.below(HEIGHT) as i32, buttons);
                }
            }
            client.server.set_time(time);
        }
        client.put(all, "1/wctl", "move 10 30").unwrap();
        client.put(all, "1/wctl", "current").unwrap();
        client.point(150, 5, 0);
        client.server.set_time(time + KEEP_MS);
        for (x, y) in [(159, 0), (0, 119), (159, 119), (0, 0)] {
            drag(&mut client, &[(x, y, 1), (x, y, 0)]);
        }
        client.put(all, "1/wctl", "move 10 30").unwrap();
        expect_mouse(&mut client, window);
    }
}
