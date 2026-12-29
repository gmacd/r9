//! States that are dumped and built again, and dumps that are damaged.

extern crate std;

use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use super::*;
use crate::played::Player;
use crate::tag;
use crate::testalloc::with_allocations;
use crate::tests::{Random, rounds};

fn dumped(editor: &Editor) -> Vec<u8> {
    let tag = editor.text(TextId::Screen).unwrap();
    let selection = editor.selection(TextId::Screen).unwrap();
    write(editor, "/d", &(tag.slices(0..tag.len()).concat(), selection), 0).unwrap()
}

/// The bytes of each text, in the order of a dump.
fn texts(editor: &Editor) -> Vec<Vec<u8>> {
    let mut seen = vec![];
    let mut texts = vec![];
    for id in editor.windows() {
        let body = editor.body_id(id).unwrap();
        if !seen.contains(&body) {
            seen.push(body);
            let text = editor.text(TextId::Body(id)).unwrap();
            texts.push(text.slices(0..text.len()).concat());
        }
    }
    texts
}

/// An editor on a screen of the same size with the state in `bytes`, whose files have the texts
/// that `editor` has.
fn loaded(bytes: &[u8], editor: &Editor) -> Player {
    let dump = Dump::parse(bytes).unwrap();
    let is_named = |content: &Content| matches!(content, Content::File(_) | Content::Directory);
    let texts = texts(editor).into_iter().zip(&dump.contents);
    let mut files = texts.filter(|(_, content)| is_named(content)).map(|(text, _)| text);
    let screen = editor.desk.screen();
    let mut player = Player::sized(0, screen.width(), screen.height());
    let mut last_id = 1000;
    let desk = dump.build(&mut last_id, |_, _, wanted| {
        let text = files.next().unwrap();
        assert!(wanted == Wanted::Directory || wanted == Wanted::File(text.len()));
        Ok(text)
    });
    player.editor.install(desk.unwrap(), last_id);
    assert!(files.next().is_none());
    player
}

/// What is to be the same after a dump and a load, a line for each part.
fn state(editor: &Editor) -> Vec<String> {
    let desk = &editor.desk;
    let of_tag = |tag: &Sheet| {
        let text = tag.text();
        let [name, own] = [0..tag::name_end(tag), tag.pane().fixed()..text.len()];
        [name, own].map(|range| String::from_utf8_lossy(&text.slices(range).concat()).into_owned())
    };
    let mut lines = vec![format!("{:?} {}", of_tag(&desk.tag), desk.columns.len())];
    let mut bodies = vec![];
    for column in desk.columns.iter() {
        lines.push(format!("{:?} {}", of_tag(&column.tag), column.windows.is_alone()));
        for window in column.windows.iter() {
            let body = desk.bodies.of(window.id).unwrap();
            let pane = desk.bodies.pane(window.id).unwrap();
            let number = bodies.iter().position(|&id| id == body.id).unwrap_or(bodies.len());
            bodies.push(body.id);
            lines.push(format!(
                "{:?} {number} {:?} {} {} {} {:?}",
                of_tag(&window.tag),
                pane.selection(),
                body.is_kept,
                body.is_unsaved(),
                body.sheet.text().is_changed(),
                body.sheet.text().slices(0..body.sheet.text().len()).concat(),
            ));
        }
    }
    lines
}

/// Expect the state of `player` to come back, and one that came back to be dumped as it was.
pub fn check_round_trip(player: &Player) {
    let first = dumped(&player.editor);
    let mut once = loaded(&first, &player.editor);
    assert_eq!(state(&once.editor), state(&player.editor));
    once.check();
    let second = dumped(&once.editor);
    let mut twice = loaded(&second, &once.editor);
    twice.check();
    let third = dumped(&twice.editor);
    assert_eq!(String::from_utf8_lossy(&third), String::from_utf8_lossy(&second));
    assert!(cfg!(miri) || twice.pictures[1].pixels == once.pictures[1].pixels);
}

/// Three columns with all kinds of texts, one of them in three windows.
fn varied() -> Player {
    let mut p = Player::sized(3, 700, 400);
    let lines = crate::played::lines(60);
    let file = p.open("/a/file", &lines);
    let unsaved = p.open("/a/new", "one\ntwo\n");
    p.editor.change(TextId::Body(unsaved), 0..3, b"1\n\xff").unwrap();
    let saved = p.open("/a/other", "text\n");
    p.editor.set_name(saved, b"/a/renamed").unwrap();
    let dir = p.open("/a/", "file\nnew\n");
    for id in [file, dir] {
        p.editor.set_from_file(id).unwrap();
    }
    p.open("/a/+Errors", "none\n");
    p.open("/a/+Output", "output\n");
    let said = p.open("/b/+Errors", "said\n");
    p.editor.change(TextId::Body(said), 0..0, b"I").unwrap();
    let typed = p.open("/b/", "listing\n");
    p.editor.set_from_file(typed).unwrap();
    p.editor.change(TextId::Body(typed), 0..0, b"I").unwrap();
    p.open("", "");
    let twin = p.editor.open_twin(file).unwrap();
    p.editor.open_twin(unsaved).unwrap();
    p.editor.open_twin(unsaved).unwrap();
    p.editor.select(TextId::Body(file), 40..50).unwrap();
    p.editor.show(TextId::Body(twin), 300).unwrap();
    p.editor.change(TextId::Tag(twin), 0..0, b"").unwrap();
    p.check();
    p
}

#[test]
fn all_kinds_of_texts_come_back() {
    let p = varied();
    check_round_trip(&p);
    let said = dumped(&p.editor);
    let said = String::from_utf8_lossy(&said);
    for line in [
        "\nfile 470\n",
        "\ndirectory\n",
        "\nunsaved 6 ",
        "\nsaved 8 5\n",
        "\nother 0 5\n",
        "\nother 1 6\n",
        "\nsaved 10 7\n",
        "\nother 1 9\n",
    ] {
        assert!(said.contains(line), "{line:?} is not in {said}");
    }
    check_round_trip(&Player::sized(0, 300, 200));
}

#[test]
fn places_and_sizes_come_back() {
    let mut p = varied();
    let ids: Vec<_> = p.editor.windows().collect();
    p.editor.desk.columns.slots_mut().next().unwrap().size += 90;
    p.editor.resize(701, 401).unwrap();
    p.pictures = [(); 2].map(|()| crate::tests::Screen::new(701, 401));
    p.check();
    let mut q = loaded(&dumped(&p.editor), &p.editor);
    q.check();
    let sizes = |p: &Player| -> Vec<Vec<i32>> {
        let columns = p.editor.desk.columns.sizes();
        columns
            .map(|(column, width)| {
                let heights = column.windows.sizes().map(|(_, height)| height);
                core::iter::once(width).chain(heights).collect()
            })
            .collect()
    };
    assert_eq!(sizes(&q), sizes(&p));
    let others: Vec<_> = q.editor.windows().collect();
    for (id, other) in ids.into_iter().zip(others) {
        assert_eq!(p.area(TextId::Body(id)), q.area(TextId::Body(other)));
        let place = |p: &Player, id| p.editor.desk.pane(TextId::Body(id)).unwrap().asked();
        assert_eq!(place(&p, id), place(&q, other));
    }
}

/// Damage a dump somewhere, most often in a number.
fn damage(random: &mut Random, bytes: &mut Vec<u8>) {
    let at = random.below(bytes.len().max(1));
    let digits: Vec<_> = (0..bytes.len()).filter(|&at| bytes[at].is_ascii_digit()).collect();
    let starts: Vec<_> = (0..bytes.len()).filter(|&at| at == 0 || bytes[at - 1] == b'\n').collect();
    match random.below(8) {
        0..=2 if !digits.is_empty() => {
            bytes[digits[random.below(digits.len())]] = b'0' + random.below(10) as u8;
        }
        3 if !digits.is_empty() => {
            let at = digits[random.below(digits.len())];
            let new = ["99999999999999999999", "18446744073709551615", "32768", "-1", ""];
            bytes.splice(at..at + 1, new[random.below(new.len())].bytes());
        }
        4 => bytes.truncate(at),
        5 if !bytes.is_empty() => bytes[at] = random.below(256) as u8,
        6 => {
            let part = at..(at + random.below(40)).min(bytes.len());
            let part: Vec<_> = bytes.splice(part, []).collect();
            let to = random.below(bytes.len() + 1);
            bytes.splice(to..to, part);
        }
        _ if starts.len() > 1 => {
            let [from, to] = [(); 2].map(|()| random.below(starts.len()));
            let end = starts.get(from + 1).copied().unwrap_or(bytes.len());
            let line = bytes[starts[from]..end].to_vec();
            bytes.splice(starts[to]..starts[to], line);
        }
        _ => (),
    }
}

/// A damaged dump is an error, or a state that all can be done with.
#[test]
fn a_damaged_dump_is_an_error_or_a_state() {
    let whole = dumped(&varied().editor);
    let mut random = Random::new(11);
    let (mut good, mut bad) = (0, 0);
    let mut player = Player::sized(0, 500, 300);
    for _ in 0..rounds(100_000, 20) {
        let mut bytes = whole.clone();
        for _ in 0..1 + random.below(3) {
            damage(&mut random, &mut bytes);
        }
        let Ok(dump) = Dump::parse(&bytes) else {
            bad += 1;
            continue;
        };
        good += 1;
        if good % 20 != 0 {
            continue;
        }
        let mut last_id = player.editor.last_id();
        let new = random.bytes(9);
        let desk = dump.build(&mut last_id, |_, _, _| Ok(new.clone())).unwrap();
        player.editor.install(desk, last_id);
        player.check_layout();
        if good % 400 == 0 {
            player.check();
        }
    }
    assert!(cfg!(miri) || good > 1000 && bad > 1000, "{good} good, {bad} bad");
}

#[test]
fn too_much_is_an_error() {
    let mut text = String::from("acme dump 1\nin 2\n/d\ntag 0 0 0 0\n\ncolumns 0\n");
    text += &"column 9 0 0\ntag 0 0 0 0\n\n".repeat(MOST);
    assert!(Dump::parse(format!("{text}end\n").as_bytes()).is_ok());
    text += "column 9 0 0\ntag 0 0 0 0\n\nend\n";
    assert_eq!(Dump::parse(text.as_bytes()).err().unwrap().as_str(), "has too many windows");
}

#[test]
fn want_of_memory_is_an_error() {
    let p = varied();
    let whole = dumped(&p.editor);
    let is_done = |fails: usize| {
        let tag = (vec![], 0..0);
        let written = with_allocations(fails, || write(&p.editor, "/d", &tag, 0).map(drop));
        let built = with_allocations(fails, || {
            let mut last_id = 0;
            Dump::parse(&whole)?
                .build(&mut last_id, |_, _, _| Ok(Vec::new()))
                .map_err(|_| ERR_NOMEM)?;
            Ok::<_, Reason>(())
        });
        for result in [&written, &built] {
            assert!(result.as_ref().err().is_none_or(|why| why.as_str() == ERR_NOMEM));
        }
        written.is_ok() && built.is_ok()
    };
    let fails = (0..10_000).find(|&fails| is_done(fails)).unwrap();
    assert!(fails > 20, "{fails}");
}
