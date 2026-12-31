//! The files under programs that do what they shouldn't, and a copy of a window made from its events.

use super::*;
use crate::commands::MOST;
use crate::control::LONG_MAX;
use crate::{Piece, Task};
use edittext::Text;

fn bytes_of(client: &mut Client, id: TextId) -> Vec<u8> {
    let editor = &mut client.user.session.editor;
    let len = editor.text(id).unwrap().len();
    editor.bytes(id, 0..len).unwrap().to_vec()
}

fn put_raw(client: &mut Client, fid: u32, data: &[u8]) -> Result<(), String> {
    client.done(&T::Write { fid, offset: 0, data })
}

fn body_of(client: &mut Client, id: WindowId) -> Vec<u8> {
    bytes_of(client, TextId::Body(id))
}

/// "A write replaces the addressed text", also with nothing.
#[test]
fn empty_write_to_data_deletes() {
    let (mut client, id) = Client::with_file("one two\n");
    client.echo("#0,#4", &format!("{}/addr", id.0)).unwrap();
    client.echo("", &format!("{}/data", id.0)).unwrap();
    assert_eq!(String::from_utf8(body_of(&mut client, id)).unwrap(), "two\n");
}

/// The half character of a write that failed is not kept for the next.
#[test]
fn a_write_that_failed_leaves_no_bytes() {
    let (mut client, id) = Client::with_file("");
    client.user.edit(id, &"0123456789abcde\n".repeat(10 << 16));
    let addr = client.open(&format!("{}/addr", id.0), ORDWR).unwrap();
    let data = client.open(&format!("{}/data", id.0), ORDWR).unwrap();
    client.write(addr, ",").unwrap();
    let first = put_raw(&mut client, data, b"a\xc3");
    assert!(first.is_err(), "not refused");
    put_raw(&mut client, data, b"a\xc3").unwrap();
    put_raw(&mut client, data, b"\xa9").unwrap();
    assert_eq!(String::from_utf8_lossy(&body_of(&mut client, id)), "aé");
}

/// What programs print makes only so many windows.
#[test]
fn cons_makes_no_more_windows_than_allowed() {
    let (mut client, _) = Client::with_file("");
    for n in 0..1100u32 {
        client.attach(5000, &format!("/x{n}")).unwrap();
        let names = Names::new(&["acme", "cons"]).unwrap();
        client.done(&T::Walk { fid: 5000, newfid: 5000, names }).unwrap();
        client.done(&T::Open { fid: 5000, mode: OWRITE }).unwrap();
        let _ = client.write(5000, "x");
        client.close(5000);
    }
    let count = client.user.session.editor.windows().count();
    let id = client.user.session.editor.windows().next().unwrap();
    client.user.run(id, "Dump");
    let said = client.user.errors("/d");
    assert!(count <= crate::server::WINDOWS_MAX, "{count} windows, and Dump says {said:?}");
}

/// A program's copy of a window, by its events alone.
fn heed(copy: &mut [Vec<Vec<u8>>; 2], events: &[u8]) -> bool {
    let mut left = events;
    let mut is_all = true;
    while !left.is_empty() {
        let kind = left[1];
        left = &left[2..];
        let mut numbers = [0usize; 4];
        for number in &mut numbers {
            let at = left.iter().position(|&b| b == b' ').unwrap();
            *number = std::str::from_utf8(&left[..at]).unwrap().parse().unwrap();
            left = &left[at + 1..];
        }
        let mut chars = vec![];
        for _ in 0..numbers[3] {
            let len = char_len(left);
            chars.push(left[..len].to_vec());
            left = &left[len..];
        }
        assert_eq!(left[0], b'\n');
        left = &left[1..];
        let text = &mut copy[usize::from(kind.is_ascii_lowercase())];
        let [start, end, flag, count] = numbers;
        assert_eq!(flag, 0);
        match kind.to_ascii_uppercase() {
            b'D' => drop(text.drain(start..end)),
            b'I' => {
                if count == 0 && end - start >= 256 {
                    is_all = false;
                    chars = vec![b"?".to_vec(); end - start];
                }
                assert_eq!(chars.len(), end - start);
                text.splice(start..start, chars);
            }
            _ => panic!("{}", kind as char),
        }
    }
    is_all
}

fn char_len(bytes: &[u8]) -> usize {
    let text = Text::new(bytes[..bytes.len().min(8)].to_vec(), 0).unwrap();
    text.next(0)
}

fn split(bytes: &[u8]) -> Vec<Vec<u8>> {
    let (mut left, mut all) = (bytes, vec![]);
    while !left.is_empty() {
        let (one, rest) = left.split_at(char_len(left));
        all.push(one.to_vec());
        left = rest;
    }
    all
}

fn mirror(is_bad: bool) {
    let mut random = Random::new(if is_bad { 7 } else { 8 });
    for round in 0..rounds(400, 1) {
        let (mut client, id) = Client::with_file("aé€b\nc\u{1f600}d\n");
        let twin = client.user.session.editor.open_twin(id).unwrap();
        let of = if round % 2 == 0 { id } else { twin };
        let event = client.open(&format!("{}/event", of.0), ORDWR).unwrap();
        let addr = client.open(&format!("{}/addr", id.0), ORDWR).unwrap();
        let data = client.open(&format!("{}/data", id.0), ORDWR).unwrap();
        let body = client.open(&format!("{}/body", id.0), ORDWR).unwrap();
        let ctl = client.open(&format!("{}/ctl", id.0), ORDWR).unwrap();
        let mut copy =
            [split(&body_of(&mut client, of)), split(&bytes_of(&mut client, TextId::Tag(of)))];
        let mut log = vec![];
        for _ in 0..30 {
            let len = copy[0].len();
            let (a, b) = (random.below(len + 1), random.below(len + 1));
            let (a, b) = (a.min(b), a.max(b).min(a.min(b) + 3));
            let step = random.below(9);
            log.push((step, a, b));
            match step {
                0..=2 => {
                    client.write(addr, &format!("#{a},#{b}")).unwrap();
                    let good: [&[u8]; 4] = [b"x", "é\n".as_bytes(), "€y".as_bytes(), b"zz"];
                    let bad: [&[u8]; 4] = [b"\xc3x", b"\xa9", b"\xe2\x82", b"\xacz"];
                    let new = if is_bad { bad } else { good }[random.below(4)];
                    let _ = put_raw(&mut client, data, new);
                }
                3 => client.write(body, "ö!").unwrap(),
                4 => {
                    let edit = ["Edit , s/./<&>/g", "Edit , s/[<>]//g", "Edit , x/é|x/ c/ab/"];
                    let session = &mut client.user.session;
                    let command = Piece {
                        bytes: edit[random.below(3)].into(),
                        text: TextId::Body(id),
                        range: 0..0,
                    };
                    session.perform(Task::Run { command, argument: None }, &mut client.user.disk);
                    session.tell_changes(crate::events::Origin::Mouse);
                }
                5 | 6 => {
                    let name = if step == 5 { "Undo" } else { "Redo" };
                    let command = Piece { bytes: name.into(), text: TextId::Body(id), range: 0..0 };
                    let session = &mut client.user.session;
                    let task = session.editor.run(command, None, &mut || None);
                    session.heed(task);
                    let _ = session.editor.settle();
                    session.tell_changes(crate::events::Origin::Mouse);
                }
                7 => client.type_all("k\u{8}é"),
                _ => {
                    let what = ["nomark", "mark", "clean", "dirty", "name /q/z", "cleartag"];
                    let _ = client.write(ctl, what[random.below(6)]);
                }
            }
            let has = client.user.session.editor.has_events(of);
            if has {
                let Reply::Data(events) =
                    client.ask(&T::Read { fid: event, offset: 0, count: 60000 })
                else {
                    panic!("lost")
                };
                if !heed(&mut copy, &events) {
                    let now = split(&body_of(&mut client, of));
                    assert_eq!(copy[0].len(), now.len());
                    copy[0] = now;
                }
            }
            let texts = [TextId::Body(of), TextId::Tag(of)].map(|t| bytes_of(&mut client, t));
            assert_eq!(copy[0].concat(), texts[0], "round {round} {log:?}");
            assert_eq!(copy[1].concat(), texts[1], "round {round} tag {log:?}");
        }
    }
}

#[test]
fn events_say_all_of_good_text() {
    mirror(false);
}

#[test]
fn events_say_all_of_bad_text() {
    mirror(true);
}

/// The smallest case of the one before.
#[test]
fn a_character_that_comes_together_is_told_of() {
    let (mut client, id) = Client::with_file("");
    let body = client.open(&format!("{}/data", id.0), ORDWR).unwrap();
    put_raw(&mut client, body, b"\xa9").unwrap();
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.echo("#0", &format!("{}/addr", id.0)).unwrap();
    let data = client.open(&format!("{}/data", id.0), OWRITE).unwrap();
    put_raw(&mut client, data, b"\xc3").unwrap();
    client.close(data);
    assert_eq!(body_of(&mut client, id), "é".as_bytes());
    assert!(client.user.session.editor.has_events(id), "nothing told");
    client.close(event);
}

#[test]
fn reads_are_slices() {
    let mut random = Random::new(3);
    for _ in 0..300 {
        let (mut client, id) = Client::with_file("");
        let body = client.open(&format!("{}/body", id.0), ORDWR).unwrap();
        for _ in 0..6 {
            let piece: Vec<u8> = (0..random.below(9))
                .map(|_| b"a\xc3\xa9\xe2\x82\xac\n\xf0\x9f"[random.below(9)])
                .collect();
            put_raw(&mut client, body, &piece).unwrap();
        }
        let whole = body_of(&mut client, id);
        for offset in 0..=whole.len() + 2 {
            for count in 0..12 {
                let read =
                    client.ask(&T::Read { fid: body, offset: offset as u64, count: count as u32 });
                let start = offset.min(whole.len());
                let end = (start + count).min(whole.len());
                assert_eq!(read, Reply::Data(whole[start..end].to_vec()));
            }
        }
        let far = client.ask(&T::Read { fid: body, offset: u64::MAX, count: u32::MAX });
        assert_eq!(far, Reply::Data(vec![]));
    }
}

/// Every request has one reply, whatever comes.
#[test]
fn each_request_has_one_reply() {
    use std::collections::BTreeSet;
    let mut random = Random::new(99);
    for _ in 0..rounds(300, 1) {
        let (mut client, _) = Client::with_file("aé\n b.c:3 é\n");
        let mut open: BTreeSet<u16> = BTreeSet::new();
        for tag in 0..400u16 {
            let fid = random.below(12) as u32;
            let newfid = random.below(12) as u32;
            let paths: [&[&str]; 9] = [
                &["acme", "new"],
                &["event"],
                &["ctl"],
                &["addr"],
                &["data"],
                &["body"],
                &["acme", "1"],
                &["acme", "2", "event"],
                &["acme", "cons"],
            ];
            let kinds = ["xdata", "errors", "tag", "..", "index"];
            let writes = [
                "del\n",
                "delete",
                "get\nput\n",
                "name /d/x",
                "KL0 3 ",
                "MX0 0 \nMX2 4 ",
                ",",
                "0",
                "/a/,$",
                "?é?",
                "limit=addr\ndot=addr\nshow",
                "nomark",
                "\u{e9}",
                "Zerox",
                "Undo",
                "clean",
                "dump x y",
                "#3,#1",
                "",
            ];
            let one = [kinds[random.below(5)]];
            let request = match random.below(14) {
                0..=2 => {
                    let names =
                        if random.below(3) == 0 { &one[..] } else { paths[random.below(9)] };
                    let names = Names::new(names).unwrap();
                    T::Walk { fid: if random.below(2) == 0 { 0 } else { fid }, newfid, names }
                }
                3..=5 => T::Open {
                    fid,
                    mode: random.below(4) as u8 | ((random.below(5) == 0) as u8 * 16),
                },
                6..=8 => T::Read {
                    fid,
                    offset: if random.below(9) == 0 {
                        u64::MAX - 3
                    } else {
                        random.below(5) as u64
                    },
                    count: if random.below(9) == 0 { u32::MAX } else { random.below(200) as u32 },
                },
                9 | 10 => T::Write { fid, offset: 0, data: writes[random.below(19)].as_bytes() },
                11 => T::Clunk { fid },
                12 if random.below(2) == 0 => T::Remove { fid },
                12 => T::Stat { fid },
                _ => {
                    let oldtag = random.below(tag as usize + 1) as u16;
                    open.remove(&oldtag);
                    T::Flush { oldtag }
                }
            };
            open.insert(tag);
            for (of, _) in client.ask_as(tag, &request) {
                assert!(open.remove(&of), "{of} answered twice, at {tag} {request:?}");
            }
            if random.below(6) == 0 {
                client.type_all("w");
                for (of, _) in client.answer() {
                    assert!(open.remove(&of), "{of} answered twice");
                }
            }
            let waits: BTreeSet<u16> = client.server.waiting().collect();
            assert_eq!(open, waits, "after {request:?}");
        }
    }
}

/// A program's `del` that fails doesn't take the warning that the user is to have.
#[test]
fn a_refused_del_of_a_program_leaves_the_user_a_warning() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "typed for an hour ");
    client.ctl(id, "del").unwrap_err();
    let is_said = !client.user.errors("/d").is_empty();
    client.user.run(id, "Del");
    let is_there = client.user.session.editor.windows().any(|held| held == id);
    assert!(is_there || is_said, "the text is gone, and the user was told nothing");
}

/// The same with `get`, and then the user's `Exit`.
#[test]
fn a_refused_get_of_a_program_leaves_the_user_a_warning() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "typed for an hour ");
    client.ctl(id, "get").unwrap_err();
    let is_said = !client.user.errors("/d").is_empty();
    let command = Piece { bytes: b"Exit".into(), text: TextId::Screen, range: 0..0 };
    let session = &mut client.user.session;
    let is_end = session.perform(Task::Run { command, argument: None }, &mut client.user.disk);
    assert!(!is_end || is_said, "the editor ends, and the user was told nothing");
}

/// And with `put`, when the file has changed.
#[test]
fn a_refused_put_of_a_program_leaves_the_user_a_warning() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "mine ");
    client.user.disk.write("/d/f", 0o666, [b"of somebody else, and longer\n", b""]).unwrap();
    client.ctl(id, "put").unwrap_err();
    let is_said = !client.user.errors("/d").is_empty();
    client.user.run(id, "Put");
    let now = client.user.disk.read("/d/f").unwrap();
    assert!(is_said || now.starts_with(b"of somebody"), "written over, and nothing said");
}

/// A program with one thread that writes for a while, and then reads its events.
#[test]
fn a_program_may_write_a_little_before_it_reads() {
    let (mut client, id) = Client::with_file("");
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    let body = client.open(&format!("{}/body", id.0), OWRITE).unwrap();
    for n in 0..1000 {
        client.write(body, &format!("{n} {}\n", "x".repeat(70))).unwrap();
        if !client.user.session.editor.has_events(id)
            || client.user.session.editor.events(id).is_err()
        {
            panic!("events lost after {n} lines");
        }
    }
    client.close(event);
}

/// A read of nothing leaves the address.
#[test]
fn a_read_of_nothing_leaves_the_address() {
    let (mut client, id) = Client::with_file("one two\n");
    let addr = client.open(&format!("{}/addr", id.0), ORDWR).unwrap();
    client.write(addr, "#0,#3").unwrap();
    let data = client.open(&format!("{}/xdata", id.0), ORDWR).unwrap();
    client.read_at(data, 0, 0).unwrap();
    assert_eq!(client.read(addr).unwrap(), format!("{:>11} {:>11} ", 0, 3));
}

/// A held start of a character is no reason to delete what is addressed later.
#[test]
fn a_clunk_deletes_nothing() {
    let (mut client, id) = Client::with_file("all of the user's text\n");
    let addr = client.open(&format!("{}/addr", id.0), ORDWR).unwrap();
    let data = client.open(&format!("{}/data", id.0), ORDWR).unwrap();
    put_raw(&mut client, data, b"a\xc3").unwrap();
    client.write(addr, ",").unwrap();
    client.close(data);
    assert!(body_of(&mut client, id).len() > 5);
}

/// `Load` of a damaged dump, and of one that a build before this wrote.
#[test]
fn dumps_that_are_damaged_or_older() {
    let mut client = Client::new(User::new(&[("/d/f", "x\n")]));
    let ctl = client.open("new/ctl", ORDWR).unwrap();
    client.write(ctl, "name /d/made\ndump make é it\ndumpdir /w\nclean").unwrap();
    let id = client.user.session.editor.windows().next().unwrap();
    client.user.run(id, "Dump");
    let path = client.user.disk.files.keys().find(|k| k.contains("dump")).unwrap().clone();
    let good = client.user.disk.read(&path).unwrap();
    let mut random = Random::new(5);
    for n in 0..rounds(20_000, 20) as usize {
        let mut bad = good.clone();
        if n < good.len() {
            bad.truncate(n);
        } else {
            for _ in 0..1 + random.below(3) {
                let at = random.below(bad.len());
                bad[at] = b"0123456789 \nc\xff"[random.below(14)];
            }
        }
        if let Ok(dump) = crate::dump::Dump::parse(&bad) {
            let mut last = 7;
            let _ = dump.build(&mut last, |_, _, _| Ok(vec![]));
        }
    }
    let text = String::from_utf8(good).unwrap();
    let at = text.find("command ").unwrap();
    let end = text.rfind("end").unwrap();
    let old = format!("{}{}", &text[..at], &text[end..]);
    assert!(crate::dump::Dump::parse(old.as_bytes()).is_ok(), "{old}");
}

/// What the three cases of a refusal are without a program: the user is told, and nothing is lost.
#[test]
fn without_a_program_the_user_is_warned() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "mine ");
    client.user.disk.write("/d/f", 0o666, [b"of somebody else, and longer\n", b""]).unwrap();
    client.user.run(id, "Put");
    assert!(client.user.disk.read("/d/f").unwrap().starts_with(b"of somebody"));
    client.user.run(id, "Del");
    assert!(client.user.session.editor.windows().any(|held| held == id));
}

/// A program that asks again for the same text and file has its way, and not when either is new.
#[test]
fn what_a_program_was_refused_is_done_when_asked_again() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "mine ");
    client.ctl(id, "get").unwrap_err();
    client.type_all("");
    client.user.edit(id, "mine too ");
    client.ctl(id, "get").unwrap_err();
    client.user.disk.put("/d/f", 0o644, b"of somebody else\n");
    client.ctl(id, "put").unwrap_err();
    client.user.disk.put("/d/f", 0o644, b"of somebody else again\n");
    client.ctl(id, "put").unwrap_err();
    assert_eq!(client.user.disk.said("/d/f"), "of somebody else again\n");
    client.ctl(id, "put").unwrap();
    assert_eq!(client.user.disk.said("/d/f"), "mine too ");
    client.user.edit(id, "last ");
    client.ctl(id, "get").unwrap_err();
    client.ctl(id, "get").unwrap();
    assert_eq!(client.user.body(id), "mine too ");
    assert_eq!(client.user.errors("/d"), "");
}

/// Nor does a `get` that the program may do and that fails.
#[test]
fn a_get_that_fails_leaves_the_user_a_warning() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "mine ");
    client.ctl(id, "get").unwrap_err();
    client.user.disk.faults = vec![("read /d/f", "no such luck")];
    assert_eq!(client.ctl(id, "get"), Err("no such luck".into()));
    client.user.run(id, "Del");
    assert_eq!(client.user.body(id), "mine ");
}

/// One write can't keep the editor from the user for long, nor make windows without end.
#[test]
fn one_write_does_only_so_much() {
    let (mut client, id) = Client::with_file("New Zerox /d Del\n");
    let event = client.open(&format!("{}/event", id.0), OWRITE).unwrap();
    let result = client.write(event, &"MX0 3\n".repeat(LONG_MAX + 1));
    assert_eq!(result, Err("too many messages in one write".into()));
    assert_eq!(client.user.names().len(), 1 + LONG_MAX);
    assert!(client.ctl(id, &"put\n".repeat(LONG_MAX + 1)).is_err());
    client.ctl(id, &"clean\n".repeat(1000)).unwrap();
    while client.user.names().len() < crate::server::WINDOWS_MAX {
        client.user.session.editor.open(b"", vec![], Side::Right).unwrap();
    }
    for wanted in ["MX0 3", "MX4 9", "ML10 12"] {
        assert_eq!(client.write(event, wanted), Err("too many windows".into()), "{wanted}");
    }
    client.write(event, "MX13 16").unwrap();
    assert!(client.user.session.editor.name(id).is_err());
}

/// When a program closes the events of one window, that of another with the same text goes on.
#[test]
fn events_of_one_window_do_not_end_those_of_another() {
    let (mut client, id) = Client::with_file("");
    let twin = client.user.session.editor.open_twin(id).unwrap();
    let events = [id, twin].map(|id| client.open(&format!("{}/event", id.0), OREAD).unwrap());
    client.close(events[0]);
    client.echo("x", &format!("{}/body", id.0)).unwrap();
    assert!(client.read(events[1]).unwrap().starts_with("EI0 1 0 1 x\n"));
}

/// A window whose command can't start is there after `Load`.
#[test]
fn a_window_stays_when_nothing_can_make_it_again() {
    let mut client = Client::new(User::new(&[]));
    let ctl = client.open("new/ctl", ORDWR).unwrap();
    client.write(ctl, "name /d/made\ndump make it\nclean\n").unwrap();
    let id = client.user.session.editor.windows().next().unwrap();
    client.user.run(id, "Dump");
    for _ in 0..MOST {
        client.user.run(id, "sleep");
    }
    client.started();
    client.user.run(id, "Load");
    assert!(client.started().is_empty());
    assert!(client.user.names().contains(&"/d/made".into()));
}

/// What a program selects while the user sweeps isn't there for a chord to cut.
#[test]
fn a_program_selects_nothing_under_a_button() {
    let (mut client, id) = Client::with_file("one two\n");
    let body = TextId::Body(id);
    client.echo("#4,#7", &format!("{}/addr", id.0)).unwrap();
    client.hold(&[(body, 0, 0), (body, 0, 1), (body, 2, 1)]);
    client.ctl(id, "dot=addr").unwrap();
    client.hold(&[(body, 2, 3), (body, 2, 0)]);
    assert!(client.user.body(id).contains("two"));
}

/// What a button changes on its way comes before what it points at.
#[test]
fn changes_are_told_before_what_comes_after_them() {
    let (mut client, id) = Client::with_file("one ls\n");
    let body = TextId::Body(id);
    let event = client.open(&format!("{}/event", id.0), OREAD).unwrap();
    client.hold(&[(body, 4, 0), (body, 4, 2)]);
    client.user.session.editor.change(body, 0..1, b"").unwrap();
    client.hold(&[(body, 3, 0)]);
    assert!(client.read(event).unwrap().starts_with("MD0 1 0 0 \n"));
}

/// A click in the selection that is written back stands for all of that.
#[test]
fn a_click_that_is_written_back_has_the_selection() {
    let (mut client, id) = Client::with_file("ls -l x\n");
    let event = client.open(&format!("{}/event", id.0), OWRITE).unwrap();
    client.user.session.editor.select(TextId::Body(id), 0..5).unwrap();
    client.write(event, "MX1 1").unwrap();
    assert_eq!(client.started(), ["ls -l"]);
}

/// Who reads the events of a window for messages has the word of lost events as one too.
#[test]
fn the_word_of_lost_events_is_an_event() {
    let (mut client, id) = Client::with_file("");
    client.echo("x", &format!("{}/errors", id.0)).unwrap();
    let errors = client.user.session.editor.windows().max_by_key(|id| id.0).unwrap();
    let event = client.open(&format!("{}/event", errors.0), OREAD).unwrap();
    client.open(&format!("{}/event", id.0), OREAD).unwrap();
    while client.user.session.editor.is_watched(id) {
        client.echo(&"x".repeat(200), &format!("{}/body", id.0)).unwrap();
    }
    assert!(client.read(event).unwrap().contains("doesn't read them"));
}

/// What a program cuts and pastes by events goes from and to all other programs.
#[test]
fn events_cut_and_paste_for_all_programs() {
    let (mut client, id) = Client::with_file("Cut Paste\nword\n");
    client.user.disk.snarf = Some(vec![]);
    client.user.disk.snarf_max = 100;
    let event = client.open(&format!("{}/event", id.0), OWRITE).unwrap();
    client.user.session.editor.select(TextId::Body(id), 10..14).unwrap();
    client.write(event, "MX0 3").unwrap();
    assert_eq!(client.user.disk.snarf.as_deref(), Some(&b"word"[..]));
    client.user.disk.snarf = Some(b"other".to_vec());
    client.write(event, "MX4 9").unwrap();
    assert_eq!(client.user.body(id), "Cut Paste\nother\n");
}
