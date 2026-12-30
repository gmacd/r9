//! What a program was refused, and what the user was told, in any order.

use super::*;

const THEIRS: &[u8] = b"of somebody else, and longer\n";

fn changed(client: &mut Client, id: WindowId) {
    client.user.edit(id, "mine ");
    client.user.disk.write("/d/f", 0o666, [THEIRS, b""]).unwrap();
}

/// Have nothing be written from now on.
fn no_room(client: &mut Client) {
    let at = client.user.disk.steps;
    client.user.disk.trouble = Some(Trouble { at, is_lasting: true, why: "file system full" });
}

fn theirs(client: &mut Client) -> bool {
    client.user.disk.read("/d/f").unwrap() == THEIRS
}

/// A program's second `put` fails for want of room: the user is still to be warned.
#[test]
fn a_second_put_that_fails_leaves_the_user_a_warning() {
    let (mut client, id) = Client::with_file("text\n");
    changed(&mut client, id);
    client.ctl(id, "put").unwrap_err();
    no_room(&mut client);
    let second = client.ctl(id, "put");
    client.user.disk.trouble = None;
    assert!(second.is_err(), "the fault did nothing");
    assert!(theirs(&mut client));
    let said = client.user.errors("/d");
    client.user.run(id, "Put");
    assert!(theirs(&mut client) || !said.is_empty(), "written over, and nothing said");
}

/// The user was told and leaves it; a program's first `put` is to be refused as documented.
#[test]
fn a_program_is_refused_though_the_user_was_told() {
    let (mut client, id) = Client::with_file("text\n");
    changed(&mut client, id);
    client.user.run(id, "Put");
    assert!(client.user.errors("/d").contains("Put again"));
    let first = client.ctl(id, "put");
    assert!(first.is_err() && theirs(&mut client), "{first:?}");
}

/// `get` was refused, and `del` asks for the first time.
#[test]
fn another_message_is_refused_for_itself() {
    let (mut client, id) = Client::with_file("text\n");
    client.user.edit(id, "typed ");
    client.ctl(id, "get").unwrap_err();
    client.ctl(id, "del").unwrap_err();
}

/// Every order of these, of a program and the user, against a model of who was told what.
#[test]
fn no_order_loses_text_without_a_word() {
    for seed in 0..rounds(3000, 1) {
        let mut random = Random::new(seed);
        let (mut client, id) = Client::with_file("text\n");
        let twin =
            (random.below(3) == 0).then(|| client.user.session.editor.open_twin(id).unwrap());
        let mut log = vec![];
        let mut told: Option<Vec<u8>> = None;
        let mut mine = 0;
        for _ in 0..14 {
            let body = |client: &mut Client| client.user.body(id).into_bytes();
            let step = random.below(13);
            log.push(step);
            let is_unsaved = client.user.is_unsaved(id);
            let before = body(&mut client);
            let mut is_user_loss = false;
            match step {
                0 => {
                    mine += 1;
                    client.user.edit(id, &std::format!("user {mine}\n"));
                }
                1 => drop(client.ctl(id, "del")),
                2 => drop(client.ctl(id, "get")),
                3 => drop(client.ctl(id, "put")),
                4 => drop(client.ctl(id, "dirty")),
                5 => drop(client.ctl(id, "name /d/g")),
                6 => drop(client.ctl(id, "name /d/f")),
                7 => {
                    client.user.run(id, "Undo");
                }
                8 => {
                    client.user.run(id, "Redo");
                }
                9 => {
                    no_room(&mut client);
                    drop(client.ctl(id, "put"));
                    client.user.disk.trouble = None;
                }
                10 => {
                    client.user.disk.faults =
                        vec![("read /d/f", "no such luck"), ("read /d/g", "no such luck")];
                    drop(client.ctl(id, "get"));
                    drop(client.ctl(id, "get"));
                    client.user.disk.faults.clear();
                }
                11 => {
                    client.user.run(id, "Get");
                    is_user_loss = true;
                }
                _ => {
                    client.user.run(id, "Del");
                    is_user_loss = true;
                }
            }
            let is_there = client.user.session.editor.windows().any(|held| held == id);
            if is_user_loss {
                let is_lost = is_unsaved
                    && (if is_there { !client.user.is_unsaved(id) } else { twin.is_none() });
                let said = client.user.errors("/d");
                if is_lost {
                    assert_eq!(told.as_ref(), Some(&before), "seed {seed} {log:?} {said}");
                } else if said.contains("not saved") {
                    told = Some(before);
                }
            } else {
                let _ = client.user.errors("/d");
            }
            if !is_there {
                break;
            }
        }
    }
}

/// One event with many names makes only so many windows.
#[test]
fn one_event_makes_only_so_many_windows() {
    let names: String = (0..200).map(|n| std::format!(" n{n}")).collect();
    let line = std::format!("New{names}");
    let (mut client, id) = Client::with_file(&line);
    for _ in 0..990 {
        client.user.session.editor.open(b"", vec![], Side::Right).unwrap();
    }
    let _ = client.echo(&std::format!("MX0 {}\n", line.len()), &std::format!("{}/event", id.0));
    let count = client.user.session.editor.windows().count();
    assert!(count <= crate::server::WINDOWS_MAX, "{count} windows");
}

/// Every order of these about the file: what somebody else wrote goes only when the user, or the
/// program that writes, was told of just that before.
#[test]
fn no_order_writes_over_a_file_without_a_word() {
    let mut worst: Vec<(usize, u64, Vec<&str>)> = vec![];
    for seed in 0..rounds(5000, 1) {
        let mut random = Random::new(seed);
        let (mut client, id) = Client::with_file("text\n");
        let mut log = vec![];
        let (mut others, mut user_told) = (0, 0);
        for _ in 0..12 {
            let is_theirs = |client: &Client| client.user.disk.said("/d/f").starts_with("other");
            let before = is_theirs(&client);
            match random.below(8) {
                0 | 1 => {
                    others += 1;
                    let text = std::format!("other {others}\n");
                    client.user.disk.put("/d/f", 0o644, text.as_bytes());
                    log.push("other");
                }
                2 => {
                    client.ctl(id, "put").ok();
                    log.push("ctl put");
                }
                3 | 4 => {
                    no_room(&mut client);
                    client.ctl(id, "put").ok();
                    client.user.disk.trouble = None;
                    log.push("ctl put, full");
                }
                5 => {
                    client.user.edit(id, &std::format!("mine {}\n", log.len()));
                    log.push("edit");
                }
                6 => {
                    client.ctl(id, "name /d/g\nname /d/f").unwrap();
                    log.push("name");
                }
                _ => {
                    client.user.run(id, "Put");
                    log.push("Put");
                    let is_lost = before && !is_theirs(&client);
                    if is_lost && user_told != others {
                        worst.push((log.len(), seed, log.clone()));
                        break;
                    }
                    if client.user.errors("/d").contains("Put again") {
                        user_told = others;
                    }
                }
            }
            let _ = client.user.errors("/d");
        }
    }
    worst.sort();
    assert!(worst.is_empty(), "{} orders, as {:?}", worst.len(), worst[0]);
}
