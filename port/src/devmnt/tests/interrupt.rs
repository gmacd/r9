//! Requests whose process is interrupted.  The bytes of the flush and its reply are
//! those of the manual's flush(5).

use super::*;
use crate::arch::at_next_switch;
use crate::proc::kill_for_test;

/// The Tflush and the Rflush for the request with the tag `tag`.
fn flush_bytes(tag: u8) -> ([u8; 9], [u8; 7]) {
    let [low, high] = (NTAG as u16 + u16::from(tag)).to_le_bytes();
    ([9, 0, 0, 0, 108, low, high, tag, 0], [7, 0, 0, 0, 109, low, high])
}

/// Mark `pid` to die where it stopped, and let it go on.  It must not be left
/// asleep.
fn kill_and_go_on(pid: Pid) {
    kill_for_test(pid);
    assert_ne!(state_of(pid), ProcState::Sleeping, "it sleeps on");
    run(pid);
}

/// Have `f` run when [`A`] next switches out asleep.  One that was woken between
/// going to sleep and the switch goes on after it.
fn at_next_sleep(f: impl FnOnce() + 'static) {
    at_next_switch(|| {
        if state_of(A) == ProcState::Sleeping {
            return f();
        }
        run(A);
        at_next_sleep(f);
    });
}

/// Have `f` run when the reader next finds nothing to read.
fn when_idle(conn: &Chan, f: impl FnOnce() + 'static) {
    server(conn, |server| server.idle.push_back(Box::new(f)));
}

fn stall(conn: &Chan) {
    server(conn, |server| server.stalled = Some(Vec::new()));
}

/// The number of flushes the server was sent.
fn flushes(conn: &Chan) -> usize {
    server(conn, |server| server.sent.iter().filter(|sent| sent[4] == 108).count())
}

/// Fail unless nobody waits in `session`, nobody reads, and every tag of a request is
/// free.
fn assert_idle(session: &Session) {
    assert!(session.waits.iter().chain([&session.tag_wait]).all(|point| !point.is_sleeping()));
    assert!(!session.writing.is_held());
    session.state.with(|state| {
        assert!(!state.reading, "the role was kept");
        assert_eq!(state.flushing, [false; NTAG]);
        let is_over = |slot: &Slot| matches!(slot, Slot::Free);
        assert!(state.slots.iter().all(is_over), "a tag was kept");
    });
}

/// Every operation whose process is interrupted while the server does not answer
/// sends one flush, byte for byte, and fails once that is answered.  The server has
/// done nothing, and is left with no fid.
#[test]
fn an_interrupted_request_is_flushed() {
    let _guard = setup();
    type Op = fn(&Chan, Arc<Chan>, Arc<Chan>) -> Option<&'static str>;
    let ops: [Op; 9] = [
        |root, _, _| walk(root, "f2").err(),
        |root, _, _| name_of(root).err(),
        |_, closed, _| dev::open(closed, OREAD).err(),
        |_, _, open| dev::read(&open, 0, &mut [0; 8]).err(),
        |_, _, open| dev::write(&open, 0, b"lost").err(),
        |root, _, _| dev::create(root, b"new", OWRITE, 0o600).err(),
        |_, closed, _| dev::remove(closed).err(),
        |_, closed, _| {
            let mut buf = [0; 64];
            let n = ninep::Stat::unchanged().encode(&mut buf).expect("a record");
            Mount.wstat(&closed, &buf[..n]).err()
        },
        |root, _, _| root.again(b"again").err(),
    ];
    for op in ops {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        let (closed, opened) = (walk(&root, "f1").unwrap(), open(&root, "f9", ORDWR).unwrap());
        let session = session_of(&root).0;
        let before = server(&conn, |server| server.sent.len());
        stall(&conn);
        when_idle(&conn, || kill_and_go_on(A));
        assert_eq!(op(&root, closed, opened), Some(ERR_INTERRUPTED));
        server(&conn, |server| {
            let [request, flush] = [0, 1].map(|n| &server.sent[before + n]);
            assert_eq!(flush[..], flush_bytes(request[5]).0);
            assert_eq!(server.stalled, Some(Vec::new()));
        });
        assert_eq!(flushes(&conn), 1);
        assert_idle(&session);
        drop((session, root));
        assert_over(conn);
    }
}

/// An interruption at every point of a request, with replies in pieces of any size:
/// the request is not sent, or it is answered or it is not, the next message starts
/// where it should, and another process goes on with the session.
#[test]
fn an_interruption_anywhere_leaves_the_session_whole() {
    let _guard = setup();
    for (is_stalled, piece) in [true, false].into_iter().flat_map(|s| [1, 3, 99].map(|p| (s, p))) {
        for after in (0..).step_by(if cfg!(miri) { 7 } else { 1 }) {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let session = session_of(&root).0;
            server(&conn, |server| server.piece = piece);
            let before = server(&conn, |server| server.sent.len());
            if is_stalled {
                stall(&conn);
                when_idle(&conn, || {});
            }
            let (name, cut) = preempt_after(
                after,
                || kill_and_go_on(A),
                || {
                    if is_stalled { name_of_or_idle(&root) } else { name_of(&root) }
                },
            );
            match name {
                Ok(name) => assert_eq!((name.as_str(), flushes(&conn)), ("n1000", 0)),
                Err(err) => {
                    let is_sent = server(&conn, |server| server.sent.len()) > before;
                    assert_eq!((err, is_stalled || !is_sent), (ERR_INTERRUPTED, true));
                }
            }
            assert_idle(&session);
            server(&conn, Server::resume);
            run(B);
            assert_eq!(name_of(&root), Ok("n1000".into()));
            drop((session, root));
            assert_over(conn);
            if !cut {
                assert!(after > 5, "the request was hardly cut");
                break;
            }
        }
    }
}

/// The name of `chan`, whose server is stalled.  When the test has not interrupted
/// the process by the time it waits, it does then.
fn name_of_or_idle(chan: &Chan) -> crate::Result<String> {
    let conn = Arc::clone(&session_of(chan).0.conn);
    server(&conn, |server| server.idle.clear());
    when_idle(&conn, || kill_and_go_on(A));
    let name = name_of(chan);
    server(&conn, |server| server.idle.clear());
    name
}

/// A process asleep while another reads is interrupted at every point of its wait,
/// its sleep included.  Then it gets the reply to its request, that to the flush, or
/// the end of the session, whichever the reader brings first.
#[test]
fn a_sleeping_waiter_is_interrupted() {
    #[derive(Clone, Copy, PartialEq)]
    enum First {
        Reply,
        Flush,
        End,
    }
    let _guard = setup();
    for first in [First::Reply, First::Flush, First::End] {
        for after in 0.. {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let (session, fid) = session_of(&root);
            server(&conn, |server| server.flushes = Some(Vec::new()));
            stall(&conn);
            let tag = session.send(&T::Stat { fid }, 0).expect("it is sent");
            session.state.with(|state| state.reading = true);
            let (reader, wire) = (Arc::clone(&session), Arc::clone(&conn));
            let brings = move || {
                run(B);
                if first == First::Reply {
                    server(&wire, Server::resume);
                }
                if first == First::End {
                    reader.die();
                } else {
                    if first == First::Flush {
                        let flushes = server(&wire, |server| server.flushes.take()).unwrap();
                        assert_eq!(flushes, [((NTAG + tag) as u16, tag as u16)]);
                        server(&wire, |server| server.answer_flush(flushes[0].0, flushes[0].1));
                        let (_, reply) = flush_bytes(tag as u8);
                        server(&wire, |server| assert_eq!(server.replies, reply));
                    }
                    assert_eq!(reader.read_reply(Wait::Uninterrupted), Ok(()));
                }
                assert_eq!(state_of(A), ProcState::Ready, "the wakeup was lost");
                run(A);
            };
            let interrupted = || {
                kill_and_go_on(A);
                at_next_sleep(brings);
            };
            let (reply, cut) = preempt_after(after, interrupted, || session.receive(tag));
            assert_eq!(flushes(&conn), 1);
            assert!(!session.waits[tag].is_sleeping());
            let flushing = session.state.with(|state| {
                state.reading = false;
                (state.flushing[tag], state.usable_tag() == Some(tag))
            });
            match first {
                First::Reply => {
                    let Ok(R::Stat { stat }) = decode(reply.as_ref().expect("the reply")) else {
                        panic!("a stat")
                    };
                    assert_eq!((stat.name, flushing), ("n1000", (true, false)));
                    run(B);
                    assert_eq!(name_of(&root), Ok("n1000".into()));
                    let flush = server(&conn, |server| server.flushes.take()).unwrap()[0];
                    server(&conn, |server| server.answer_flush(flush.0, flush.1));
                    assert_eq!(session.read_reply(Wait::Uninterrupted), Ok(()));
                }
                First::Flush => {
                    assert_eq!((reply, flushing), (Err(ERR_INTERRUPTED), (false, true)));
                }
                First::End => assert_eq!(reply, Err(ERR_HUNGUP)),
            }
            if first != First::End {
                assert_idle(&session);
                run(B);
                server(&conn, Server::resume);
                assert_eq!(name_of(&root), Ok("n1000".into()));
                drop((session, root));
                assert_over(conn);
            }
            if !cut {
                assert_eq!(after, 3, "the stops ahead of the sleep");
                break;
            }
        }
    }
}

/// A waiter whose reply comes as it is interrupted, before or after, and before it
/// runs again, has its answer and flushes nothing.
#[test]
fn a_reply_that_comes_with_the_interruption_is_taken() {
    let _guard = setup();
    for reply_first in [true, false] {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        let (session, fid) = session_of(&root);
        let tag = session.send(&T::Stat { fid }, 0).expect("it is sent");
        session.state.with(|state| state.reading = true);
        let reader = Arc::clone(&session);
        at_next_switch(move || {
            assert_eq!(state_of(A), ProcState::Sleeping);
            if !reply_first {
                kill_for_test(A);
            }
            assert_eq!(reader.read_reply(Wait::Uninterrupted), Ok(()));
            kill_for_test(A);
            assert_eq!(state_of(A), ProcState::Ready);
            assert!(!reader.waits[tag].is_sleeping());
            run(A);
        });
        assert!(session.receive(tag).is_ok());
        session.state.with(|state| state.reading = false);
        assert_eq!(flushes(&conn), 0);
        assert_idle(&session);
        drop((session, root));
        assert_over(conn);
    }
}

/// What the server did before it saw the flush is not thrown away: a write gives its
/// count and a create its file.
#[test]
fn a_reply_ahead_of_the_flush_is_the_answer() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let file = open(&root, "f9", ORDWR).expect("it opens");
    let session = session_of(&root).0;
    let interrupt_and_answer = || {
        server(&conn, |server| server.flushes = Some(Vec::new()));
        stall(&conn);
        when_idle(&conn, || kill_and_go_on(A));
        let wire = Arc::clone(&conn);
        when_idle(&conn, move || {
            server(&wire, |server| {
                server.resume();
                for (tag, oldtag) in server.flushes.take().expect("a flush") {
                    server.answer_flush(tag, oldtag);
                }
            });
        });
    };
    interrupt_and_answer();
    assert_eq!(dev::write(&file, 0, b"done"), Ok(4));
    assert_eq!(flushes(&conn), 1);
    drop((session, file, root));
    run(B);
    assert_over(conn);

    fresh();
    let conn = connection();
    let root = mount(&conn);
    let new = walk(&root, "d1").expect("it walks");
    let session = session_of(&root).0;
    let made = Mounted::of(&new).expect("mounted");
    server(&conn, |server| server.flushes = Some(Vec::new()));
    stall(&conn);
    when_idle(&conn, || kill_and_go_on(A));
    let wire = Arc::clone(&conn);
    when_idle(&conn, move || server(&wire, Server::resume));
    let request = T::Create { fid: made.file.fid, name: "x", perm: 0o600, mode: 1 };
    let path = made.session.request(&request, 0, |reply| match reply {
        R::Create { qid, .. } => Some(qid.path),
        _ => None,
    });
    assert_eq!(path, Ok(100));
    drop((made, new));
    let flush = server(&conn, |server| server.flushes.take()).expect("a flush")[0];
    server(&conn, |server| server.answer_flush(flush.0, flush.1));
    run(B);
    assert_eq!(name_of(&root), Ok("n1000".into()));
    assert_idle(&session);
    drop((session, root));
    assert_over(conn);
}

/// A process that is killed again while it waits for the reply to its flush sends no
/// second one and waits on, and the end of the connection ends that.
#[test]
fn a_flush_is_sent_once_and_ends_with_the_session() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    server(&conn, |server| server.flushes = Some(Vec::new()));
    stall(&conn);
    for _ in 0..3 {
        when_idle(&conn, || kill_and_go_on(A));
    }
    let wire = Arc::clone(&conn);
    when_idle(&conn, move || server_hangs_up(&wire));
    assert_eq!(name_of(&root), Err(ERR_HUNGUP));
    assert_eq!((flushes(&conn), server(&conn, |server| server.idle.len())), (1, 0));
    drop(root);
    assert_eq!(sessions(), 0);
}

/// A server that answers a flush with an error, or one that was not sent, ends the
/// session.
#[test]
fn a_bad_answer_to_a_flush_ends_the_session() {
    let _guard = setup();
    for is_error in [true, false] {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        server(&conn, |server| server.flushes = Some(Vec::new()));
        stall(&conn);
        when_idle(&conn, || kill_and_go_on(A));
        let wire = Arc::clone(&conn);
        when_idle(&conn, move || {
            server(&wire, |server| {
                let tag = server.flushes.take().expect("a flush")[0].0;
                let bad = if is_error {
                    encoded(tag, &R::Error { name: "no" })
                } else {
                    encoded(tag + 1, &R::Flush)
                };
                server.reply(&bad);
            });
        });
        assert_eq!(name_of(&root), Err(ERR_HUNGUP));
        assert!(server(&conn, |server| server.hung_up));
        drop(root);
        assert_eq!(sessions(), 0);
    }
}

/// A process interrupted before its request is sent, while it waits for a tag or for
/// room in the pipe, sends nothing, and leaves its tag.
#[test]
fn a_request_that_was_not_sent_is_not_flushed() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    server(&conn, |server| server.is_jammed = true);
    let sent = server(&conn, |server| server.sent.len());
    when_idle(&conn, || kill_and_go_on(A));
    assert_eq!(name_of(&root), Err(ERR_INTERRUPTED));
    assert_eq!(server(&conn, |server| server.sent.len()), sent);
    assert_idle(&session);

    server(&conn, |server| server.is_jammed = false);
    run(B);
    stall(&conn);
    let stat = T::Stat { fid };
    let tags = [(); NTAG].map(|_| session.send(&stat, 0).expect("it is sent"));
    for is_reader in [true, false] {
        run(A);
        session.state.with(|state| state.reading = !is_reader);
        assert_eq!(session.call(&stat, 0), Err(ERR_INTERRUPTED));
        assert!(!session.writing.is_held() && !session.tag_wait.is_sleeping());
        assert_eq!(session.state.with(|state| state.reading), !is_reader);
    }
    session.state.with(|state| state.reading = false);
    server(&conn, Server::resume);
    run(B);
    assert!(tags.into_iter().all(|tag| session.receive(tag).is_ok()));
    assert_eq!((flushes(&conn), server(&conn, |server| server.sent.len())), (0, sent + NTAG));
    assert_idle(&session);
    drop((session, root));
    assert_over(conn);
}

/// With every tag taken, one whose request is flushed goes to the process that waits
/// for it, once the flush is answered and not before.  That process is unwound where
/// it waits, in its turn, so no other asks for a tag after it.
#[test]
fn a_flushed_tag_goes_to_who_waits_for_one() {
    let _guard = setup();
    for is_answered in [true, false] {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        let (session, fid) = session_of(&root);
        stall(&conn);
        server(&conn, |server| server.flushes = Some(Vec::new()));
        let stat = T::Stat { fid };
        let tags = [(); NTAG].map(|_| session.send(&stat, 0).expect("it is sent"));
        let (shared, wire) = (Arc::clone(&session), Arc::clone(&conn));
        when_idle(&conn, || kill_and_go_on(A));
        when_idle(&conn, move || {
            assert!(as_process(B, A, || shared.call(&T::Stat { fid }, 0)).is_none());
            server(&wire, |server| {
                if is_answered {
                    server.resume();
                }
                let (tag, oldtag) = server.flushes.take().expect("a flush")[0];
                server.answer_flush(tag, oldtag);
            });
        });
        assert_eq!(session.receive(tags[0]).is_ok(), is_answered);
        assert_eq!(state_of(B), ProcState::Ready, "the free tag was not told");
        run(C);
        server(&conn, Server::resume);
        assert!(tags[1..].iter().all(|&tag| session.receive(tag).is_ok()));
        if is_answered {
            assert_ne!(session.state.with(|state| state.usable_tag()), Some(0));
            assert_eq!(session.read_reply(Wait::Uninterrupted), Ok(()));
        }
        assert_eq!(session.state.with(|state| state.usable_tag()), Some(0));
        drop((session, root));
        assert_eq!(server(&conn, |server| server.faults.clone()), Vec::<String>::new());
    }
}

/// A mount interrupted while the server says nothing fails, and the connection, which
/// is of no more use, is hung up.
#[test]
fn an_interrupted_mount_ends_the_session() {
    let _guard = setup();
    let conn = connection();
    stall(&conn);
    when_idle(&conn, || kill_and_go_on(A));
    assert_eq!(attach(&conn, "").err(), Some(ERR_INTERRUPTED));
    assert!(server(&conn, |server| server.hung_up));
    assert_eq!((sessions(), flushes(&conn)), (0, 0));

    fresh();
    let conn = connection();
    let root = mount(&conn);
    stall(&conn);
    when_idle(&conn, || kill_and_go_on(A));
    assert_eq!(attach(&conn, "d1").err(), Some(ERR_INTERRUPTED));
    assert_eq!(flushes(&conn), 1);
    server(&conn, Server::resume);
    run(B);
    assert_eq!(name_of(&root), Ok("n1000".into()));
    drop(root);
    assert_over(conn);
}

/// An interruption is not taken for a missing file: the member of a union that did not
/// answer is not passed over for the next, in a walk, an open or a read of the union,
/// and a create is not tried again as an open.
#[test]
fn an_interrupted_member_is_not_passed_over() {
    use crate::namespace::{boot, create, lookup};
    use crate::syscall::{MAFTER, MCREATE, MREPL};
    let _guard = setup();
    for (op, name) in ["walk", "open", "read", "create"].into_iter().enumerate() {
        fresh();
        let (first, second) = (connection(), connection());
        let ns = boot().expect("a name space");
        let old = lookup(&ns, b"/bin", false).expect("it walks");
        ns.bind(&mount(&first), &old, MREPL | MCREATE).expect("it binds");
        ns.bind(&mount(&second), &old, MAFTER).expect("it binds");
        let union = lookup(&ns, b"/bin", true).expect("it walks");
        let read = (name == "read").then(|| dev::open(Arc::clone(&union), OREAD).unwrap());
        let before = server(&second, |server| server.sent.len());
        stall(&first);
        when_idle(&first, || kill_and_go_on(A));
        let failed = match op {
            0 => lookup(&ns, b"/bin/f1", true).err(),
            1 => dev::open(Arc::clone(&union), OREAD).err(),
            2 => read.as_ref().unwrap().read_next(&mut [0; 1024]).err(),
            _ => {
                let conn = Arc::clone(&first);
                server(&first, |server| server.idle.clear());
                answer_with(&first, |t| matches!(t, T::Create { .. }), |_| Vec::new());
                server(&first, Server::resume);
                when_idle(&first, || kill_and_go_on(A));
                let made = create(&ns, b"/bin/new", OWRITE, 0o600).err();
                let last = server(&conn, |server| server.requests());
                let last = last.iter().rev().find(|sent| !sent.contains("Clunk"));
                assert!(last.is_some_and(|sent| sent.contains("Flush")), "it went on");
                made
            }
        };
        assert_eq!(failed, Some(ERR_INTERRUPTED), "{name}");
        let after = server(&second, |server| server.requests().split_off(before));
        let is_clunk = |sent: &String| sent.contains("Clunk");
        assert!(name == "create" || after.iter().all(is_clunk), "{name}: {after:?}");
        assert_eq!(flushes(&first), 1, "{name}");
        drop((read, union, old, ns));
        assert_eq!(sessions(), 0);
    }
}

/// A reader that is interrupted after the first byte of a message, wherever in it,
/// reads the rest, and so has its answer.
#[test]
fn a_message_that_has_begun_is_read_to_its_end() {
    let _guard = setup();
    for begun in (1..).step_by(if cfg!(miri) { 4 } else { 1 }) {
        fresh();
        let conn = connection();
        let root = mount(&conn);
        let session = session_of(&root).0;
        stall(&conn);
        let rest = std::rc::Rc::new(std::cell::RefCell::new(VecDeque::new()));
        let (wire, held) = (Arc::clone(&conn), std::rc::Rc::clone(&rest));
        when_idle(&conn, move || {
            server(&wire, |server| {
                server.resume();
                let at = begun.min(server.replies.len());
                *held.borrow_mut() = server.replies.split_off(at);
            })
        });
        when_idle(&conn, || kill_for_test(A));
        let (wire, held) = (Arc::clone(&conn), std::rc::Rc::clone(&rest));
        when_idle(&conn, move || {
            server(&wire, |server| server.replies.append(&mut held.borrow_mut()))
        });
        assert_eq!(name_of(&root), Ok("n1000".into()), "after {begun} bytes");
        assert_eq!(flushes(&conn), 0);
        assert_idle(&session);
        let is_whole = server(&conn, |server| std::mem::take(&mut server.idle).len()) == 2;
        drop((session, root));
        assert_over(conn);
        if is_whole {
            assert!(begun > HEADER, "the reply was hardly cut");
            return;
        }
    }
}

/// A reader that is interrupted gives the role up and wakes those who wait, also when
/// it read for want of a tag and leaves nothing behind to be answered.
#[test]
fn an_interrupted_reader_hands_the_role_on() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    stall(&conn);
    let stat = T::Stat { fid };
    let tags = [(); NTAG].map(|_| session.send(&stat, 0).expect("it is sent"));
    let shared = Arc::clone(&session);
    when_idle(&conn, move || {
        assert!(as_process(B, A, || shared.receive(tags[0])).is_none());
        assert_eq!(state_of(B), ProcState::Sleeping);
        kill_and_go_on(A);
    });
    assert_eq!(session.call(&stat, 0), Err(ERR_INTERRUPTED));
    assert_eq!(state_of(B), ProcState::Ready, "nobody was told of the role");
    assert!(!session.state.with(|state| state.reading));
    server(&conn, Server::resume);
    run(B);
    assert!(tags.into_iter().all(|tag| session.receive(tag).is_ok()));
    assert_idle(&session);
    drop((session, root));
    assert_over(conn);
}

/// With one tag free, a process takes it and waits for room in the pipe, and another
/// asks for a tag.  When the first is killed the other has its turn, and the tag,
/// though no message comes.
#[test]
fn a_tag_that_was_not_used_is_not_missed() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    stall(&conn);
    let stat = T::Stat { fid };
    let tags = [(); NTAG - 1].map(|_| session.send(&stat, 0).expect("it is sent"));
    server(&conn, |server| server.is_jammed = true);
    let shared = Arc::clone(&session);
    when_idle(&conn, move || {
        let sent = as_process(B, A, || shared.send(&T::Stat { fid }, 0));
        assert!(sent.is_none() && state_of(B) == ProcState::Sleeping);
        kill_and_go_on(A);
    });
    assert_eq!(session.send(&stat, 0), Err(ERR_INTERRUPTED));
    assert_eq!(state_of(B), ProcState::Ready, "the other was not told");
    assert!(!session.state.with(|state| state.reading), "the other reads for a tag that is free");
    session.writing.unwind_waiter(B);
    server(&conn, |server| server.is_jammed = false);
    run(B);
    let last = session.send(&stat, 0).expect("it is sent");
    server(&conn, Server::resume);
    assert!(tags.into_iter().chain([last]).all(|tag| session.receive(tag).is_ok()));
    assert_idle(&session);
    drop((session, root));
    assert_over(conn);
}

/// A tag whose request was answered before its flush is free when the flush is
/// answered, which the process that waits for one is told, though another reads on.
#[test]
fn the_reply_to_a_flush_tells_of_the_tag() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    let stat = T::Stat { fid };
    stall(&conn);
    server(&conn, |server| server.flushes = Some(Vec::new()));
    let first = session.send(&stat, 0).expect("it is sent");
    when_idle(&conn, || kill_and_go_on(A));
    let wire = Arc::clone(&conn);
    when_idle(&conn, move || server(&wire, Server::resume));
    assert!(session.receive(first).is_ok());
    run(C);
    stall(&conn);
    let tags = [(); NTAG - 1].map(|_| session.send(&stat, 0).expect("it is sent"));
    let (shared, wire) = (Arc::clone(&session), Arc::clone(&conn));
    when_idle(&conn, move || {
        assert!(as_process(B, C, || shared.send(&T::Stat { fid }, 0)).is_none());
        assert!(shared.tag_wait.is_sleeping());
        let (tag, oldtag) = server(&wire, |server| server.flushes.take()).expect("a flush")[0];
        server(&wire, |server| server.answer_flush(tag, oldtag));
    });
    let wire = Arc::clone(&conn);
    when_idle(&conn, move || {
        assert_eq!(state_of(B), ProcState::Ready, "the free tag was not told");
        server(&wire, Server::resume);
    });
    assert!(tags.into_iter().all(|tag| session.receive(tag).is_ok()));
    assert_eq!(session.state.with(|state| state.usable_tag()), Some(first));
    drop((session, root));
    assert_eq!(server(&conn, |server| server.faults.clone()), Vec::<String>::new());
}

/// A create that fails looks for the file again, and an interruption of that is what
/// the call fails with, as one of any request before is.
#[test]
fn an_interrupted_second_walk_fails_the_create() {
    use crate::namespace::{boot, create, lookup};
    use crate::syscall::{MCREATE, MREPL};
    let _guard = setup();
    let mut was_second = false;
    for n in 0.. {
        fresh();
        let conn = connection();
        let ns = boot().expect("a name space");
        let old = lookup(&ns, b"/bin", false).expect("it walks");
        ns.bind(&mount(&conn), &old, MREPL | MCREATE).expect("it binds");
        let is_create = |t: &T| matches!(t, T::Create { .. });
        answer_with(&conn, is_create, |tag| encoded(tag, &R::Error { name: "it is there" }));
        let before = server(&conn, |server| server.sent.len());
        kill_in_request(&conn, n, A);
        let err = create(&ns, b"/bin/new", OWRITE, 0o600).err();
        let was_killed = has_killed(&conn);
        assert_eq!(err == Some(ERR_INTERRUPTED), was_killed, "{err:?} in request {n}");
        let sent = server(&conn, |server| server.sent[before..].to_vec());
        let create = sent.iter().position(|sent| sent[4] == 114);
        let walks_again = create.is_some_and(|at| sent[at..].iter().any(|sent| sent[4] == 110));
        was_second |= was_killed && walks_again;
        drop((old, ns));
        if !was_killed {
            break;
        }
    }
    assert!(was_second, "the second walk was not interrupted");
}

/// With every tag taken and no room in the pipe, a process that waits for a tag holds
/// `writing`.  The clunk of a file goes past it, and so does the flush of a process that is
/// killed, which frees the tag.
#[test]
fn a_flush_and_a_clunk_go_past_who_waits_for_a_tag() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (session, fid) = session_of(&root);
    let file = walk(&root, "f1").expect("it walks");
    stall(&conn);
    let stat = T::Stat { fid };
    let tags = [(); NTAG].map(|_| session.send(&stat, 0).expect("it is sent"));
    server(&conn, |server| server.is_jammed = true);
    let (shared, wire) = (Arc::clone(&session), Arc::clone(&conn));
    when_idle(&conn, move || {
        assert!(as_process(B, A, || shared.send(&T::Stat { fid }, 0)).is_none());
        assert!(shared.writing.is_held() && shared.tag_wait.is_sleeping());
        drop(file);
        assert_eq!((clunks(&wire), server(&wire, |server| server.live())), (1, 1));
        kill_and_go_on(A);
    });
    assert_eq!(session.receive(tags[0]), Err(ERR_INTERRUPTED));
    assert_eq!(flushes(&conn), 1);
    assert_eq!(state_of(B), ProcState::Ready, "the free tag was not told");
    run(C);
    session.writing.release_for_test();
    server(&conn, |server| server.is_jammed = false);
    server(&conn, Server::resume);
    assert!(tags[1..].iter().all(|&tag| session.receive(tag).is_ok()));
    assert_idle(&session);
    drop((session, root));
    assert_over(conn);
}

/// Have [`A`] do `op`, which needs `lock`, while another holds it, and kill it at
/// every stop: it fails and leaves the lock alone, and then [`B`] can do `op`.
fn is_interrupted_in_the_queue<T>(
    name: &str,
    lock: &QLock<T>,
    op: impl Fn() -> Option<&'static str>,
) {
    for after in 0.. {
        fresh();
        lock.hold_for_test();
        let (failed, cut) = preempt_after(after, || kill_and_go_on(A), &op);
        assert_eq!(failed, Some(ERR_INTERRUPTED), "{name}");
        assert!(lock.is_held(), "{name}");
        lock.release_for_test();
        run(B);
        assert_eq!(op(), None, "{name}");
        if !cut {
            assert!(after > 0, "{name}");
            return;
        }
    }
}

/// Each lock that is held over a wait for the server lets a killed waiter go.
#[test]
fn a_wait_for_a_turn_is_interrupted() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let (dir, file) = (open(&root, "d1", OREAD).unwrap(), open(&root, "f9", OREAD).unwrap());
    let session = session_of(&root).0;
    let listed = Mounted::of(&dir).expect("mounted").file;
    is_interrupted_in_the_queue("starting", &session.starting, || Session::on(&conn).err());
    is_interrupted_in_the_queue("writing", &session.writing, || name_of(&root).err());
    is_interrupted_in_the_queue("listing", &listed.listing, || {
        dev::read(&dir, 0, &mut [0; 1024]).err()
    });
    is_interrupted_in_the_queue("reading", file.turns(), || file.read_next(&mut [0; 8]).err());
    assert_idle(&session);
    drop((session, listed, dir, file, root));
    assert_over(conn);
}

/// The last close of a directory does not wait for who reads its records.
#[test]
fn a_clunk_does_not_wait_for_a_listing() {
    let _guard = setup();
    let conn = connection();
    let root = mount(&conn);
    let dir = open(&root, "d1", OREAD).expect("it opens");
    let file = Mounted::of(&dir).expect("mounted").file;
    file.listing.hold_for_test();
    as_process(B, A, move || drop(dir)).expect("a clunk does not sleep");
    assert_eq!(server(&conn, |server| server.live()), 1);
    run(A);
    drop((file, root));
    assert_over(conn);
}

/// A process that is killed while it waits for its turn to read, at every stop, and gets
/// the turn all the same, before or after the kill, sends nothing.
#[test]
fn a_dying_process_sends_nothing() {
    let _guard = setup();
    for (is_dir, kill_first) in [(false, false), (false, true), (true, false), (true, true)] {
        for after in 0.. {
            fresh();
            let conn = connection();
            let root = mount(&conn);
            let chan = open(&root, if is_dir { "d1" } else { "f9" }, OREAD).expect("it opens");
            let sent = server(&conn, |server| server.sent.len());
            chan.turns().hold_for_test();
            let shared = Arc::clone(&chan);
            let other = move || {
                if kill_first {
                    kill_for_test(A);
                }
                shared.turns().release_for_test();
                kill_and_go_on(A);
                at_next_switch(|| run(A));
            };
            let read = || chan.read_next(&mut [0; 1024]);
            let (read, cut) = preempt_after(after, other, read);
            assert_eq!(read, Err(ERR_INTERRUPTED));
            assert_eq!(server(&conn, |server| server.sent.len()), sent, "it sent a request");
            assert!(!chan.turns().is_held());
            run(B);
            drop((chan, root));
            assert_over(conn);
            if !cut {
                assert!(after > 0);
                break;
            }
        }
    }
}
