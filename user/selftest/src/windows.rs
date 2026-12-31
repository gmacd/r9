//! The checks of the window system: programs that know only a screen, in windows on top
//! of each other, what the real screen has then, who gets the mouse and the keys, and text.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::screen::{Flipped, PIXEL_LEN, Pixels, RESIZED, Screen, open_window};
use libr9::{Dir, Error, File, Forked, ORDWR, OREAD};
use ninep::msg::{Qids, R, T};
use ninep::{QTDIR, Qid};

use super::harness::{capture, expect, read_file, try_read_file, try_write_file, write_file};
use super::interrupt::wait_asleep;
use super::menus;

pub const BACKGROUND: u32 = 0xff30_4050;
const CURRENT_FRAME: u32 = 0xff40_80d0;
const FRAME: u32 = 0xff70_7880;
pub const WHITE: u32 = 0xffff_ffff;
pub const BLACK: u32 = 0xff00_0000;
/// What is behind text that is selected.
const SELECTED: u32 = 0xff30_5888;
const RED: u32 = 0xffff_0000;
const GREEN: u32 = 0xff00_ff00;
const BLUE: u32 = 0xff00_00ff;
const GREY: u32 = 0xff40_4040;

/// How long a change may take to be on the screen, on a machine that is busy.
const PATIENCE_MS: i64 = 20_000;

/// A child that has a window of its own, with a picture in it.
struct Holder {
    /// Takes a byte to have the child end, and its window with it.
    go: File,
    /// Says that the program that draws has ended well, or runs.
    done: File,
}

/// A child with a window of its own, in which it reads a file like `/dev/kbd`.
struct Listener {
    pid: u64,
    /// Has all that the child read, after a line that says that it reads.
    said: File,
}

/// The number of processes of the window system.
pub const PROCESSES: usize = 6;

/// More frames than `fbflip` gets to while a check looks at them.
const ENDLESS: &str = "100000000";

/// Run every check, on a machine with the screen `screen`.
///
/// The checks of name spaces have left something else on `/srv`.
pub fn check(screen: &Screen) {
    let posts = libr9::path_bind("#s", "/srv", libr9::MREPL | libr9::MCREATE);
    expect(posts.is_ok(), "no /srv");
    let segments = names("#g");
    let silent = super::users::squat("/srv/wsys");
    start("wsys: /srv/wsys was made by ann: removed\n");
    drop(silent);
    let stripes = hold("-r 20 60 200 120 -l stripes", "/boot/bin/screentest", &[], false);
    let bar = hold("-r 340 60 200 100 -l bar", "/boot/bin/fbflip", &[ENDLESS], false);
    let copied = hold("-r 340 220 100 60 -l copied", "/boot/bin/fbflip", &[ENDLESS], true);
    for holder in [&stripes, &bar, &copied] {
        expect(holder.done.read(&mut [0; 8]) == Ok(2), "a program in a window failed");
    }
    let text = hold("-r 120 130 200 100 -l text", "/boot/bin/fbtext", &[], false);
    expect(text.done.read(&mut [0; 8]) == Ok(2), "text in a window failed");
    let place = ["-w", "-r", "10", "300", "200", "100", "/boot/bin/fbflip", "5"];
    let ran = capture("/boot/bin/window", &place, b"");
    expect(ran.status.is_empty() && ran.output.starts_with("fbflip: 5 frames"), "window");

    let middle = (screen.width / 2, screen.height / 2);
    let screen = Shown { screen: *screen };
    screen.expect_all(&[
        (5, 5, BACKGROUND),
        (300, 50, BACKGROUND),
        (20, 60, WHITE),
        (30, 70, RED),
        (50, 70, GREEN),
        (19, 100, FRAME),
        (122, 132, BLACK),
        (119, 150, CURRENT_FRAME),
        (321, 200, CURRENT_FRAME),
        (345, 70, GREY),
        (345, 159, GREY),
        (341, 221, GREY),
        (338, 221, FRAME),
        (100, 350, BACKGROUND),
        (middle.0, middle.1, BLACK),
        (middle.0 + 1, middle.1 + 1, WHITE),
    ]);

    let server = File::open("/srv/wsys", ORDWR);
    let mounted = server.and_then(|s| libr9::path_mount(&s, "/mnt", libr9::MREPL, None));
    expect(mounted.is_ok(), "no mount of /srv/wsys");
    let numbered = |label: &str| {
        let is_it = |number: &u32| read_file(&format!("/mnt/{number}/label")) == label.as_bytes();
        (1..=3).find(is_it).map(|number| format!("/mnt/{number}/wctl"))
    };
    let Some(wctl) = numbered("stripes\n") else {
        libr9::exits("selftest: no window has the label")
    };
    write_file(&wctl, b"move 60 60");
    write_file(&wctl, b"top");
    expect(read_file(&wctl) == b"60 60 200 120 visible\n", "wctl");
    write_file(&wctl, b"current");
    expect(read_file(&wctl) == b"60 60 200 120 visible current\n", "wctl of the current one");
    screen.expect_all(&[
        (30, 70, BACKGROUND),
        (70, 70, RED),
        (59, 100, CURRENT_FRAME),
        (122, 132, BLUE),
        (321, 200, FRAME),
    ]);
    let dir = wctl.trim_end_matches("wctl");
    let files = ["mouse", "kbd", "cons", "label"].map(|name| format!("{dir}{name}"));
    let kinds = capture("/boot/bin/file", &files.each_ref().map(String::as_str), b"").output;
    let kinds: Vec<&str> = kinds
        .lines()
        .filter_map(|line| line.split_once(": "))
        .map(|(_, kind)| kind.trim())
        .collect();
    expect(kinds == ["device", "device", "device", "ASCII text"], "file reads from a window");
    let label = &files[3];
    let is_kept = File::open(label, ORDWR).and_then(|file| file.write(b"")).is_ok();
    expect(is_kept && read_file(label) == b"stripes\n", "a piece of no bytes was sent");
    let script = format!("/boot/bin/echo -n >{label}");
    capture("/boot/bin/rc", &["-c", &script], b"").expect_ok("");
    expect(read_file(label) == b"\n", "echo -n took no label away");
    write_file(&wctl, b"delete");
    screen.expect_all(&[(70, 70, BACKGROUND), (122, 132, BLACK)]);

    for Holder { go, done } in [stripes, bar, copied, text] {
        expect(go.write(b"x").is_ok(), "a holder ended");
        expect(done.read(&mut [0; 8]) == Ok(0), "a holder goes on");
        expect(libr9::wait().is_ok_and(|ended| ended.status.is_empty()), "a holder failed");
    }
    screen.expect_all(&[(122, 132, BACKGROUND), (345, 70, BACKGROUND)]);
    expect(libr9::path_unmount(None, "/mnt").is_ok(), "no unmount");
    check_deleted();
    expect(wait_quietly(|| names("#g") == segments), "a window's segment stays");
    check_input();
    check_text(&screen);
    check_selected(&screen);
    check_resize(&screen);
    check_text_resized(&screen);
    check_flood(&screen);
    check_note_groups();
    check_interrupt();
    check_burst();
    check_hangup();
    check_no_output();
    check_start();
    stop(0);
    capture("/boot/bin/wsys", &[], b"").expect_ok("");
    let again = capture("/boot/bin/wsys", &[], b"");
    expect(!again.status.is_empty() && processes().len() == PROCESSES, "a second wsys");
    stop(1);
    let kbd = File::open("/dev/kbd", OREAD);
    let without = capture("/boot/bin/wsys", &[], b"");
    without.expect_error("", "wsys: /dev/kbd: file is in use\n", "");
    expect(processes().len() == PROCESSES - 1, "wsys without a keyboard");
    drop(kbd);
    stop(1);
    menus::check(&screen);
    check_both_killed();
    expect(libr9::path_remove("/srv/wsys").is_ok(), "/srv/wsys stays");
    libr9::println!("windows: ok");
}

/// Start the window system from a note group that then gets a note, as from a ^C, which
/// must not end it.  The sender does not get it.
fn start(errors: &str) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOTEG) {
        Ok(Forked::Child) => {
            capture("/boot/bin/wsys", &[], b"").expect_error("", errors, "");
            let pid = libr9::own_pid().unwrap_or_else(|err| libr9::fail("#c/pid", err));
            write_file(&format!("/proc/{pid}/notepg"), b"interrupt");
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {
            let ended = libr9::wait();
            expect(ended.is_ok_and(|ended| ended.status.is_empty()), "the start of wsys");
        }
        Err(err) => libr9::fail("wsys", err),
    }
}

/// The processes of the window system.
pub fn processes() -> Vec<u64> {
    let all = libr9::processes().unwrap_or_default();
    all.iter().filter(|process| process.name == "wsys").map(|process| process.pid).collect()
}

/// The names in the directory `path`, sorted.
fn names(path: &str) -> Vec<String> {
    let mut dir = Dir::open(path).unwrap_or_else(|err| libr9::fail(path, err));
    let mut names = Vec::new();
    while let Ok(Some(entry)) = dir.next_entry() {
        names.push(entry.name.into());
    }
    names.sort_unstable();
    names
}

/// A program whose window is gone has no screen, not the one behind the window.
fn check_deleted() {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Child) => {
            let opened = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, "-r 0 30 50 20"));
            expect(opened.is_ok(), "no window");
            let has_size = libr9::screen::screen().is_ok_and(|screen| screen.width == 50);
            expect(has_size, "the screen is not the window");
            write_file("/dev/wctl", b"delete");
            expect(libr9::screen::screen().is_err(), "a screen after delete");
            expect(Pixels::open().is_err(), "pixels after delete");
            let has_input = ["/dev/mouse", "/dev/kbd", "/dev/cons"]
                .iter()
                .any(|path| !read_file(path).is_empty());
            expect(!has_input, "input after delete");
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {
            let ended = libr9::wait();
            expect(ended.is_ok_and(|ended| ended.status.is_empty()), "a deleted window");
        }
        Err(err) => libr9::fail("a deleted window", err),
    }
}

/// How long a process that got a note is given to end.  With too little a check is weaker, but
/// doesn't fail.
const ENDING_MS: u64 = 50;

/// When the server and the one that shows the frames are killed before either can end the
/// others, the screen is free at once, and the mouse and the keyboard with their next event.
/// Both are stopped first, so neither does anything after the other's end.  The keyboard's reader
/// shows that nobody ended the group.  The mouse's may have ended by itself, as the mouse is put in
/// the middle when `wsys` starts, and the server may have been stopped before it was told.
fn check_both_killed() {
    let is_free = |path: &str, mode| wait_until(|| File::open(path, mode).is_ok());
    expect(wait_until(|| processes().is_empty()), "an old wsys goes on");
    capture("/boot/bin/wsys", &[], b"").expect_ok("");
    let ours = processes();
    expect(ours.len() == PROCESSES, "wsys has too few processes");
    for message in [b"stop", b"kill"] {
        for pid in &ours[..2] {
            write_file(&format!("/proc/{pid}/ctl"), message);
        }
    }
    expect(wait_until(|| !processes().iter().any(|pid| ours[..2].contains(pid))), "a kill");
    expect(is_free("/dev/fb", libr9::OWRITE), "wsys has the screen after both were killed");
    expect(wait_until(|| !processes().contains(&ours[4])), "wsys sends notes yet");
    libr9::sleep(ENDING_MS);
    expect(processes().contains(&ours[3]), "somebody ended the group");
    write_file("/dev/mousein", b"A 5 5 0");
    write_file("/dev/mousein", b"A 6 6 0");
    expect(is_free("/dev/mouse", OREAD), "wsys has the mouse after it moved");
    write_file("/dev/kbdin", b"K\0");
    expect(is_free("/dev/kbd", OREAD), "wsys has the keyboard after a key");
    expect(wait_until(|| processes().is_empty()), "wsys goes on");
}

/// The keys go to the current window, and a click in another makes that the current one.
/// Different processes carry keys and clicks, so each step waits for what the last one did.
fn check_input() {
    let third = listen("-r 340 60 100 80", "/dev/mouse");
    let first = listen("-r 20 60 100 80", "/dev/kbd");
    let second = listen("-r 200 60 100 80", "/dev/kbd");
    let (Ok(mousein), Ok(kbdin)) =
        (File::open("/dev/mousein", libr9::OWRITE), File::open("/dev/kbdin", libr9::OWRITE))
    else {
        libr9::exits("selftest: no input device")
    };
    let click = |x: u32| {
        let is_told = [1, 0]
            .iter()
            .all(|buttons| mousein.write(format!("A {x} 90 {buttons}").as_bytes()).is_ok());
        expect(is_told, "a click");
    };
    let press = |messages: &[u8]| expect(kbdin.write(messages).is_ok(), "a key");
    press(b"ka\0ca\0");
    second.expect_all("ka\0ca\0");
    click(50);
    second.expect_all("K\0");
    first.expect_all("Ka\0");
    press(b"K\0kb\0cb\0");
    first.expect_all("K\0kb\0cb\0");
    click(250);
    first.expect_all("K\0");
    second.expect_all("Kb\0");
    click(350);
    second.expect_all("K\0");
    expect(mousein.write(b"A 350 90 2").is_ok(), "a press");
    third.expect_all(&format!("m{:>11} {:>11} {:>11} ", 10, 30, 2));
    end(&[first, second, third]);
}

/// Start a child that reads `path` in the window that `spec` describes, and wait until it
/// has it open.
fn listen(spec: &str, path: &str) -> Listener {
    let Ok((said, say)) = File::pipe() else { libr9::exits("selftest: no pipe") };
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Parent(pid)) => {
            let listener = Listener { pid, said };
            listener.expect_all("open\n");
            listener
        }
        Ok(Forked::Child) => {
            drop(said);
            let passed = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, spec))
                .and_then(|()| File::open(path, OREAD))
                .and_then(|file| {
                    say.write(b"open\n")?;
                    let mut messages = [0; 256];
                    loop {
                        let len = file.read(&mut messages)?;
                        say.write(&messages[..len])?;
                    }
                });
            let Err::<core::convert::Infallible, _>(err) = passed;
            libr9::fail(path, err)
        }
        Err(err) => libr9::fail("a listener", err),
    }
}

impl Listener {
    /// Expect the child to read `wanted` next.
    #[track_caller]
    fn expect_all(&self, wanted: &str) {
        let mut said = Vec::new();
        while said.len() < wanted.len() {
            let mut piece = [0; 256];
            let room = piece.len().min(wanted.len() - said.len());
            match self.said.read(&mut piece[..room]) {
                Ok(len) if len > 0 => said.extend_from_slice(&piece[..len]),
                _ => break,
            }
        }
        if said != wanted.as_bytes() {
            libr9::eprintln!("read {:?}, not {wanted:?}", String::from_utf8_lossy(&said));
            expect(false, "a window has other input");
        }
    }
}

/// Give the machine's keyboard `messages`.
fn press(messages: &str) {
    write_file("/dev/kbdin", messages.as_bytes());
}

/// End `listeners`, and their windows with them.
fn end(listeners: &[Listener]) {
    for listener in listeners {
        write_file(&format!("/proc/{}/ctl", listener.pid), b"kill");
        expect(libr9::wait().is_ok(), "a listener is lost");
    }
}

/// What is typed is shown and read a line at a time, in the window that is the current one
/// then.  The cursor, a white block of 10 by 20 pixels, says where the text ends, and the wheel
/// moves it out of sight.
fn check_text(screen: &Shown) {
    let first = listen("-r 20 60 100 80", "/dev/cons");
    let second = listen("-r 200 60 100 80", "/dev/cons");
    press("ca\0c\x08\0cb\0");
    screen.expect_all(&[(221, 61, WHITE), (231, 61, BLACK), (31, 61, WHITE)]);
    press("c\n\0");
    second.expect_all("b\n");
    screen.expect_all(&[(211, 81, WHITE), (221, 61, BLACK)]);
    for _ in 0..5 {
        press("c\n\0");
    }
    second.expect_all("\n\n\n\n\n");
    screen.expect_all(&[(211, 121, WHITE), (211, 81, BLACK)]);
    write_file("/dev/mousein", b"A 250 90 8");
    screen.expect_all(&[(211, 121, BLACK)]);
    write_file("/dev/mousein", b"A 250 90 16");
    screen.expect_all(&[(211, 121, WHITE)]);
    end(&[second]);
    press("cx\0c\n\0");
    first.expect_all("x\n");
    end(&[first]);
}

/// Text that is selected with the mouse in one window is pasted in another, and `text` has all of
/// it.  A program moves the mouse in its window, and that is told so.
fn check_selected(screen: &Shown) {
    let first = listen("-r 20 60 100 80", "/dev/cons");
    let (place, other) = ("20 60 100 80 ", "200 60 100 80 ");
    tell(place, "cons", "one two\nx");
    screen.expect_all(&[(41, 81, WHITE)]);
    let mousein = File::open("/dev/mousein", libr9::OWRITE);
    let Ok(mousein) = mousein else { libr9::exits("selftest: no /dev/mousein") };
    for message in ["A 72 70 0", "A 72 70 1", "A 45 90 1", "A 45 90 0", "A 150 300 0"] {
        expect(mousein.write(message.as_bytes()).is_ok(), "a move");
    }
    screen.expect_all(&[
        (118, 61, SELECTED),
        (68, 61, BLACK),
        (150, 300, BLACK),
        (151, 301, WHITE),
    ]);
    tell(place, "wctl", "snarf");
    let second = listen("-r 200 60 100 80", "/dev/cons");
    tell(other, "wctl", "send");
    second.expect_all("two\nx\n");
    tell(other, "snarf", "a\x03b\x04\n");
    tell(place, "wctl", "paste");
    first.expect_all("ab\n");
    expect(ask(place, "text") == b"one two\nxab\n", "the text of a window");
    end(&[second]);
    let mouse = listen("-r 200 60 100 80", "/dev/mouse");
    tell(other, "mouse", "m 30 40");
    mouse.expect_all(&format!("m{:11} {:11} {:11} ", 30, 40, 0));
    end(&[mouse, first]);
}

/// A window gets other sizes: with a program that draws there, one that sleeps until its mouse
/// says so, and ones that draw without end, on this machine and as if on another.
///
/// Each program that draws without end has a place of its own.  A buffer of the screen may have an
/// old frame, and what the first drew would pass for a sign that the second has started, which ends
/// if its window is too small by then.
fn check_resize(screen: &Shown) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Child) => {
            draw_through(screen)
                .unwrap_or_else(|err| libr9::fail("a program in a window with another size", err));
            libr9::exits("")
        }
        Ok(Forked::Parent(_)) => {
            let ended = libr9::wait();
            expect(ended.is_ok_and(|ended| ended.status.is_empty()), "a window with another size");
        }
        Err(err) => libr9::fail("a window with another size", err),
    }
    let sleeper = listen("-r 20 60 100 80", "/dev/mouse");
    tell("20 60 100 80 ", "wctl", "resize 20 60 110 80");
    sleeper.expect_all("r");
    end(&[sleeper]);

    let has_no_memory = || wait_quietly(|| names("#g").is_empty());
    expect(has_no_memory(), "the memory of a window that is gone stays");
    for (is_far, top) in [(false, 60), (true, 240)] {
        let drawer = libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG);
        if let Ok(Forked::Child) = drawer {
            let opened = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, &format!("-r 20 {top} 100 80")));
            expect(opened.is_ok(), "no window");
            if is_far {
                let hidden = libr9::path_bind("/dev/null", "/dev/fbmem", libr9::MREPL);
                expect(hidden.is_ok(), "/dev/fbmem");
            }
            libr9::exec("/boot/bin/fbflip", &["100000000"]);
            libr9::fail("/boot/bin/fbflip", libr9::last_error())
        }
        let Ok(Forked::Parent(drawer)) = drawer else { libr9::exits("selftest: no process") };
        screen.expect_all(&[(20, top + 79, GREY), (119, top + 79, GREY)]);
        let mut place = format!("20 {top} 100 80 ");
        for round in 0..40 {
            let next = format!("20 {top} {} {} ", 20 + round * 37 % 200, 10 + round * 23 % 150);
            tell(&place, "wctl", &format!("resize {next}"));
            place = next;
        }
        tell(&place, "wctl", &format!("resize 20 {top} 300 160"));
        let last = top + 159;
        screen.expect_all(&[(20, last, GREY), (319, last, GREY), (321, last, CURRENT_FRAME)]);
        let is_running = libr9::process(drawer).is_ok_and(|process| process.is_some());
        expect(is_running, "a program ends when its window gets another size");
        write_file(&format!("/proc/{drawer}/ctl"), b"kill");
        expect(libr9::wait().is_ok(), "the program that draws is lost");
        screen.expect_all(&[(20, last, BACKGROUND), (319, last, BACKGROUND)]);
        expect(has_no_memory(), "the memory of a window with many sizes stays");
    }
}

/// Draw in a new window, which gets another size meanwhile, and end after it is gone.
fn draw_through(screen: &Shown) -> Result<(), libr9::Error> {
    let fill = |pixels: &mut Pixels, colour| {
        (0..pixels.screen().height).for_each(|y| pixels.row(y).fill(colour));
    };
    open_window(&File::open("/srv/wsys", ORDWR)?, "-r 20 60 100 80")?;
    let mut pixels = Pixels::open()?;
    fill(&mut pixels, RED);
    expect(pixels.flip()? == Flipped::Shown, "a flip in a window");
    write_file("/dev/wctl", b"resize 40 90 200 150");
    screen.expect_all(&[
        (30, 70, BACKGROUND),
        (38, 100, CURRENT_FRAME),
        (40, 90, RED),
        (139, 169, RED),
        (140, 169, 0),
        (139, 170, 0),
    ]);
    fill(&mut pixels, GREEN);
    screen.expect_all(&[(40, 90, RED), (239, 239, 0)]);
    expect(pixels.show().is_err_and(|err| err == RESIZED), "a flip of the old size");
    expect(pixels.flip()? == Flipped::Resized, "a flip that takes the window again");
    let Screen { width, height, .. } = pixels.screen();
    expect((width, height) == (200, 150), "the new size");
    for colour in [GREEN, RED, GREEN] {
        fill(&mut pixels, colour);
        expect(pixels.flip()? == Flipped::Shown, "a flip of the new size");
    }
    screen.expect_all(&[(40, 90, GREEN), (239, 239, GREEN), (241, 239, CURRENT_FRAME)]);
    write_file("/dev/wctl", b"resize 40 90 50 50");
    write_file("/dev/wctl", b"delete");
    fill(&mut pixels, RED);
    expect(pixels.flip().is_err(), "a flip in a window that is gone");
    screen.expect_all(&[(40, 90, BACKGROUND)]);
    Ok(())
}

/// Text is wrapped anew, and what is typed before that stays one line.  The cursor says where it
/// ends.
fn check_text_resized(screen: &Shown) {
    let listener = listen("-r 20 300 100 80", "/dev/cons");
    press("ca\0cb\0cc\0cd\0ce\0cf\0");
    screen.expect_all(&[(91, 301, WHITE), (31, 321, BLACK)]);
    tell("20 300 100 80 ", "wctl", "resize 20 300 50 80");
    screen.expect_all(&[(51, 321, WHITE), (61, 321, BLACK), (91, 301, BACKGROUND)]);
    press("c\x08\0cg\0c\n\0");
    listener.expect_all("abcdeg\n");
    tell("20 300 50 80 ", "wctl", "resize 20 300 100 80");
    screen.expect_all(&[(31, 321, WHITE), (41, 321, BLACK)]);
    end(&[listener]);
}

/// While one program prints without end, keys get to another, and its window moves.  That one
/// also has ^C send a note to the window system, which [`check_interrupt`] must find running.
fn check_flood(screen: &Shown) {
    let flood = match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Parent(pid)) => pid,
        Ok(Forked::Child) => {
            let opened = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, "-r 200 60 300 200"))
                .and_then(|()| File::open("/dev/cons", libr9::OWRITE));
            let console = opened.unwrap_or_else(|err| libr9::fail("/dev/cons", err));
            let text = "|||||||||||||||||||||||||||||\n".repeat(200);
            loop {
                let _ = console.write(text.as_bytes());
            }
        }
        Err(err) => libr9::fail("a flood", err),
    };
    let is_printing = || (0..20).any(|x| screen.pixel(200 + x, 70) == WHITE);
    expect(wait_until(is_printing), "a program that prints without end shows nothing");
    let listener = listen("-r 20 60 100 80", "/dev/cons");
    press("ca\0c\n\0");
    listener.expect_all("a\n");
    let itself = format!("notegroup {}", processes().first().copied().unwrap_or(0));
    tell("20 60 100 80 ", "consctl", &itself);
    press("c\x03\0");
    tell("20 60 100 80 ", "wctl", "move 20 300");
    screen.expect_all(&[(31, 341, WHITE), (31, 81, BACKGROUND)]);
    let is_running = libr9::process(flood).is_ok_and(|process| process.is_some());
    expect(is_running, "the program that prints has ended");
    end(&[listener]);
    write_file(&format!("/proc/{flood}/ctl"), b"kill");
    expect(libr9::wait().is_ok(), "the program that prints is lost");
}

/// A window's notes get to its program, also to that of another user, and to no process that only its
/// `consctl` names.
fn check_note_groups() {
    let start = |spec: &str, user: &str, named: Option<u64>| {
        let Ok((said, say)) = File::pipe() else { libr9::exits("selftest: no pipe") };
        let groups = libr9::RFFDG | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOTEG;
        let pid = super::notes::child(groups, || {
            let identity = File::open("/dev/user", ORDWR);
            let used = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, spec))
                .and_then(|()| identity?.write(user.as_bytes()))
                .and_then(|()| File::open("/dev/cons", OREAD))
                .and_then(|console| {
                    let group = named.map_or_else(libr9::own_pid, Ok)?;
                    let consctl = File::open("/dev/consctl", libr9::OWRITE)?;
                    consctl.write(format!("notegroup {group}").as_bytes())?;
                    say.write(b"open")?;
                    libr9::sleep(100 * PATIENCE_MS as u64);
                    drop(console);
                    Ok(())
                });
            used.unwrap_or_else(|err| libr9::fail("a window's program", err));
            libr9::exits("no note came")
        });
        drop(say);
        expect(said.read(&mut [0; 8]) == Ok(4), "a window's program has ended");
        pid
    };
    let owner = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    let is_running = |pid| libr9::process(pid).is_ok_and(|process| process.is_some());
    let ends = |pid, what: &str| {
        let ended = libr9::wait().unwrap_or_else(|err| libr9::fail(what, err));
        if ended.pid != pid || ended.status != "hangup" {
            let (other, status) = (ended.pid, ended.status);
            libr9::println!("windows: {other} ended, not {pid}, or not by the note: {status}");
            expect(false, what);
        }
    };
    let first = start("-r 20 60 100 80", &owner, None);
    let other = start("-r 200 60 100 80", "none", Some(first));
    tell("200 60 100 80 ", "wctl", "delete");
    let (fooled, number) = hold_forged();
    let forger = start("-r 200 60 100 80", "none", Some(fooled));
    let stat = with_file("200 60 100 80 ", "cons", libr9::path_stat);
    expect(number.write(&stat.qid.path.to_le_bytes()).is_ok(), "nobody waits for the number");
    expect(number.read(&mut [0; 8]) == Ok(4), "the forged file doesn't open");
    tell("200 60 100 80 ", "wctl", "delete");
    let last = start("-r 200 200 100 80", "ann", None);
    tell("200 200 100 80 ", "wctl", "delete");
    ends(last, "another program than the window's ended, or it did without the note");
    libr9::sleep(100);
    expect(is_running(first), "a note reached a process that doesn't use the window");
    expect(
        is_running(fooled),
        "a note reached one that has a file with the number of the window's",
    );
    tell("20 60 100 80 ", "wctl", "delete");
    ends(first, "a window's note doesn't reach its program");
    for pid in [other, forger, fooled] {
        write_file(&format!("/proc/{pid}/ctl"), b"kill");
        expect(libr9::wait().is_ok(), "a program without a window is lost");
    }
}

/// A process of the host's owner that waits for a number, and then opens a file with it that a server
/// of `none`'s has.  It says when that is open.
fn hold_forged() -> (u64, File) {
    let Ok((ours, theirs)) = File::pipe() else { libr9::exits("selftest: no pipe") };
    let groups = libr9::RFFDG | libr9::RFNAMEG | libr9::RFENVG | libr9::RFNOTEG;
    let pid = super::notes::child(groups, || {
        let mut path = [0; 8];
        expect(theirs.read(&mut path) == Ok(8), "no number came");
        let Ok((wire, end)) = File::pipe() else { libr9::exits("selftest: no pipe") };
        super::notes::child(groups, || {
            let _ = File::from_fd(wire.fd()).close();
            write_file("/dev/user", b"none");
            forge(&end, u64::from_le_bytes(path));
            libr9::exits("")
        });
        drop(end);
        let mounted = libr9::path_mount(&wire, "/mnt", libr9::MREPL, None);
        let file = mounted.and_then(|()| File::open("/mnt/cons", OREAD));
        let file = file.unwrap_or_else(|err| libr9::fail("/mnt/cons", err));
        expect(theirs.write(b"open").is_ok(), "nobody waits for the file");
        libr9::sleep(100 * PATIENCE_MS as u64);
        drop(file);
        libr9::exits("no note came")
    });
    drop(theirs);
    (pid, ours)
}

/// Serve a directory in which each name is a file with the number `path`, until `wire` ends.
fn forge(wire: &File, path: u64) {
    let root = Qid { path: 0, version: 0, ty: QTDIR };
    let file = Qid { path, version: 0, ty: 0 };
    let (mut request, mut reply) = ([0; 1024], [0; 1024]);
    let mut have = 0;
    loop {
        let len = ninep::msg::message_len(&request[..have]).unwrap_or(usize::MAX);
        if have < len {
            match wire.read(&mut request[have..]) {
                Ok(more @ 1..) => have += more,
                _ => return,
            }
            continue;
        }
        let taken = len;
        let Ok((tag, message)) = T::decode(&request[..len]) else { return };
        let answer = match message {
            T::Version { version, .. } => R::Version { msize: 1024, version },
            T::Attach { .. } => R::Attach { qid: root },
            T::Walk { names, .. } => {
                let qids = [file; 1];
                R::Walk { qids: Qids::new(&qids[..names.as_slice().len().min(1)]).unwrap() }
            }
            T::Open { .. } => R::Open { qid: file, iounit: 0 },
            T::Clunk { .. } => R::Clunk,
            T::Flush { .. } => R::Flush,
            _ => R::Error { name: "permission denied" },
        };
        let Ok(len) = answer.encode(tag, &mut reply) else { return };
        if wire.write(&reply[..len]).is_err() {
            return;
        }
        request.copy_within(taken..have, 0);
        have -= taken;
    }
}

/// Write `message` to `file` of the window whose `wctl` starts with `place`.
fn tell(place: &str, file: &str, message: &str) {
    with_file(place, file, |path| try_write_file(path, message.as_bytes()));
}

/// What `file` of that window says.
fn ask(place: &str, file: &str) -> Vec<u8> {
    with_file(place, file, try_read_file)
}

/// Do `with` to `file` of the window whose `wctl` starts with `place`.  One that was in the same place
/// may still be there, as a window goes only some time after its program has ended, so this waits
/// until there is one alone.
fn with_file<T>(place: &str, file: &str, with: impl Fn(&str) -> Result<T, Error>) -> T {
    let server = File::open("/srv/wsys", ORDWR);
    let mounted = server.and_then(|s| libr9::path_mount(&s, "/mnt", libr9::MREPL, None));
    expect(mounted.is_ok(), "no mount of /srv/wsys");
    let is_gone = |err: &Error| err.is_not_found() || *err == "window is gone";
    let is_its = |number: &String| {
        if number.parse::<u32>().is_err() {
            return false;
        }
        let path = format!("/mnt/{number}/wctl");
        match try_read_file(&path) {
            Ok(wctl) => wctl.starts_with(place.as_bytes()),
            Err(err) if is_gone(&err) => false,
            Err(err) => libr9::fail(&path, err),
        }
    };
    let end = libr9::nsec() + PATIENCE_MS * 1_000_000;
    let mut last = None;
    let done = loop {
        let its: Vec<String> = names("/mnt").into_iter().filter(is_its).collect();
        if let [number] = &its[..] {
            let done = with(&format!("/mnt/{number}/{file}"));
            if !done.as_ref().is_err_and(is_gone) {
                break done;
            }
            last = done.err();
        }
        if libr9::nsec() > end {
            tell_windows();
            libr9::eprintln!("in that place: {its:?}, last: {last:?}");
            break Err("not one window alone".into());
        }
        libr9::sleep(1);
    };
    expect(libr9::path_unmount(None, "/mnt").is_ok(), "no unmount");
    done.unwrap_or_else(|err| libr9::fail(&format!("{place}{file}"), err))
}

/// Print what is mounted at `/mnt`: each window with its place, and the programs that run.
fn tell_windows() {
    let is_window = |name: &String| name.parse::<u32>().is_ok();
    for name in names("/mnt").into_iter().filter(is_window) {
        let wctl = try_read_file(&format!("/mnt/{name}/wctl"));
        let label = try_read_file(&format!("/mnt/{name}/label"));
        let text = |file: Result<Vec<u8>, Error>| {
            file.map(|text| String::from_utf8_lossy(&text).trim_end().into())
        };
        let (wctl, label): (Result<String, _>, Result<String, _>) = (text(wctl), text(label));
        libr9::eprintln!("window {name}: {wctl:?} {label:?}");
    }
    for process in libr9::processes().unwrap_or_default() {
        libr9::eprintln!("process {} {} of {}", process.pid, process.name, process.parent);
    }
}

/// Start a child that has `window` run `command`, with `/dev/null` as its descriptor `null`,
/// and return its pid once the program `name` runs.
fn run_in_window(null: u64, name: &str, command: &[&str]) -> u64 {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            let opened = File::open("/dev/null", ORDWR).and_then(|file| file.dup_to(null));
            opened.unwrap_or_else(|err| libr9::fail("/dev/null", err));
            let place = ["-w", "-r", "20", "60", "100", "80"];
            libr9::exec("/boot/bin/window", &[&place, command].concat());
            libr9::fail("window", libr9::last_error())
        }
        Ok(Forked::Parent(pid)) => {
            let runs = || {
                let process = libr9::process(pid).ok().flatten();
                process.is_none_or(|process| process.name == name)
            };
            expect(wait_until(runs), "window runs no program");
            pid
        }
        Err(err) => libr9::fail("window", err),
    }
}

/// The interrupt key ends the command of `window`, which reads the window's console, and not
/// this program.
fn check_interrupt() {
    let pid = run_in_window(0, "cat", &["/boot/bin/cat"]);
    press("c\x03\0");
    let ended = libr9::wait();
    let is_interrupted = ended.is_ok_and(|e| e.pid == pid && e.status == "interrupt");
    expect(is_interrupted, "the interrupt key did not end a program in a window");
    expect(processes().len() == PROCESSES, "a window's program had wsys end itself");
}

/// A line that comes in one write with ^C before it is for the shell, whether that waits for a
/// program that reads the console or reads the console itself.
///
/// The read of a program that takes a second to end may get the line, so on a machine that slow
/// a line that is lost is typed again.
fn check_burst() {
    const FILE: &str = "/tmp/burst";
    const SLOW_NS: i64 = 1_000_000_000;
    let shell = run_in_window(0, "rc", &["/boot/bin/rc", "-i"]);
    let enter = |line: &str| {
        press(&line.chars().map(|key| format!("c{key}\0")).collect::<String>());
    };
    let reader = || {
        let all = libr9::processes().unwrap_or_default();
        all.iter().find(|p| p.parent == shell && p.name == "cat").map(|process| process.pid)
    };
    let is_run = |has_reader: bool| {
        if has_reader {
            enter("/boot/bin/cat\n");
            expect(wait_quietly(|| reader().is_some()), "a shell in a window runs no command");
            wait_asleep(reader().unwrap_or(shell));
        }
        wait_asleep(shell);
        let start = libr9::nsec();
        enter(&format!("\x03>{FILE}\n"));
        expect(wait_quietly(|| reader().is_none()), "^C does not end a program");
        let is_slow = libr9::nsec() - start >= SLOW_NS;
        let is_there = wait_quietly(|| libr9::path_stat(FILE).is_ok());
        expect(is_there || is_slow, "a line after ^C is lost");
        is_there
    };
    for round in 0..25 {
        while !is_run(round < 20) {}
        expect(libr9::path_remove(FILE).is_ok(), "/tmp/burst stays");
    }
    write_file(&format!("/proc/{shell}/ctl"), b"kill");
    expect(libr9::wait().is_ok_and(|ended| ended.pid == shell), "the shell is lost");
}

/// A window that is deleted ends its shell, which reads the window's console in place of
/// `/dev/null`, and the command that the shell waits for.
fn check_hangup() {
    let shell = run_in_window(0, "rc", &["/boot/bin/rc", "-i"]);
    for key in "/boot/bin/sleep 2000\n".chars() {
        press(&format!("c{key}\0"));
    }
    let sleeper = || {
        let all = libr9::processes().unwrap_or_default();
        all.iter().find(|p| p.parent == shell && p.name == "sleep").map(|process| process.pid)
    };
    expect(wait_until(|| sleeper().is_some()), "a shell in a window runs no command");
    let sleeper = sleeper().unwrap_or(0);
    tell("20 60 100 80 ", "wctl", "delete");
    let is_there = |pid| libr9::process(pid).is_ok_and(|process| process.is_some());
    let are_gone = || !is_there(shell) && !is_there(sleeper);
    expect(wait_until(are_gone), "the programs of a deleted window go on");
    expect(libr9::wait().is_ok_and(|ended| ended.pid == shell), "the shell is lost");
}

/// `/dev/null` stays where a program in a window writes to it.
fn check_no_output() {
    let line = "/boot/bin/window -w /boot/bin/cat /fd/2ctl >[2]/dev/null";
    let ran = capture("/boot/bin/rc", &["-c", line], b"");
    expect(ran.status.is_empty() && ran.output.ends_with("/dev/null\n"), "a window's output");
}

/// `window` ends while its command runs yet, and has the error of one that can't.
fn check_start() {
    let line = "/boot/bin/window -r 20 60 100 80 /boot/bin/sleep 100000 >/dev/null >[2]/dev/null";
    capture("/boot/bin/rc", &["-c", line], b"").expect_ok("");
    let sleepers = || {
        let all = libr9::processes().unwrap_or_default();
        all.into_iter().filter(|process| process.name == "sleep").map(|process| process.pid)
    };
    let count = sleepers().map(|pid| write_file(&format!("/proc/{pid}/ctl"), b"kill")).count();
    expect(count == 1, "window ended before its command ran, or with it");
    expect(wait_until(|| sleepers().count() == 0), "the command of a window goes on");
    let none = capture("/boot/bin/window", &["/boot/bin/nothing"], b"");
    let text = "window: /boot/bin/nothing: file does not exist\n";
    none.expect_error("", text, "file does not exist");
}

/// Kill the process `which` of the window system, by age: the server or the one that shows
/// the frames.  After that the screen, the mouse and the keyboard are free, and nothing can
/// be mounted.
pub fn stop(which: usize) {
    let ours = processes();
    expect(ours.len() >= PROCESSES - 1, "wsys has too few processes");
    write_file(&format!("/proc/{}/ctl", ours[which]), b"kill");
    let is_free = || {
        let inputs = ["/dev/mouse", "/dev/kbd"].map(|path| File::open(path, OREAD));
        File::open("/dev/fb", libr9::OWRITE).is_ok() && inputs.iter().all(Result::is_ok)
    };
    expect(wait_until(is_free), "wsys has the screen or input after its end");
    let server = File::open("/srv/wsys", ORDWR);
    let mounted = server.and_then(|s| libr9::path_mount(&s, "/mnt", libr9::MREPL, None));
    expect(mounted.is_err(), "a mount of a server that is gone");
}

/// Start a child with the window that `spec` describes, in which `program` runs until the holder is
/// told to go.  The picture of `screentest`, which ends by itself, gives way to the text of the
/// window, so the child then draws a pixel of each of four colours where that had them.  With
/// `is_far` the program cannot attach the window's memory, as on another machine.
fn hold(spec: &str, program: &str, args: &[&str], is_far: bool) -> Holder {
    let (Ok((go, wait)), Ok((done, say))) = (File::pipe(), File::pipe()) else {
        libr9::exits("selftest: no pipe")
    };
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Parent(_)) => Holder { go, done },
        Ok(Forked::Child) => {
            drop((go, done));
            let mounted = File::open("/srv/wsys", ORDWR)
                .and_then(|server| open_window(&server, spec))
                .and_then(|()| match is_far {
                    true => libr9::path_bind("/dev/null", "/dev/fbmem", libr9::MREPL),
                    false => Ok(()),
                });
            if let Err(err) = mounted {
                libr9::fail("a window", err)
            }
            let running = if program.ends_with("screentest") {
                let ran = capture(program, args, b"");
                if !ran.status.is_empty() {
                    libr9::exits(&ran.status)
                }
                Err(draw_stripes())
            } else {
                Ok(run_on(program, args, b"in a window\n"))
            };
            let _ = say.write(b"ok");
            let _ = wait.read(&mut [0; 8]);
            if let Ok((pid, _input)) = running {
                write_file(&format!("/proc/{pid}/ctl"), b"kill");
                expect(libr9::wait().is_ok(), "a program in a window is lost");
            }
            libr9::exits("")
        }
        Err(err) => libr9::fail("a holder", err),
    }
}

/// Draw where `screentest` has its white border and its red, green and blue bars, and return the file
/// that keeps the picture.
fn draw_stripes() -> File {
    let picture = File::open("/dev/fb", libr9::OWRITE);
    let picture = picture.unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    let screen = libr9::screen::screen().unwrap_or_else(|err| libr9::fail("/dev/fbctl", err));
    for (x, y, pixel) in [(0, 0, WHITE), (10, 10, RED), (30, 10, GREEN), (62, 72, BLUE)] {
        let drawn = picture.write_at(&pixel.to_le_bytes(), screen.offset(x, y));
        expect(drawn.is_ok(), "a pixel in a window");
    }
    picture
}

/// Start `program` with `input` to read, and return its pid and the file that keeps its input
/// open.
fn run_on(program: &str, args: &[&str], input: &[u8]) -> (u64, File) {
    let Ok((ours, theirs)) = File::pipe() else { libr9::exits("selftest: no pipe") };
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Parent(pid)) => {
            drop(theirs);
            expect(ours.write(input).is_ok(), "no input for a program");
            (pid, ours)
        }
        Ok(Forked::Child) => {
            let _ = theirs.dup_to(0);
            drop((ours, theirs));
            libr9::exec(program, args);
            libr9::fail(program, libr9::last_error())
        }
        Err(err) => libr9::fail(program, err),
    }
}

/// The real screen, behind the window system's back.
pub struct Shown {
    screen: Screen,
}

impl Shown {
    /// Expect the pixels in `wanted`, as `x`, `y` and colour, to be there soon.
    #[track_caller]
    pub fn expect_all(&self, wanted: &[(usize, usize, u32)]) {
        let is_right = || wanted.iter().all(|&(x, y, pixel)| self.pixel(x, y) == pixel);
        if !wait_until(is_right) {
            for &(x, y, pixel) in wanted {
                libr9::eprintln!("at {x}, {y}: {:08x}, not {pixel:08x}", self.pixel(x, y));
            }
            expect(false, "the screen does not have the windows");
        }
    }

    /// The pixel at `x`, `y` of the hidden buffer, which has the frame before the last.
    fn pixel(&self, x: usize, y: usize) -> u32 {
        let mut pixel = [0; PIXEL_LEN];
        let fb = File::open("#f/fb", OREAD).unwrap_or_else(|err| libr9::fail("#f/fb", err));
        let got = libr9::pread(fb.fd(), &mut pixel, self.screen.offset(x, y));
        expect(got == Some(PIXEL_LEN), "a pixel cannot be read");
        u32::from_le_bytes(pixel)
    }
}

/// Wait until `is_so`, and return whether it came to be.  There are frames meanwhile, so
/// that both buffers get what has changed.
pub fn wait_until(is_so: impl Fn() -> bool) -> bool {
    wait_with(is_so, nudge)
}

/// Wait as [`wait_until`] does, and make no window, which would take a number.
pub fn wait_quietly(is_so: impl Fn() -> bool) -> bool {
    wait_with(is_so, || {})
}

fn wait_with(is_so: impl Fn() -> bool, meanwhile: impl Fn()) -> bool {
    let end = libr9::nsec() + PATIENCE_MS * 1_000_000;
    while !is_so() {
        if libr9::nsec() > end {
            return false;
        }
        meanwhile();
        libr9::sleep(20);
    }
    true
}

/// Have a frame shown, and wait until whoever asked for it is gone.  A window that there is gets its
/// own label again, since a new one would have the keys that are on their way to it.
fn nudge() {
    match libr9::fork(libr9::RFPROC | libr9::RFNAMEG | libr9::RFNOWAIT) {
        Ok(Forked::Child) => {
            if let Ok(server) = File::open("/srv/wsys", ORDWR) {
                let _ = libr9::path_mount(&server, "/mnt", libr9::MREPL, None);
                if relabel().is_none() {
                    let spec = Some("new -r 0 0 1 1");
                    let _ = libr9::path_mount(&server, "/mnt", libr9::MREPL, spec);
                }
            }
            libr9::exits("")
        }
        Ok(Forked::Parent(pid)) => {
            while libr9::process(pid).is_ok_and(|process| process.is_some()) {
                libr9::sleep(1);
            }
        }
        Err(_) => {}
    }
}

/// Give one of the windows below `/mnt` its own label again, if there is any.
fn relabel() -> Option<()> {
    let entries = Dir::open("/mnt").and_then(|mut dir| dir.read_all()).ok()?;
    let window = entries.iter().find(|entry| entry.name.parse::<u32>().is_ok())?;
    let file = File::open(&format!("/mnt/{}/label", window.name), ORDWR).ok()?;
    let mut label = [0; 256];
    let len = file.read(&mut label).ok()?;
    file.write(label[..len].trim_ascii_end()).ok()
}
