//! The checks of what menus need of the window system: a script that a press starts, a window
//! that has the mouse for as long as it is there, and what the user is asked with the mouse.

use alloc::format;
use alloc::string::String;

use libr9::{File, Forked, ORDWR};

use super::harness::{capture, expect, read_file, remove_all, write_file};
use super::windows::{
    BACKGROUND, PROCESSES, Shown, WHITE, processes, stop, wait_quietly, wait_until,
};

/// How long a click may take to get to a menu before there is another.
const CLICK_MS: i64 = 3000;

const DIR: &str = "/tmp/menus";
const SCRIPT: &str = "/tmp/menus/winmenu";
const SAID: &str = "/tmp/menus/said";
const HEARD: &str = "/tmp/menus/heard";
const TOLD: &str = "/tmp/menus/told";

/// The script in place of a menu.  Its program reads the mouse and never ends.
const WINMENU: &[u8] = b"#!/boot/bin/rc
/boot/bin/window -mw -r 0 0 40 40 /boot/bin/cat /dev/mouse >/tmp/menus/told >[2]/dev/null
/boot/bin/echo $menucheck window $1 >/tmp/menus/said
";

/// A script whose menu is for another press, and is refused.
const REFUSED: &[u8] = b"#!/boot/bin/rc
wsyspress=1000000
/boot/bin/menu one >/tmp/menus/said >[2=1]
/boot/bin/echo ended $status >>/tmp/menus/said
";

/// Run every check on `screen`, with a window system of their own.
///
/// A click is kept for a menu for a while only, so on a slow machine it takes more than one.
/// The menu of a script that is late comes where the mouse is, so one of two clicks is beside it.
/// It is not refused either, and as its window goes only some time after it, the next click may be
/// lost.  A menu that is not refused waits for a click, so there is none until the script has ended.
///
/// The checks of name spaces have left something else on `/env`.  A buffer of the screen may
/// have an old frame, so the cross for each question is waited for where none was yet.
pub fn check(screen: &Shown) {
    let fail = |what: &str, done: Result<(), libr9::Error>| {
        done.unwrap_or_else(|err| libr9::fail(what, err));
    };
    fail(DIR, File::create(DIR, libr9::OREAD, libr9::DMDIR | 0o755).map(drop));
    let script = File::create(SCRIPT, libr9::OWRITE, 0o755);
    fail(SCRIPT, script.and_then(|script| script.write(WINMENU)));
    fail("/bin", libr9::path_bind(DIR, "/bin", libr9::MBEFORE));
    fail("/env", libr9::path_bind("#e", "/env", libr9::MREPL | libr9::MCREATE));
    fail("menucheck", libr9::putenv("menucheck", b"started"));
    capture("/boot/bin/wsys", &[], b"").expect_ok("");
    let server = File::open("/srv/wsys", ORDWR);
    let mounted = server.and_then(|s| libr9::path_mount(&s, "/mnt", libr9::MREPL, None));
    expect(mounted.is_ok(), "no mount of /srv/wsys");
    let mousein = File::open("/dev/mousein", libr9::OWRITE);
    let Ok(mousein) = mousein else { libr9::exits("selftest: no /dev/mousein") };
    let point = |places: &[(usize, usize, u32)]| {
        for (x, y, buttons) in places {
            expect(mousein.write(format!("A {x} {y} {buttons}").as_bytes()).is_ok(), "a move");
        }
    };
    let window = libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG);
    if let Ok(Forked::Child) = window {
        let file = File::create(HEARD, libr9::OWRITE, 0o644);
        fail(HEARD, file.and_then(|file| file.dup_to(1)));
        let args = ["-w", "-r", "20", "60", "100", "80", "/boot/bin/cat", "/dev/mouse"];
        libr9::exec("/boot/bin/window", &args);
        libr9::fail("/boot/bin/window", libr9::last_error())
    }
    let Ok(Forked::Parent(window)) = window else { libr9::exits("selftest: no window") };
    let is_there = || libr9::path_stat("/mnt/1").is_ok();
    expect(wait_quietly(is_there), "no window comes");
    let click = |x: usize| {
        let is_current = || read_file("/mnt/1/wctl").ends_with(b" current\n");
        expect(wait_until(is_current), "the window is not the current one");
        point(&[(x, 90, 1), (x, 90, 0)]);
    };
    let has_heard = |x: usize| {
        let x = x - 20;
        mouse_of(HEARD).contains(&format!(",{x} 30 1,{x} 30 0,"))
    };
    let expect_mouse = |x: usize| {
        click(x);
        expect(wait_until(|| has_heard(x)), "the window has no mouse");
    };
    let regain_mouse = |x: usize| {
        let is_back = || {
            click(x);
            libr9::sleep(20);
            has_heard(x)
        };
        expect(wait_until(is_back), "the window does not get the mouse again");
    };
    regain_mouse(39);
    expect_mouse(40);

    let is_over = || {
        point(&[(200, 300, 1), (200, 300, 0), (260, 300, 1), (260, 300, 0)]);
        !has_script() && processes().len() == PROCESSES
    };
    let is_kept = || {
        expect(wait_until(is_over), "a script goes on");
        let _ = libr9::path_remove(TOLD);
        point(&[(300, 260, 4), (305, 265, 0)]);
        let end = libr9::nsec() + CLICK_MS * 1_000_000;
        while !mouse_of(TOLD).starts_with(",20 20 4,25 25 0,") {
            if libr9::nsec() > end {
                return false;
            }
            libr9::sleep(20);
        }
        true
    };
    expect(wait_long(is_kept), "every click is lost");
    screen.expect_all(&[(281, 241, BACKGROUND), (319, 279, BACKGROUND)]);
    point(&[(200, 300, 1), (200, 300, 0)]);
    expect(wait_until(|| said() == "started window\n"), "the script");
    expect_mouse(41);

    check_hung(screen, &point);
    remove_all(&[&format!("/env/{}", libr9::screen::PRESS)]);
    expect_mouse(38);
    for (clicked, y, printed) in [(480, 315, "two words\n"), (200, 300, "")] {
        check_menu(screen, &point, (clicked, y), printed);
    }
    expect_mouse(37);

    expect(libr9::path_remove(SAID).is_ok(), "the script said nothing");
    write_file(SCRIPT, REFUSED);
    let is_refused = || {
        expect(wait_until(is_over), "a script goes on");
        let _ = libr9::path_remove(SAID);
        point(&[(300, 260, 4), (300, 260, 0)]);
        let end = libr9::nsec() + CLICK_MS * 1_000_000;
        while !has_script() && libr9::path_stat(SAID).is_err() {
            if libr9::nsec() > end {
                return false;
            }
            libr9::sleep(20);
        }
        wait_quietly(|| said().ends_with("ended \n")) && said() == "ended \n"
    };
    if !wait_long(is_refused) {
        libr9::eprintln!("the script said {:?}", said());
        expect(false, "every click is lost, or a menu is not refused");
    }
    regain_mouse(36);

    point(&[(300, 260, 2), (300, 260, 0)]);
    regain_mouse(42);

    for (name, wanted, y, x) in [("sweep", "200 200 51 31\n", 300, 44), ("pick", "1\n", 340, 46)] {
        let asker = libr9::fork(libr9::RFPROC | libr9::RFFDG);
        if let Ok(Forked::Child) = asker {
            capture("/boot/bin/cat", &[&format!("/mnt/{name}")], b"").expect_ok(wanted);
            libr9::exits("")
        }
        expect(asker.is_ok(), "no process to ask");
        point(&[(340, y, 0)]);
        screen.expect_all(&[(340, y, WHITE), (335, y, WHITE)]);
        match name {
            "sweep" => point(&[(250, 230, 4), (220, 210, 4), (200, 200, 0)]),
            _ => point(&[(43, 90, 4), (43, 90, 0)]),
        }
        expect(libr9::wait().is_ok_and(|ended| ended.status.is_empty()), name);
        expect_mouse(x);
    }

    write_file("/mnt/1/wctl", b"hide");
    expect(read_file("/mnt/hidden") == b"1 /boot/bin/cat\n", "the hidden windows");
    write_file("/mnt/1/wctl", b"unhide");

    let ours = processes();
    expect(ours.len() == PROCESSES, "wsys has too few processes");
    write_file(&format!("/proc/{}/ctl", ours[PROCESSES - 1]), b"kill");
    expect(wait_until(|| processes().len() == PROCESSES - 1), "the starter goes on");
    point(&[(300, 260, 4), (300, 260, 0)]);
    regain_mouse(45);

    write_file(&format!("/proc/{window}/ctl"), b"kill");
    expect(libr9::wait().is_ok(), "a listener is lost");
    expect(libr9::path_unmount(None, "/mnt").is_ok(), "no unmount");
    stop(0);
    let undone = libr9::path_unmount(Some(DIR), "/bin");
    expect(undone.is_ok(), "no unmount of the script");
    remove_all(&["/env/menucheck", SAID, TOLD, HEARD, SCRIPT, DIR]);
}

/// A menu that draws and reads nothing and never ends is ended by a click beside it, which `point` makes.
/// It comes though the variable for the number of its press has something else.
fn check_hung(screen: &Shown, point: &impl Fn(&[(usize, usize, u32)])) {
    point(&[(500, 300, 0)]);
    screen.expect_all(&[(501, 301, WHITE)]);
    expect(libr9::putenv(libr9::screen::PRESS, b"New\0Old").is_ok(), "no variable");
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            let args = ["-mw", "-r", "0", "0", "40", "40", "/boot/bin/sleep", "100000"];
            libr9::exec("/boot/bin/window", &args);
            libr9::fail("/boot/bin/window", libr9::last_error())
        }
        Ok(Forked::Parent(pid)) => {
            let is_asleep = || {
                let process = libr9::process(pid).ok().flatten();
                process.is_some_and(|process| process.name == "sleep")
            };
            expect(wait_until(is_asleep), "no menu that hangs");
            point(&[(200, 300, 1), (200, 300, 0)]);
            expect(wait_until(|| !is_asleep()), "a menu that hangs goes on");
            let ended = libr9::wait();
            let is_hung_up = ended.is_ok_and(|e| e.pid == pid && e.status == "hangup");
            expect(is_hung_up, "a menu that hangs did not end by a hangup");
        }
        Err(err) => libr9::fail("window", err),
    }
}

/// The program `menu`, at 500, 300, prints what a click at `place` chooses, and ends without an
/// error.  One that comes too soon after the items chooses nothing, so there are more.
fn check_menu(
    screen: &Shown,
    point: &impl Fn(&[(usize, usize, u32)]),
    place: (usize, usize),
    printed: &str,
) {
    point(&[(500, 300, 0)]);
    screen.expect_all(&[(501, 301, WHITE)]);
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            capture("/boot/bin/menu", &["one", "two words"], b"").expect_ok(printed);
            libr9::exits("")
        }
        Ok(Forked::Parent(pid)) => {
            screen.expect_all(&[(443, 271, menu::PAPER), (443, 328, menu::PAPER)]);
            point(&[(480, 280, 0)]);
            screen.expect_all(&[(443, 271, menu::CHOSEN_PAPER), (443, 328, menu::PAPER)]);
            let is_over = || {
                point(&[(place.0, place.1, 1), (place.0, place.1, 0)]);
                libr9::sleep(20);
                matches!(libr9::process(pid), Ok(None))
            };
            expect(wait_quietly(is_over), "a click does not end the menu");
            let is_ended = libr9::wait().is_ok_and(|ended| ended.status.is_empty());
            expect(is_ended, "menu");
            screen.expect_all(&[(443, 271, BACKGROUND)]);
        }
        Err(err) => libr9::fail("menu", err),
    }
}

/// Wait three times as long as [`wait_until`] does, for what takes a click that a slow machine may
/// come too late for.
fn wait_long(is_so: impl Fn() -> bool) -> bool {
    (0..3).any(|_| wait_until(&is_so))
}

/// Whether the script of a press runs.
fn has_script() -> bool {
    let all = libr9::processes().unwrap_or_default();
    all.iter().any(|process| process.name == "winmenu")
}

/// What the script said, if it has said it.
fn said() -> String {
    let is_there = libr9::path_stat(SAID).is_ok();
    String::from_utf8_lossy(&if is_there { read_file(SAID) } else { Default::default() }).into()
}

/// The messages of the mouse in the file `path`, if it is there: the places and the buttons,
/// with a comma before and after each.
fn mouse_of(path: &str) -> String {
    if libr9::path_stat(path).is_err() {
        return String::new();
    }
    let messages = read_file(path);
    let messages = String::from_utf8_lossy(&messages);
    let each = messages.split('m').skip(1).map(|message| {
        let mut words = message.split_ascii_whitespace();
        let mut next = || words.next().unwrap_or("");
        format!("{} {} {},", next(), next(), next())
    });
    core::iter::once(",".into()).chain(each).collect()
}
