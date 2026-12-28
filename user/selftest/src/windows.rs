//! The checks of the window system: programs that know only a screen, in windows on top
//! of each other, and what the real screen has then.

use alloc::format;
use alloc::vec::Vec;

use libr9::screen::{PIXEL_LEN, Screen};
use libr9::{File, Forked, ORDWR, OREAD};

use super::harness::{capture, expect, read_file, write_file};

const BACKGROUND: u32 = 0xff30_4050;
const TOP_FRAME: u32 = 0xff40_80d0;
const FRAME: u32 = 0xff70_7880;
const WHITE: u32 = 0xffff_ffff;
const BLACK: u32 = 0xff00_0000;
const RED: u32 = 0xffff_0000;
const GREEN: u32 = 0xff00_ff00;
const GREY: u32 = 0xff40_4040;

/// How long a change may take to be on the screen, on a machine that is busy.
const PATIENCE_MS: i64 = 20_000;

/// A child that has a window of its own, in which a program has run and ended.
struct Holder {
    /// Takes a byte to have the child end, and its window with it.
    go: File,
    /// Says that the program has ended.
    done: File,
}

/// Run every check, on a machine with the screen `screen`.
///
/// The checks of name spaces have left something else on `/srv`.
pub fn check(screen: &Screen) {
    let posts = libr9::path_bind("#s", "/srv", libr9::MREPL | libr9::MCREATE);
    expect(posts.is_ok(), "no /srv");
    capture("/boot/bin/wsys", &[], b"").expect_ok("");
    let stripes = hold("-r 20 60 200 120 -l stripes", "/boot/bin/screentest", &[], false);
    let bar = hold("-r 340 60 200 100 -l bar", "/boot/bin/fbflip", &["40"], false);
    let copied = hold("-r 340 220 100 60 -l copied", "/boot/bin/fbflip", &["10"], true);
    for holder in [&stripes, &bar, &copied] {
        expect(holder.done.read(&mut [0; 8]) == Ok(2), "a program in a window failed");
    }
    let text = hold("-r 120 130 200 100 -l text", "/boot/bin/fbtext", &[], false);
    expect(text.done.read(&mut [0; 8]) == Ok(2), "text in a window failed");
    let place = ["-r", "10", "300", "200", "100", "/boot/bin/fbflip", "5"];
    let ran = capture("/boot/bin/window", &place, b"");
    expect(ran.status.is_empty() && ran.output.starts_with("fbflip: 5 frames"), "window");

    let screen = Shown { screen: *screen };
    screen.expect_all(&[
        (5, 5, BACKGROUND),
        (300, 50, BACKGROUND),
        (20, 60, WHITE),
        (30, 70, RED),
        (50, 70, GREEN),
        (19, 100, FRAME),
        (122, 132, BLACK),
        (119, 150, TOP_FRAME),
        (321, 200, TOP_FRAME),
        (345, 70, GREY),
        (345, 159, GREY),
        (341, 221, GREY),
        (338, 221, FRAME),
        (100, 350, BACKGROUND),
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
    screen.expect_all(&[
        (30, 70, BACKGROUND),
        (70, 70, RED),
        (59, 100, TOP_FRAME),
        (122, 132, 0xff00_00ff),
        (321, 200, FRAME),
    ]);
    write_file(&wctl, b"delete");
    screen.expect_all(&[(70, 70, BACKGROUND), (122, 132, BLACK)]);

    for Holder { go, done } in [stripes, bar, copied, text] {
        expect(go.write(b"x").is_ok(), "a holder ended");
        expect(done.read(&mut [0; 8]) == Ok(0), "a holder goes on");
        expect(libr9::wait().is_ok_and(|ended| ended.status.is_empty()), "a holder failed");
    }
    screen.expect_all(&[(122, 132, BACKGROUND), (345, 70, BACKGROUND)]);
    expect(libr9::path_unmount(None, "/mnt").is_ok(), "no unmount");
    stop();
    libr9::println!("windows: ok");
}

/// Kill the server, after which the screen is free and nothing can be mounted.
fn stop() {
    let all = libr9::processes().unwrap_or_default();
    let ours: Vec<_> = all.iter().filter(|process| process.name == "wsys").collect();
    expect(ours.len() == 2, "wsys is not two processes");
    write_file(&format!("/proc/{}/ctl", ours[0].pid), b"kill");
    let is_free = || File::open("/dev/fb", libr9::OWRITE).is_ok();
    expect(wait_until(is_free), "wsys has the screen after its end");
    let server = File::open("/srv/wsys", ORDWR);
    let mounted = server.and_then(|s| libr9::path_mount(&s, "/mnt", libr9::MREPL, None));
    expect(mounted.is_err(), "a mount of a server that is gone");
    expect(libr9::path_remove("/srv/wsys").is_ok(), "/srv/wsys stays");
}

/// Start a child with the window that `spec` describes, in which it runs `program`.  With
/// `is_far` the program cannot attach the window's memory, as on another machine.
fn hold(spec: &str, program: &str, args: &[&str], is_far: bool) -> Holder {
    let (Ok((go, wait)), Ok((done, say))) = (File::pipe(), File::pipe()) else {
        libr9::exits("selftest: no pipe")
    };
    match libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Ok(Forked::Parent(_)) => Holder { go, done },
        Ok(Forked::Child) => {
            drop((go, done));
            let server = File::open("/srv/wsys", ORDWR);
            let spec = format!("new {spec}");
            let mounted = server
                .and_then(|s| libr9::path_mount(&s, "/dev", libr9::MBEFORE, Some(&spec)))
                .and_then(|()| match is_far {
                    true => libr9::path_bind("/dev/null", "/dev/fbmem", libr9::MREPL),
                    false => Ok(()),
                });
            if let Err(err) = mounted {
                libr9::fail("a window", err)
            }
            let ran = capture(program, args, b"in a window\n");
            if !ran.status.is_empty() {
                libr9::exits(&ran.status)
            }
            let _ = say.write(b"ok");
            let _ = wait.read(&mut [0; 8]);
            libr9::exits("")
        }
        Err(err) => libr9::fail("a holder", err),
    }
}

/// The real screen, behind the window system's back.
struct Shown {
    screen: Screen,
}

impl Shown {
    /// Expect the pixels in `wanted`, as `x`, `y` and colour, to be there soon.
    #[track_caller]
    fn expect_all(&self, wanted: &[(usize, usize, u32)]) {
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
fn wait_until(is_so: impl Fn() -> bool) -> bool {
    let end = libr9::nsec() + PATIENCE_MS * 1_000_000;
    while !is_so() {
        if libr9::nsec() > end {
            return false;
        }
        nudge();
        libr9::sleep(20);
    }
    true
}

/// Open and close a tiny window in the corner of the screen, which takes a frame.
fn nudge() {
    let Ok(Forked::Child) = libr9::fork(libr9::RFPROC | libr9::RFNAMEG | libr9::RFNOWAIT) else {
        return;
    };
    if let Ok(server) = File::open("/srv/wsys", ORDWR) {
        let _ = libr9::path_mount(&server, "/mnt", libr9::MREPL, Some("new -r 0 0 1 1"));
    }
    libr9::exits("")
}
