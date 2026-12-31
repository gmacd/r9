//! Whether each kind of user can save over a file with `cp`, `mv`, `ed` and `acme`, on a disk that is a
//! file in `/tmp`.  `selftest saves` runs only this, and prints a table; else only what is wrong is
//! printed, and at the end whether `acme` was among them.
//!
//! Of `acme` this has the calls that it makes for files, `user/acme/src/disk.rs` itself, and its session:
//! a file is opened, changed, and `Put` is swept over in the tag.  Only the window is left out.  It
//! needs a screen, and is passed over where there is none.

use alloc::{format, string::String, vec::Vec};

use acme::{Editor, Session, TextId};
use input::Pointer;
use libr9::screen::Pixels;
use libr9::{DMTMP, Dir, File, Stat, path_stat, path_wstat};

use crate::acmedisk::Disk;
use crate::harness::{capture, expect, read_file, remove_all, write_file};
use crate::scripts::in_child;

/// What the kernel says where there is no screen.
const NO_SCREEN: &str = "no screen";

/// What `selftest` is given to run only this.
pub const SAVES: &str = "saves";

const DISKFS: &str = "/boot/bin/diskfs";
const IMAGE: &str = "/tmp/saves.image";
const NEW: &str = "the new text\n";
const OWN: u64 = libr9::RFNAMEG | libr9::RFFDG | libr9::RFENVG;

/// Who saves, in what directory, and whether the file is replaced there: else it is written in place.
const CASES: [(&str, &str, &str, bool); 7] = [
    ("the owner", "ann", "own", true),
    ("one of the group", "bob", "group", true),
    ("somebody else", "zed", "open", true),
    ("none", "none", "open", true),
    ("one of the group", "bob", "closed", false),
    ("somebody else", "zed", "shut", false),
    ("none", "none", "shut", false),
];

/// The directories, all `ann`'s, with their modes and those of the files in them.
const DIRS: [(&str, u32, u32); 5] = [
    ("own", 0o755, 0o644),
    ("group", 0o775, 0o664),
    ("open", 0o777, 0o666),
    ("closed", 0o755, 0o664),
    ("shut", 0o755, 0o666),
];

const PROGRAMS: [&str; 5] = ["cp", "mv", "mv here", "ed", "acme"];

pub fn check(is_told: bool) {
    let has_screen = Pixels::open().map_or_else(|err| err != NO_SCREEN, |_| true);
    let is_done = |program: &str, is_replaced: bool| {
        (program != "mv here" || is_replaced) && (program != "acme" || has_screen)
    };
    write_file(IMAGE, b"");
    set(IMAGE, Stat { length: 1024 * 1024, ..Stat::unchanged() });
    capture(DISKFS, &["-f", IMAGE], b"").expect_ok("");
    let server = serve(&["-as", "saves", IMAGE]);
    mount(&server);
    make_files();
    let unmounted = libr9::path_unmount(None, "/mnt");
    unmounted.unwrap_or_else(|err| libr9::fail("/mnt", err));
    drop(server);
    wait_for_end();

    let server = serve(&["-s", "saves", IMAGE]);
    mount(&server);
    let mut wrong = 0;
    if is_told {
        libr9::println!("saves: who | directory | program | result");
    }
    for (who, user, dir, is_replaced) in CASES {
        for program in PROGRAMS {
            if !is_done(program, is_replaced) {
                continue;
            }
            let path = path_of(user, dir, program);
            let mode = path_stat(&path).unwrap_or_else(|err| libr9::fail(&path, err)).mode;
            in_child(OWN, || save(&server, user, &path, program, mode));
            let result = look(user, &path, mode, is_replaced);
            wrong += usize::from(result != "ok");
            if is_told || result != "ok" {
                libr9::println!("saves: {who} | {dir} | {program} | {result}");
            }
        }
    }
    for (dir, ..) in DIRS {
        let mut entries =
            Dir::open(&format!("/mnt/{dir}")).unwrap_or_else(|err| libr9::fail(dir, err));
        while let Some(entry) = entries.next_entry().unwrap_or_else(|err| libr9::fail(dir, err)) {
            if entry.name.contains(".~") {
                libr9::println!("saves: left: {dir}/{}", entry.name);
                wrong += 1;
            }
        }
    }
    let unmounted = libr9::path_unmount(None, "/mnt");
    unmounted.unwrap_or_else(|err| libr9::fail("/mnt", err));
    drop(server);
    wait_for_end();
    remove_all(&[IMAGE]);
    if is_told {
        libr9::println!("saves: {wrong} wrong");
    }
    expect(wrong == 0, "somebody can't save");
    let acme = if has_screen { "with acme" } else { "without acme, as there is no screen" };
    libr9::println!("saves: ok, {acme}");
}

fn path_of(user: &str, dir: &str, program: &str) -> String {
    format!("/mnt/{dir}/{user}.{}", program.replace(' ', ""))
}

fn set(path: &str, stat: Stat) {
    path_wstat(path, &stat).unwrap_or_else(|err| libr9::fail(path, err));
}

/// Start a server with `args`, and take what it posts.
fn serve(args: &[&str]) -> File {
    capture(DISKFS, args, b"").expect_ok("");
    let server = File::open("/srv/saves", libr9::ORDWR);
    remove_all(&["/srv/saves"]);
    server.unwrap_or_else(|err| libr9::fail("/srv/saves", err))
}

fn mount(server: &File) {
    let how = libr9::MREPL | libr9::MCREATE;
    libr9::path_mount(server, "/mnt", how, None).unwrap_or_else(|err| libr9::fail("/mnt", err));
}

/// Wait until the server that this process has started has ended.
fn wait_for_end() {
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let is_served = || {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        processes.iter().any(|process| process.name == "diskfs" && process.pid > own)
    };
    while is_served() {
        libr9::sleep(1);
    }
}

fn make_files() {
    let make_dir = |path: &str| {
        capture("/boot/bin/mkdir", &[path], b"").expect_ok("");
    };
    make_dir("/mnt/adm");
    write_file("/mnt/adm/users", b"1:dev::ann,bob\n");
    for (dir, perm, mode) in DIRS {
        let at = format!("/mnt/{dir}");
        make_dir(&at);
        for (_, user, _, is_replaced) in CASES.iter().filter(|(_, _, of, _)| *of == dir) {
            for program in PROGRAMS {
                if program == "mv here" && !is_replaced {
                    continue;
                }
                let path = path_of(user, dir, program);
                write_file(&path, b"old\n");
                set(&path, Stat { uid: "ann", gid: "dev", mode, ..Stat::unchanged() });
            }
        }
        let mode = libr9::DMDIR | perm;
        set(&at, Stat { uid: "ann", gid: "dev", mode, ..Stat::unchanged() });
    }
}

/// Be `user`, with a mount of their own, and save [`NEW`] in the file at `path`, which has the mode
/// `mode`.  What `mv` moves has that mode too, as only an owner can set another.
fn save(server: &File, user: &str, path: &str, program: &str, mode: u32) {
    let pixels = (program == "acme").then(Pixels::open);
    let changed =
        File::open("/dev/user", libr9::ORDWR).and_then(|file| file.write(user.as_bytes()));
    changed.unwrap_or_else(|err| libr9::fail(user, err));
    mount(server);
    let source = match program {
        "mv here" => format!("{path}.next"),
        _ => format!("/tmp/{user}.next"),
    };
    let make = || {
        let file = File::create(&source, libr9::OWRITE, mode)?;
        file.write(NEW.as_bytes())?;
        if file.stat()?.mode != mode {
            file.wstat(&Stat { mode, ..Stat::unchanged() })?;
        }
        file.close()
    };
    let script = format!(",d\na\n{NEW}.\nw\nq\n");
    let ran = match program {
        "ed" => capture("/boot/bin/ed", &["-", path], script.as_bytes()),
        "acme" => {
            let said = match pixels {
                Some(Ok(pixels)) => put(pixels, path),
                Some(Err(err)) => format!("no screen: {err}"),
                None => String::new(),
            };
            if !said.is_empty() {
                libr9::println!("  acme said: {}", said.trim_end());
            }
            return;
        }
        _ => {
            make().unwrap_or_else(|err: libr9::Error| libr9::fail(&source, err));
            let command = &program[..2];
            capture(&format!("/boot/bin/{command}"), &[&source, path], b"")
        }
    };
    if !ran.status.is_empty() || !ran.errors.is_empty() || !ran.output.is_empty() {
        let (output, errors) = (ran.output.trim_end(), ran.errors.trim_end());
        libr9::println!("  {program} said: {output} {errors} [{}]", ran.status);
    }
    let _ = libr9::path_remove(&source);
}

/// Open the file at `path` in an editor, change it, and do `Put` with button 2.  Returns what the
/// editor said.
fn put(pixels: Pixels, path: &str) -> String {
    let (width, height) = (pixels.screen().width, pixels.screen().height);
    let pid = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let mut disk = Disk::new(pixels, pid);
    let mut editor = Editor::new(2).unwrap_or_else(|_| libr9::fail("editor", "no memory".into()));
    editor.resize(width, height).unwrap_or_else(|_| libr9::fail("editor", "no memory".into()));
    let mut session = Session::new(editor, "/mnt".into());
    session.open(path, &mut disk);
    let Some(id) = session.editor.windows().last() else { return "no window".into() };
    let (tag, body) = (TextId::Tag(id), TextId::Body(id));
    let len = |session: &Session, text| session.editor.text(text).map_or(0, |text| text.len());
    let end = len(&session, body);
    let _ = session.editor.change(body, 0..end, NEW.as_bytes());
    let start = len(&session, tag);
    let _ = session.editor.change(tag, start..start, b"Put");
    let spot = |at| session.editor.spot(tag, at).ok().flatten();
    let (Some(from), Some(to)) = (spot(start), spot(start + 3)) else { return "no Put".into() };
    for ((x, y), buttons) in [(from, 0), (from, 2), (to, 2), (to, 0)] {
        session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut disk);
    }
    let mut said = String::new();
    let ids: Vec<_> = session.editor.windows().collect();
    for id in ids {
        let is_errors = session.editor.name(id).is_ok_and(|name| name.ends_with(b"/+Errors"));
        if is_errors {
            let end = len(&session, TextId::Body(id));
            let bytes = session.editor.bytes(TextId::Body(id), 0..end).unwrap_or_default();
            said += &String::from_utf8_lossy(bytes);
        }
    }
    said
}

/// What is wrong with the file at `path` after a save by `user`, or `ok`.
fn look(user: &str, path: &str, mode: u32, is_replaced: bool) -> String {
    let stat = match path_stat(path) {
        Ok(stat) => stat,
        Err(err) => return format!("LOST: {err}"),
    };
    let mut wrong = Vec::new();
    if read_file(path) != NEW.as_bytes() {
        wrong.push(String::from("NOT SAVED"));
    }
    if stat.mode & !DMTMP != mode {
        wrong.push(format!("mode {:o}", stat.mode));
    }
    if stat.mode & DMTMP != 0 {
        wrong.push("has the mark".into());
    }
    let owner = if is_replaced { user } else { "ann" };
    if stat.uid != owner || stat.muid != user {
        wrong.push(format!("owner {}, last changed by {}", stat.uid, stat.muid));
    }
    if wrong.is_empty() { "ok".into() } else { wrong.join(", ") }
}
