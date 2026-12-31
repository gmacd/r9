//! The first user program: it readies the machine for a user, and keeps a shell running
//! on the console.
//!
//! The kernel starts it with the console as its descriptors 0, 1 and 2, and with the devices
//! already in their places in the name space.  To that it adds the programs of the boot archive on
//! `/bin`, its files of `rc` on `/rc` and the scripts among them after the programs, its other
//! files on `/lib`, a `ramfs` on `/tmp`, and the variables of a user.  It also starts `usbd`, for
//! USB keyboards and mice.
//!
//! The first disk that has a file system is mounted on `/n/disk`, repaired first if the machine
//! stopped in the middle of a change.  The user's home is then on it, `/n/disk/usr/none`, and
//! outlasts the machine's work.  A disk that can only be read is taken when there is no other.
//! With such a one, or none, the home is `/tmp`.
//!
//! The boot archive may have only what starts the machine, with the rest on the disk.  So the
//! disk's `bin` and `lib`, where it has them, come after what `/bin` and `/lib` have already.
//!
//! The arguments of `init` are those of the boot that programs are to know, as `windows=no`, and
//! each becomes a variable.
//!
//! The shell is a login, so the profile sets its prompt and its functions, and starts the windows.
//! After several in a row that ended at once the next reads no profile, as that may be what ends
//! them.
//!
//! Each shell has a note group of its own, for which it takes the console's interrupt key,
//! and copies of the name space, the environment and the descriptors.  So what one does to
//! them, the next doesn't see.  When a shell ends another is started, after a pause if it
//! lived for less than a second, so one that ends at once doesn't keep the machine busy.
//! What a shell that ended left running goes on, and is nobody's child: the kernel frees
//! such a process when it ends.
//!
//! A shell that ends with `halt` ends the machine's work, and so does the note `halt` to `init`,
//! whose pid is in the variable `init`: that is for the shells that others have started, such as
//! those in windows.  The note can be `halt pid`.  Then that process, a shell that has something to
//! do as it ends, has some seconds for it, and so have the programs in windows, as [`waiting`]
//! says.  `shutdown` and `reboot` do the same, and the kernel then switches the machine off or
//! starts it again.  `init` ends every other process, and then itself, with
//! nothing left behind.  The servers of disks come last, and have time to end by themselves, so
//! that a disk is left in order.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod waiting;

use alloc::{format, string::String, vec::Vec};
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use libr9::{Dir, Error, File, Forked};

const SHELL: &str = "/bin/rc";

/// The status of a shell that couldn't be started.
const NO_SHELL: &str = "init: no shell";

/// The status that a shell ends with to stop the machine, and the note that does so too.
const HALT: &str = "halt";

/// The same, where the kernel then does more: it switches the machine off, or starts it again.
const ENDS: [&str; 3] = [HALT, "shutdown", "reboot"];

/// Which of [`ENDS`] was asked for first, counted from 1, or 0 before that.  A later one only ends
/// a wait.
static END: AtomicU64 = AtomicU64::new(0);

/// Whether the note [`HALT`] has come, and whether the machine's work ends already.
static IS_HALTED: AtomicBool = AtomicBool::new(false);
static IS_ENDING: AtomicBool = AtomicBool::new(false);

/// How many such notes have come.
static HALTS: AtomicU64 = AtomicU64::new(0);

/// The process that [`run`] started last, which is the shell once the first one runs.
static STARTED: AtomicU64 = AtomicU64::new(0);

/// The processes that such notes name, and 0 where there is none.  More are not waited for.
static HALTING: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];

/// How long, in milliseconds, such a note that came just before a wait began goes unseen.
const HALT_MS: u64 = 100;

/// What the name space gets of the boot archive: a directory, where it goes, and how.
const BINDS: [(&str, &str, u64); 4] = [
    ("/boot/bin", "/bin", libr9::MREPL),
    ("/boot/rc", "/rc", libr9::MREPL),
    ("/rc/bin", "/bin", libr9::MAFTER),
    ("/boot/lib", "/lib", libr9::MREPL),
];

/// The variables of a shell but `home`, whose elements a `\x01` separates.
const VARIABLES: [(&str, &str); 3] =
    [("path", ".\x01/bin"), ("user", "none"), ("service", "terminal")];

/// Where the disk is mounted, and the directories on it that lead to the user's home.
const DISK: &str = "/n/disk";
const HOMES: [&str; 2] = ["/n/disk/usr", "/n/disk/usr/none"];

/// The directories of the disk that go behind others.
const DISK_BINDS: [(&str, &str); 2] = [("/n/disk/bin", "/bin"), ("/n/disk/lib", "/lib")];

/// The files that name the build of the boot archive and of the disk's programs, where the
/// two were made to go together.
const BUILDS: [&str; 2] = ["/boot/lib/build", "/n/disk/lib/build"];

/// The home without a disk.
const NO_DISK_HOME: &str = "/tmp";

/// The program that serves a disk, and the name in `/srv` that `init` gives its connection
/// until that is mounted.
const DISKFS: &str = "diskfs";
const POST: &str = "initdisk";

/// The bits of a file's mode that let anyone write it.
const WRITE: u32 = 0o222;

/// The partition that is all of a disk.
const WHOLE: &str = "data";

/// The partition that has the files of the machine's firmware, and no file system of r9's.
const FIRMWARE: &str = "boot";

/// How long the servers of disks have to end at a halt, in nanoseconds.  That is far more than
/// one needs, as a server that is killed at work leaves a disk to repair.
const SERVER_LIMIT: i64 = 15_000_000_000;

/// How often a shell that can't be started is tried again, as memory may be short, and how
/// many that end at once are enough to do without a profile.
const TRIES: usize = 5;

/// How long a shell lives, in nanoseconds, if it is no trouble to start the next at once.
const LONG_ENOUGH: i64 = 1_000_000_000;

/// How long `init` waits before it does again what went wrong, in milliseconds.
const PAUSE_MS: u64 = 1000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let _ = libr9::on_note(handle);
    set_up();
    libr9::println!("init: starting rc");
    let (mut failures, mut short_lives) = (0, 0);
    while !IS_HALTED.load(Ordering::Relaxed) {
        let start = libr9::nsec();
        let has_profile = short_lives < TRIES;
        if !has_profile {
            libr9::println!("init: starting rc without a profile");
        }
        let flags = if has_profile { "-il" } else { "-i" };
        let ended = run(SHELL, &[flags], libr9::RFNOTEG | libr9::RFENVG | libr9::RFNAMEG);
        let is_missing = ended.as_ref().is_ok_and(|status| status == NO_SHELL);
        failures = if is_missing { failures + 1 } else { 0 };
        match ended.as_deref() {
            Ok(status) if ask_end(status) => break,
            Ok(NO_SHELL) if failures == TRIES => libr9::exits(NO_SHELL),
            Ok(NO_SHELL) => {}
            Ok("") => libr9::println!("init: rc ended"),
            Ok(status) => libr9::println!("init: rc ended: {status}"),
            Err(err) => libr9::eprintln!("init: {SHELL}: {err}"),
        }
        if libr9::nsec() - start < LONG_ENOUGH {
            short_lives += 1;
            libr9::sleep(PAUSE_MS);
        } else {
            short_lives = 0;
        }
    }
    IS_ENDING.store(true, Ordering::Relaxed);
    libr9::alarm(0);
    waiting::await_programs(STARTED.load(Ordering::Relaxed));
    let halted = libr9::nsec();
    let mut is_late = false;
    while !end_all(is_late).unwrap_or_else(|err| {
        libr9::eprintln!("init: {HALT}: {err}");
        false
    }) {
        if !is_late && libr9::nsec() - halted > SERVER_LIMIT {
            is_late = true;
            libr9::eprintln!("init: a disk's server did not end");
        }
        libr9::sleep(1);
    }
    let end = (END.load(Ordering::Relaxed) as usize).saturating_sub(1);
    libr9::exits(&format!("init: {}", ENDS[end]))
}

/// Whether `word` is one of [`ENDS`].  If none was asked for before, it is what the machine's work
/// ends with.
fn ask_end(word: &str) -> bool {
    let Some(at) = ENDS.iter().position(|end| *end == word) else { return false };
    let _ = END.compare_exchange(0, at as u64 + 1, Ordering::Relaxed, Ordering::Relaxed);
    true
}

/// Handle a note.  None ends `init`.  A note doesn't end a wait that begins after it, so once
/// one of [`ENDS`] has come an alarm ends each, until `init` ends the machine's work.
fn handle(note: &str) -> bool {
    let mut words = note.split_ascii_whitespace();
    let kind = words.next().unwrap_or("");
    let is_end = ask_end(kind);
    if is_end {
        if let Some(pid) = words.next().and_then(|pid| pid.parse().ok())
            && let Some(slot) = HALTING.iter().find(|slot| slot.load(Ordering::Relaxed) == 0)
        {
            slot.store(pid, Ordering::Relaxed);
        }
        HALTS.fetch_add(1, Ordering::Relaxed);
        IS_HALTED.store(true, Ordering::Relaxed);
    }
    let is_unseen = IS_HALTED.load(Ordering::Relaxed) && !IS_ENDING.load(Ordering::Relaxed);
    if is_unseen && (is_end || kind == "alarm") {
        libr9::alarm(HALT_MS);
    }
    true
}

/// Make the name space and the environment.  What fails is reported, and a shell without
/// it is better than none.
fn set_up() {
    for (new, old, how) in BINDS {
        if let Err(err) = libr9::path_bind(new, old, how) {
            libr9::report(new, err);
        }
    }
    match run("/bin/ramfs", &["/tmp"], 0) {
        Ok(status) if status.is_empty() => {}
        Ok(status) => libr9::eprintln!("init: /tmp: {status}"),
        Err(err) => libr9::report("/tmp", err),
    }
    match run("/bin/usbd", &[], 0) {
        Ok(status) if status.is_empty() => {}
        Ok(status) => libr9::eprintln!("init: usbd: {status}"),
        Err(err) => libr9::report("usbd", err),
    }
    let mounted = mount_disk();
    if let Ok(Some(_)) = mounted {
        add_disk();
    } else if File::open(BUILDS[0], libr9::OREAD).is_ok() {
        libr9::eprintln!("init: no disk with the other programs: only those in /boot/bin");
    }
    let is_writable = mounted.map(|mounted| mounted == Some(true));
    let home = match is_writable.and_then(|is_writable| is_writable.then(make_home).transpose()) {
        Ok(home) => home.unwrap_or(NO_DISK_HOME),
        Err(err) => {
            libr9::report(DISK, err);
            NO_DISK_HOME
        }
    };
    let pid = libr9::own_pid().map_or(String::new(), |pid| format!("{pid}"));
    let of_boot = libr9::args().skip(1).filter_map(|argument| argument.split_once('='));
    let own = [("home", home), ("init", &pid)];
    for (name, value) in VARIABLES.into_iter().chain(own).chain(of_boot) {
        if let Err(err) = libr9::putenv(name, value.as_bytes()) {
            libr9::report(name, err);
        }
    }
}

/// Put the directories of the mounted disk in their places, and say if its programs are of
/// another build than the boot archive.
fn add_disk() {
    for (new, old) in DISK_BINDS {
        let is_there = libr9::path_stat(new).is_ok_and(|stat| stat.mode & libr9::DMDIR != 0);
        if is_there && let Err(err) = libr9::path_bind(new, old, libr9::MAFTER) {
            libr9::report(new, err);
        }
    }
    let [ours, disks] = BUILDS.map(|path| {
        let mut text = [0; 64];
        let len = File::open(path, libr9::OREAD).and_then(|file| file.read(&mut text));
        len.ok().map(|len| (len, text))
    });
    if ours.is_some() && disks.is_none() {
        libr9::eprintln!("init: the disk has none of the other programs");
    } else if ours.is_some() && ours != disks {
        libr9::eprintln!("init: the programs on the disk are of another build");
    }
}

/// Mount the first disk that has a file system, and return whether it can be written, if there is
/// one.  What is wrong with the others is reported.
fn mount_disk() -> Result<Option<bool>, Error> {
    let post = format!("/srv/{POST}");
    let mount = || {
        let server = File::open(&post, libr9::ORDWR);
        let _ = libr9::path_remove(&post);
        libr9::path_mount(&server?, DISK, libr9::MREPL | libr9::MCREATE, None)
    };
    for data in partitions()? {
        let status = run(&format!("/bin/{DISKFS}"), &["-a", "-r", "-s", POST, &data], 0)?;
        if !status.is_empty() {
            continue;
        }
        match mount() {
            Ok(()) => {
                let is_writable = is_writable(&data);
                let note = if is_writable { "" } else { ", only read, so $home is in memory" };
                libr9::println!("init: {data} is on {DISK}{note}");
                return Ok(Some(is_writable));
            }
            Err(err) => libr9::report(&data, err),
        }
    }
    Ok(None)
}

/// Whether the file at `path` can be written, by its mode.
fn is_writable(path: &str) -> bool {
    libr9::path_stat(path).is_ok_and(|stat| stat.mode & WRITE != 0)
}

/// The files that may have a file system, of all disks, those that can be written first.  A disk
/// that something is wrong with is reported and has none.
fn partitions() -> Result<Vec<String>, Error> {
    let mut files = Vec::new();
    for disk in Dir::open("#S")?.read_all()? {
        let dir = format!("/dev/{}", disk.name);
        match disk_partitions(&dir) {
            Ok(partitions) => files.extend(partitions),
            Err(err) => libr9::report(&dir, err),
        }
    }
    files.sort_by_key(|file| !is_writable(file));
    Ok(files)
}

/// Give the kernel the partition table of the disk whose directory is `dir`, and return its
/// partitions but [`FIRMWARE`], or all of the disk when it has no table.  When the table can't be
/// read there may be partitions all the same.  Then to repair the whole disk could destroy them,
/// so that is an error.
fn disk_partitions(dir: &str) -> Result<Vec<String>, Error> {
    let data = format!("{dir}/{WHOLE}");
    let control = File::open(&format!("{dir}/ctl"), libr9::OWRITE)?;
    if !run_to("/bin/prep", &["-p", &data], 0, Some(&control))?.is_empty() {
        return Err("not used, as its partitions are not known".into());
    }
    let names = Dir::open(dir)?.read_all()?.into_iter().map(|file| file.name);
    let is_part = |name: &String| ![WHOLE, "ctl"].contains(&&name[..]);
    let parts: Vec<_> = names.filter(is_part).collect();
    if parts.is_empty() {
        return Ok(alloc::vec![data]);
    }
    Ok(parts.iter().filter(|name| *name != FIRMWARE).map(|name| format!("{dir}/{name}")).collect())
}

/// Make the user's home on the disk, if it isn't there.  Something else of its name is an
/// error.
fn make_home() -> Result<&'static str, Error> {
    for dir in HOMES {
        match libr9::path_stat(dir) {
            Ok(stat) if stat.mode & libr9::DMDIR != 0 => {}
            Ok(_) => return Err("not a directory".into()),
            Err(_) => drop(File::create(dir, libr9::OREAD, libr9::DMDIR | 0o775)?),
        }
    }
    Ok(HOMES[HOMES.len() - 1])
}

/// Run the program at `path` in a child made with `flags`, and return its status, which
/// is [`NO_SHELL`] if the program could not be started, or [`HALT`], without a wait for its end,
/// once that note has come.
fn run(path: &str, args: &[&str], flags: u64) -> Result<String, Error> {
    run_to(path, args, flags, None)
}

/// Do as [`run`] does, with what the program prints going to `output`, or to the console.
fn run_to(path: &str, args: &[&str], flags: u64, output: Option<&File>) -> Result<String, Error> {
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG | flags)? {
        Forked::Child => {
            if let Some(Err(err)) = output.map(|output| output.dup_to(1)) {
                libr9::fail(path, err);
            }
            libr9::exec(path, args);
            libr9::report(path, libr9::last_error());
            libr9::exits(NO_SHELL)
        }
        Forked::Parent(pid) => pid,
    };
    STARTED.store(pid, Ordering::Relaxed);
    loop {
        if IS_HALTED.load(Ordering::Relaxed) {
            return Ok(HALT.into());
        }
        match libr9::wait() {
            Ok(ended) if ended.pid == pid => return Ok(ended.status),
            Err(err) if err != "interrupted" => return Err(err),
            _ => {}
        }
    }
}

/// Unmount `/tmp` and the disk, take away what is posted in `/srv`, and kill every process but
/// this one and the kernel's, which can't be.  All that is on the places of [`DISK_BINDS`] goes, as
/// the disk's directories may have other names by now.  Return whether there was none.  The servers
/// of disks that still run are only waited for, unless `is_late`.
fn end_all(is_late: bool) -> Result<bool, Error> {
    let _ = libr9::path_unmount(None, "/tmp");
    for (_, old) in DISK_BINDS {
        let _ = libr9::path_unmount(None, old);
    }
    let _ = libr9::path_unmount(None, DISK);
    for posted in Dir::open("/srv")?.read_all()? {
        let _ = libr9::path_remove(&format!("/srv/{}", posted.name));
    }
    let own = libr9::own_pid()?;
    let others = libr9::processes()?.into_iter().filter(|process| process.pid != own);
    let is_there = |pid| !kill(pid).is_err_and(|err| err != "interrupted");
    let is_spared =
        |process: &libr9::Process| process.name == DISKFS && !process.is_broken() && !is_late;
    Ok(others.filter(|process| is_spared(process) || is_there(process.pid)).count() == 0)
}

fn kill(pid: u64) -> Result<(), Error> {
    File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE)?.write(b"kill")
}
