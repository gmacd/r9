//! What `init` waits for before it ends all processes, so that each can do what it has to.
//!
//! The windows are deleted, which sends each program there a `hangup`, as when the user deletes
//! one.  The window of a shell that ended with `halt` stays until that shell is done, as a
//! `hangup` would cut it short.  A process of its own does this, since a window system that hangs
//! would hold `init`.  It tells the note groups of the windows' programs.  A program that has left
//! its group, as a server or a job of the shell does, isn't waited for, unless it said that it saves
//! something, as `acme` does.
//!
//! All have [`LIMIT`] together.  After [`WORD`] the console says who is still there, and so does a
//! window, as the console isn't on the screen.  From then on another `halt` ends the wait, one that
//! came earlier too.  It can be typed in that window, and at the console, which a process reads once
//! the first shell is gone or runs its `sigexit`.

use alloc::{format, string::String, vec::Vec};
use core::sync::atomic::Ordering;

use libr9::{Error, File, Forked, Process};

use crate::{ENDS, HALT, HALTING, HALTS};

/// How long the programs have, in nanoseconds, and when it is said that some still run.
const LIMIT: i64 = 10_000_000_000;
const WORD: i64 = 2_000_000_000;

/// How long it is from one look to the next, in milliseconds.
const LOOK_MS: u64 = 20;

/// The connection that the window system posts, and what it is asked for to get a window.
const POSTED: &str = "/srv/wsys";
const WINDOW: &str = "new -r 200 200 640 120 -l halt";

/// What is told in place of a group when no window is left but those of shells that are not done.
const ALL_TOLD: u64 = 0;

/// How `init` starts a process that it doesn't collect.
const HELPER: u64 = libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG | libr9::RFNOWAIT;

/// Wait for the shells of [`HALTING`] and the programs in windows, while `shell` is the first
/// shell.
pub fn await_programs(shell: u64) {
    let (began, halts) = (libr9::nsec(), HALTS.load(Ordering::Relaxed));
    let init = libr9::own_pid().unwrap_or(0);
    let mut windows = None;
    let mut said: Option<String> = None;
    let (mut has_window, mut has_reader) = (false, false);
    loop {
        if windows.is_none() {
            windows = Windows::end(init).ok();
        }
        let left = left(windows.as_mut());
        let passed = libr9::nsec() - began;
        let is_told = HALTS.load(Ordering::Relaxed) != halts;
        if windows.is_some() && left.as_ref().is_ok_and(Vec::is_empty) {
            return;
        }
        let left = left.unwrap_or_default();
        if passed > LIMIT || is_told && passed > WORD {
            let why = if passed > LIMIT { "" } else { "told again, " };
            for Process { pid, name, .. } in left {
                libr9::eprintln!("init: {why}no longer waits for process {pid}, {name}");
            }
            return;
        }
        if passed > WORD && !left.is_empty() {
            let said = said.get_or_insert_with(|| {
                let said = say(&left);
                said.lines().for_each(|line| libr9::println!("init: {line}"));
                said
            });
            if !has_window && windows.as_ref().is_some_and(|windows| windows.are_told) {
                has_window = true;
                let _ = start(|| read_window(said, init));
            }
            if !has_reader && (is_halting(shell) || libr9::has_ended(shell)) {
                has_reader = true;
                let _ = start(|| read_halts(&File::open("/dev/cons", libr9::OREAD)?, init));
            }
        }
        libr9::sleep(LOOK_MS);
    }
}

/// What is said of the processes that are `left`.
fn say(left: &[Process]) -> String {
    let names: Vec<_> =
        left.iter().map(|process| format!("{} {}", process.name, process.pid)).collect();
    let rest = (LIMIT - WORD) / 1_000_000_000;
    format!("waits up to {rest} s more for {}\ntype {HALT} to end the wait\n", names.join(", "))
}

/// The process that deletes the windows, and what it has told.
struct Windows {
    pid: u64,
    told: File,
    groups: Vec<u64>,
    are_told: bool,
}

impl Windows {
    /// Start to delete all windows.
    fn end(init: u64) -> Result<Windows, Error> {
        let (told, to) = File::pipe()?;
        let pid = start(|| delete_windows(&to, init))?;
        Ok(Windows { pid, told, groups: Vec::new(), are_told: false })
    }

    /// Take what was told, which is whole numbers of 8 bytes, each written at once.
    fn hear(&mut self) {
        let mut bytes = [0; 512];
        while self.told.stat().is_ok_and(|stat| stat.length > 0) {
            let len = self.told.read(&mut bytes).unwrap_or(0);
            for &number in bytes[..len].as_chunks::<8>().0 {
                match u64::from_le_bytes(number) {
                    ALL_TOLD => self.are_told = true,
                    group => self.groups.push(group),
                }
            }
            if len == 0 {
                return;
            }
        }
    }
}

/// Do `work` in a process of its own, and return its pid.
fn start(work: impl FnOnce() -> Result<(), Error>) -> Result<u64, Error> {
    match libr9::fork(HELPER)? {
        Forked::Parent(pid) => Ok(pid),
        Forked::Child => libr9::exits(work().err().as_ref().map_or("", Error::as_str)),
    }
}

/// The processes that are to end first and have not, or an error when they can't be listed.  Whether that which deletes the windows has
/// ended is asked before what it told is taken, as it tells before it ends.
fn left(windows: Option<&mut Windows>) -> Result<Vec<Process>, Error> {
    let mut deleting = None;
    let mut groups = &[][..];
    if let Some(windows) = windows {
        deleting = Some(windows.pid).filter(|&pid| !libr9::has_ended(pid));
        windows.hear();
        windows.are_told |= deleting.is_none();
        groups = &windows.groups;
    }
    let is_left = |process: &Process| {
        !process.is_broken()
            && (deleting == Some(process.pid)
                || is_halting(process.pid)
                || !groups.is_empty()
                    && group_of(process.pid).is_some_and(|own| groups.contains(&own)))
    };
    Ok(libr9::processes()?.into_iter().filter(is_left).collect())
}

fn is_halting(pid: u64) -> bool {
    HALTING.iter().any(|slot| slot.load(Ordering::Relaxed) == pid)
}

/// The note group of the process `pid`, if it is there and is no process of the kernel.
fn group_of(pid: u64) -> Option<u64> {
    libr9::file_number(&format!("/proc/{pid}/noteid")).ok().filter(|&group| group != 0)
}

/// Delete each window until there is none but that of [`read_window`], and tell the groups of
/// their programs.  A window has a line for each group, and stays while one of them is of a shell
/// that isn't done.  Lines that a read of the list has no room for have their turn when others are
/// gone.
fn delete_windows(to: &File, init: u64) -> Result<(), Error> {
    let posted = File::open(POSTED, libr9::ORDWR)?;
    libr9::path_mount(&posted, "/mnt", libr9::MREPL, None)?;
    drop(posted);
    let own = libr9::own_pid().ok().and_then(group_of);
    let (mut told, mut are_told, mut list) = (Vec::new(), false, [0; 4096]);
    loop {
        let len = File::open("/mnt/groups", libr9::OREAD)?.read(&mut list)?;
        let whole = list[..len].iter().rposition(|&byte| byte == b'\n').unwrap_or(0);
        let list = core::str::from_utf8(&list[..whole]).unwrap_or("");
        let pids = HALTING.iter().map(|slot| slot.load(Ordering::Relaxed));
        let busy: Vec<_> =
            pids.filter(|&pid| pid != 0 && !libr9::has_ended(pid)).filter_map(group_of).collect();
        let split = |line: &'_ str| {
            let (window, pid) = line.split_once(' ').unwrap_or((line, ""));
            (String::from(window), pid.parse().ok())
        };
        let lines: Vec<(String, Option<u64>)> = list.lines().map(split).collect();
        let is_busy = |group: Option<u64>| group.is_some_and(|group| busy.contains(&group));
        let (mut is_one_deleted, mut is_one_left) = (false, false);
        for (window, pid) in &lines {
            let group = pid.and_then(group_of);
            let is_own = group.is_some() && group == own;
            if is_own && *pid != Some(init) {
                continue;
            }
            is_one_left = true;
            if let Some(group) = group.filter(|group| !is_own && !told.contains(group)) {
                to.write(&group.to_le_bytes())?;
                told.push(group);
            }
            let mut same = lines.iter().filter(|(other, _)| other == window);
            if !same.any(|(_, pid)| is_busy(pid.and_then(group_of))) {
                is_one_deleted = true;
                let _ = File::open(&format!("/mnt/{window}/wctl"), libr9::OWRITE)
                    .and_then(|wctl| wctl.write(b"delete"));
            }
        }
        if !is_one_left {
            return Ok(());
        }
        if !is_one_deleted && !are_told {
            to.write(&ALL_TOLD.to_le_bytes())?;
            are_told = true;
        }
        libr9::sleep(LOOK_MS);
    }
}

/// Have a window that shows `said`, and read it.
fn read_window(said: &str, init: u64) -> Result<(), Error> {
    let posted = File::open(POSTED, libr9::ORDWR)?;
    libr9::path_mount(&posted, "/mnt", libr9::MREPL, Some(WINDOW))?;
    let control = File::open("/mnt/consctl", libr9::OWRITE)?;
    control.write(format!("notegroup {}", libr9::own_pid()?).as_bytes())?;
    let console = File::open("/mnt/cons", libr9::ORDWR)?;
    console.write(said.as_bytes())?;
    read_halts(&console, init)
}

/// Send [`HALT`] to the process `init` whenever a line of [`ENDS`] is typed at `console`.
fn read_halts(console: &File, init: u64) -> Result<(), Error> {
    let init = format!("/proc/{init}/note");
    let mut line = [0; 128];
    loop {
        match console.read(&mut line) {
            Ok(len) if ENDS.iter().any(|end| line[..len].trim_ascii() == end.as_bytes()) => {
                File::open(&init, libr9::OWRITE)?.write(HALT.as_bytes())?;
            }
            Ok(0) => drop(libr9::sleep(LOOK_MS)),
            Ok(_) => {}
            Err(err) if err.is_interrupted() => {}
            Err(err) => return Err(err),
        }
    }
}
