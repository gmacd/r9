//! The check of what several processes use at once: one descriptor group, one name space, a
//! file server that is mounted there, and one pipe.  Each has its own files, mount point and
//! descriptors, and finds what it put there and not another's.

use super::harness::{expect, read_file, write_file};
use super::interrupt::child;
use super::notes::collect;
use super::segments::{attach, make, shut};
use super::*;
use alloc::format;
use libr9::File;

const MEMBERS: u64 = 8;
const ROUNDS: u64 = 4;

/// The binds of a member that wait for no server, and after how many it looks at the files.
const BINDS: usize = 2000;
const LOOK: usize = 20;

/// The programs that the members bind on.
const PLACES: [&str; MEMBERS as usize] = ["cat", "echo", "ls", "cp", "rm", "wc", "sed", "grep"];

/// The bytes of a member's file, more than one message to the server holds.
const LEN: usize = 12_000;

const NAME: &str = "shares";

/// Have the members run.  What goes into their pipe is all read, once.
pub fn check() {
    run("/boot/bin/ramfs", &["/tmp"], "");
    let named = make(NAME, size_of::<AtomicU64>());
    let Some(at) = attach(NAME, libr9::ORDWR) else { libr9::exits("selftest: no attach") };
    // SAFETY: the segment stays attached here and in all children, its start is that of a page,
    // and all use it as this.
    let unread = unsafe { AtomicU64::from_ptr(at.cast()) };
    let pipe = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
    for member in 0..MEMBERS {
        child(0, || {
            let [dir, place] = ["own", "at"].map(|name| format!("/tmp/{name}{member}"));
            for path in [&dir, &place] {
                let made = libr9::create(path, libr9::OREAD, libr9::DMDIR | 0o755);
                expect(made.is_some_and(libr9::close), "a directory was not made");
            }
            use_names(member as usize);
            for round in 1..=ROUNDS {
                let own = member * ROUNDS + round;
                use_files(own as u8, &dir, &place);
                use_pipes(own, &pipe, unread);
            }
            libr9::exits("")
        });
    }
    (0..MEMBERS).for_each(|_| collect(""));
    expect(unread.load(Ordering::Relaxed) == 0, "a record was lost or came twice");
    shut(named);
    ramfs::end();
}

/// Bind one file on another, where nobody else binds, over and over: the first is there after
/// the bind, and the other after the unmount, which fails when the bind was lost.  No walk to
/// them waits for a lock that sleeps, so that the members are at the mount table together.
fn use_names(member: usize) {
    let new = "/boot/bin/test";
    let old = format!("/boot/bin/{}", PLACES[member]);
    let qid =
        |path: &str| libr9::path_stat(path).unwrap_or_else(|err| libr9::fail(path, err)).qid.path;
    let own = [qid(new), qid(&old)];
    for count in 0..BINDS {
        let looks = count % LOOK == 0;
        libr9::path_bind(new, &old, libr9::MREPL).unwrap_or_else(|err| libr9::fail("bind", err));
        expect(!looks || qid(&old) == own[0], "a bind was lost");
        libr9::path_unmount(None, &old).unwrap_or_else(|err| libr9::fail("unmount", err));
        expect(!looks || qid(&old) == own[1], "a bind stayed");
    }
}

/// Write a file of `own` bytes in `dir`, and read it at `place`, where nobody else binds.
fn use_files(own: u8, dir: &str, place: &str) {
    let data = alloc::vec![own; LEN];
    write_file(&format!("{dir}/file"), &data);
    libr9::path_bind(dir, place, libr9::MREPL).unwrap_or_else(|err| libr9::fail("bind", err));
    let path = format!("{place}/file");
    expect(read_file(&path) == data, "a member read another's file");

    let mut start = [0; 8];
    let first = File::open(&path, libr9::OREAD).unwrap_or_else(|err| libr9::fail(&path, err));
    let second = first.dup().unwrap_or_else(|err| libr9::fail("dup", err));
    expect(first.close().is_ok(), "another closed the descriptor");
    let is_own = second.read(&mut start) == Ok(start.len()) && start == [own; 8];
    expect(is_own && second.close().is_ok(), "a descriptor names another's file");

    libr9::path_unmount(None, place).unwrap_or_else(|err| libr9::fail("unmount", err));
    expect(File::open(&path, libr9::OREAD).is_err(), "the bind stayed");
}

/// Send `own` through a pipe of the member's own, and then into the one of all, from which it
/// takes a record of anybody.  `unread` is the sum of what is in there.
fn use_pipes(own: u64, (from, to): &(File, File), unread: &AtomicU64) {
    let mut record = [0; 16];
    record[..8].copy_from_slice(&own.to_le_bytes());
    record[8..].copy_from_slice(&(!own).to_le_bytes());

    let (reader, writer) = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
    let mut found = [0; 16];
    expect(writer.write(&record).is_ok(), "a member can't write its pipe");
    expect(reader.read(&mut found) == Ok(16) && found == record, "a member has another's pipe");
    expect(reader.close().is_ok() && writer.close().is_ok(), "another closed the pipe");

    unread.fetch_add(own, Ordering::Relaxed);
    expect(to.write(&record).is_ok(), "the pipe of all is closed");
    expect(from.read(&mut found) == Ok(16), "a record came in parts");
    let [value, inverse] = [0, 8].map(|at| {
        found[at..at + 8].iter().rfold(0, |number: u64, &byte| number << 8 | u64::from(byte))
    });
    expect(value == !inverse, "a record is torn");
    unread.fetch_sub(value, Ordering::Relaxed);
}
