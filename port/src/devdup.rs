//! The descriptor device `#d`: Plan 9's `dup(3)`, a flat directory with two
//! files for each open descriptor `n` of the process that uses the device.
//!
//! Opening `n` gives the Chan the descriptor holds, as `dup` does, when that
//! Chan's mode allows the access asked for.  The new descriptor shares the
//! Chan, and so its offset and its mode, with the old one.
//!
//! `nctl` reads as one line of four fields with a space between: the
//! descriptor, how it is open, as `r`, `w` or `rw`, the letter of its device,
//! and the name the file was reached by.  Plan 9's line has the file's qid,
//! offset and I/O unit too.
//!
//! The device keeps no state.  Every call looks in the group of the process
//! that makes it, so a Chan on `#d`, open or not, shows another process its
//! own descriptors, and a qid stands for a number and not for the file the
//! descriptor holds.

use alloc::sync::Arc;

use crate::chan::{Chan, NAME_LEN, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADFD, ERR_NOENT};
use crate::fd::{FdGroup, NFD};
use crate::syscall::OREAD;

/// The descriptor device.
pub struct Dup;

/// The qid path of the device's root; the files' are above it.
const ROOT_PATH: u64 = 0;

/// The most bytes a line of an `nctl` file holds.
const LINE_MAX: usize = "63 rw c ".len() + NAME_LEN + "\n".len();

/// The name of each descriptor's `nctl` file, with two digits for `n`.
static NAMES: [[u8; 5]; NFD] = names();

/// The names in [`NAMES`].
const fn names() -> [[u8; 5]; NFD] {
    const { assert!(NFD <= 100) };
    let mut names = [*b"00ctl"; NFD];
    let mut fd = 0;
    while fd < NFD {
        names[fd][0] += (fd / 10) as u8;
        names[fd][1] += (fd % 10) as u8;
        fd += 1;
    }
    names
}

/// One file of the directory: `n`, or with `is_ctl` `nctl`, for the
/// descriptor `n` that is `fd`.
#[derive(Clone, Copy)]
struct File {
    fd: usize,
    is_ctl: bool,
}

impl File {
    /// The file `chan`, which is not the directory, names.
    fn of(chan: &Chan) -> File {
        File::at(chan.qid())
    }

    /// The file `qid`, which is not the directory's, is of.
    fn at(qid: Qid) -> File {
        let n = qid.path - ROOT_PATH - 1;
        File { fd: (n / 2) as usize, is_ctl: n % 2 == 1 }
    }

    /// The qid of the file.
    fn qid(self) -> Qid {
        let path = ROOT_PATH + 1 + 2 * self.fd as u64 + u64::from(self.is_ctl);
        Qid { path, version: 0, ty: 0 }
    }

    /// The name of the file.
    fn name(self) -> &'static str {
        let start = usize::from(self.fd < 10);
        let end = if self.is_ctl { 5 } else { 2 };
        core::str::from_utf8(&NAMES[self.fd][start..end]).unwrap_or("")
    }

    /// The Chan the running process's descriptor holds.
    fn held(self) -> crate::Result<Arc<Chan>> {
        group()?.get(self.fd as u64)
    }

    /// Write the line `nctl` reads as into `line` and return its length.
    fn write_line(self, line: &mut [u8; LINE_MAX]) -> crate::Result<usize> {
        let held = self.held()?;
        let access = match (held.check_readable(), held.check_writable()) {
            (Ok(()), Ok(())) => "rw",
            (Ok(()), _) => "r",
            _ => "w",
        };
        let number = File { is_ctl: false, ..self }.name();
        let letter = [dev::DEVICES[held.dev()].letter];
        let mut len = 0;
        for (field, end) in [
            (number.as_bytes(), b' '),
            (access.as_bytes(), b' '),
            (&letter, b' '),
            (held.name(), b'\n'),
        ] {
            line[len..len + field.len()].copy_from_slice(field);
            line[len + field.len()] = end;
            len += field.len() + 1;
        }
        Ok(len)
    }
}

/// The running process's descriptor group.
fn group() -> crate::Result<Arc<FdGroup>> {
    crate::proc::current_fds().ok_or(ERR_BADFD)
}

/// The files of the directory, for the descriptors open now.
fn files() -> crate::Result<impl Iterator<Item = File>> {
    let in_use = group()?.in_use();
    let open = (0..NFD).filter(move |&fd| in_use[fd]);
    Ok(open.flat_map(|fd| [false, true].map(|is_ctl| File { fd, is_ctl })))
}

/// The qid of the device's root, the directory of the descriptors.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

impl Dev for Dup {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(dev::ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = files()?.find(|file| file.name().as_bytes() == elem);
        found.map(|file| file.qid().into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let name = if chan.qid().is_dir() {
            let name = crate::devroot::last_component(chan.name());
            core::str::from_utf8(name).map_err(|_| ERR_NOENT)?
        } else {
            let file = File::of(chan);
            file.held()?;
            file.name()
        };
        dev::record_of(dev::DUP, chan.qid(), name).encode(buf)
    }

    /// What can be done with `n` is what the descriptor was opened for.
    fn perm(&self, qid: Qid) -> u32 {
        if qid.is_dir() {
            return 0o555;
        }
        let file = File::at(qid);
        let held = if file.is_ctl { None } else { file.held().ok() };
        let write = held.as_ref().is_some_and(|held| held.check_writable().is_ok());
        let read = file.is_ctl || held.is_some_and(|held| held.check_readable().is_ok());
        (u32::from(read) * 0o400) | (u32::from(write) * 0o200)
    }

    /// Open `n` as [`Chan::check_access`] allows, which leaves the file as it
    /// is when a truncation is asked for, and the rest to read only.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        let file = File::of(&chan);
        let held = file.held()?;
        if !file.is_ctl {
            held.check_access(mode)?;
            return Ok(held);
        }
        if mode == OREAD { Ok(chan) } else { Err(ERR_BADARG) }
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            let children = files()?.map(|file| (file.qid(), file.name(), 0));
            return dev::read_records_with_len(dev::DUP, offset, buf, children);
        }
        let mut line = [0u8; LINE_MAX];
        let len = File::of(chan).write_line(&mut line)?;
        let start = usize::try_from(offset).unwrap_or(len).min(len);
        let n = buf.len().min(len - start);
        buf[..n].copy_from_slice(&line[start..start + n]);
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use std::format;
    use std::string::String;
    use std::sync::MutexGuard;
    use std::vec::Vec;

    use super::*;
    use crate::arch::preempt_after;
    use crate::chan::tests::{closes, masked_closes};
    use crate::dev::ERR_BADUSE;
    use crate::proc::{lock_for_test, run_for_test};
    use crate::syscall::{OEXEC, ORCLOSE, ORDWR, OTRUNC, OWRITE};

    /// An open Chan of the counting device named `/file`.
    fn file(mode: u64) -> Arc<Chan> {
        let qid = Qid { path: 1, version: 0, ty: 0 };
        Chan::new_open(dev::COUNTING, qid, b"/file", mode).expect("there is memory")
    }

    /// A process, running, with a group that holds an open file of each of
    /// `modes`.
    fn setup(modes: &[u64]) -> (MutexGuard<'static, ()>, Arc<FdGroup>) {
        let guard = lock_for_test();
        crate::proc::reset_for_test();
        let group = run_for_test("p");
        for &mode in modes {
            group.alloc(&file(mode), false).expect("a free slot");
        }
        (guard, group)
    }

    fn root() -> Arc<Chan> {
        Chan::new(dev::DUP, root_qid(), b"/fd").expect("there is memory")
    }

    fn walk(name: &str) -> crate::Result<Arc<Chan>> {
        dev::walk(&root(), name.as_bytes(), format!("/fd/{name}").as_bytes())
    }

    fn open(name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(walk(name)?, mode)
    }

    /// What a read of at most `max` bytes at `offset` gives, as text.
    fn read(chan: &Chan, offset: u64, max: usize) -> crate::Result<String> {
        let mut buf = [0u8; 2 * LINE_MAX];
        let n = dev::read(chan, offset, &mut buf[..max])?;
        Ok(String::from_utf8(buf[..n].to_vec()).expect("text"))
    }

    /// The names a read of the directory `dir` lists.
    fn listing(dir: &Chan) -> Vec<String> {
        let mut buf = [0u8; 8192];
        let n = dev::read(dir, 0, &mut buf).expect("the directory reads");
        let (mut rest, mut names) = (&buf[..n], Vec::new());
        while !rest.is_empty() {
            let stat = ninep::Stat::decode(rest).expect("a record");
            assert_eq!(stat.qid, walk(stat.name).expect("it is there").qid());
            names.push(stat.name.into());
            rest = &rest[ninep::record_len(rest).expect("a size")..];
        }
        names
    }

    /// The directory has two files for each open descriptor, by a number with
    /// no zeros before it, and no others, and each has a qid of its own.
    #[test]
    fn the_directory_lists_the_open_descriptors() {
        let (_guard, group) = setup(&[OREAD; NFD]);
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let all: Vec<_> = (0..NFD).flat_map(|fd| [format!("{fd}"), format!("{fd}ctl")]).collect();
        assert_eq!(listing(&dir), all);
        let mut paths: Vec<_> =
            all.iter().map(|name| walk(name).expect("it is there").qid().path).collect();
        paths.sort();
        paths.dedup();
        assert_eq!(paths.len(), all.len());

        for fd in (0..NFD as u64).filter(|fd| ![1, 12].contains(fd)) {
            group.close(fd).expect("it closes");
        }
        assert_eq!(listing(&dir), ["1", "1ctl", "12", "12ctl"]);
        for gone in ["0", "0ctl", "01", "01ctl", "1ct", "ctl", "", "64", "+1"] {
            assert_eq!(walk(gone).err(), Some(ERR_NOENT));
        }
        assert_eq!(dev::open(root(), OWRITE).err(), Some(ERR_BADARG));
    }

    /// The directory reads in pieces, a whole record at a time.
    #[test]
    fn the_directory_reads_in_pieces() {
        let (_guard, _group) = setup(&[OREAD, OREAD]);
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let mut buf = [0u8; 80];
        for want in ["0", "0ctl", "1", "1ctl"] {
            let n = dir.read_next(&mut buf).expect("it reads");
            assert_eq!(ninep::Stat::decode(&buf[..n]).expect("one record").name, want);
        }
        assert_eq!(dir.read_next(&mut buf), Ok(0));
        assert_eq!(dir.read_at(0, &mut [0u8; 8]), Err(ninep::ERR_SHORT));
    }

    /// An open of a descriptor that holds a directory gives that directory's
    /// Chan, where its reads have come to, and opens nothing again: a plain
    /// one, a union, and the device's own.
    #[test]
    fn an_open_shares_a_directory() {
        use crate::chan::tests::{child_names, opens};

        let (_guard, group) = setup(&[]);
        let member = |path| {
            let qid = Qid { path, version: 0, ty: QTDIR };
            Some(Chan::new(dev::COUNTING, qid, b"member").expect("there is memory"))
        };
        let mut members = [const { None }; crate::namespace::NUNION];
        (members[0], members[1]) = (member(1), member(2));
        let union = Chan::of_union(members, b"/bin").expect("there is memory");
        let plain = member(3).expect("a directory");
        let next = |dir: &Chan| {
            let mut buf = [0u8; 80];
            let n = dir.read_next(&mut buf).expect("it reads");
            String::from(ninep::Stat::decode(&buf[..n]).expect("one record").name)
        };
        let [a1, b1] = child_names(1);
        let [a3, b3] = child_names(3);
        for (fd, dir, first, second) in
            [("0", plain, a3, b3), ("1", union, a1, b1), ("2", root(), "0".into(), "0ctl".into())]
        {
            let dir = dev::open(dir, OREAD).expect("the directory opens");
            group.alloc(&dir, false).expect("a free slot");
            assert_eq!(next(&dir), first);
            let before = (opens(), closes());
            let shared = open(fd, OREAD).expect("it opens");
            assert!(Arc::ptr_eq(&shared, &dir));
            assert_eq!(next(&shared), second);
            assert_eq!(open(fd, OWRITE).err(), Some(ERR_BADUSE));
            drop(shared);
            assert_eq!((opens(), closes()), before);
        }
    }

    /// An open of `n` gives the very Chan the descriptor holds, for no more
    /// than its mode allows.  The device's own file is never closed.
    #[test]
    fn an_open_shares_the_descriptors_chan() {
        let (_guard, group) = setup(&[OREAD, OWRITE, ORDWR]);
        let before = closes();
        for (name, mode, err) in [
            ("0", OREAD, None),
            ("0", OWRITE, Some(ERR_BADUSE)),
            ("0", ORDWR, Some(ERR_BADUSE)),
            ("0", OREAD | OTRUNC, Some(ERR_BADUSE)),
            ("1", OWRITE | OTRUNC, None),
            ("1", OREAD, Some(ERR_BADUSE)),
            ("2", OREAD, None),
            ("2", OWRITE, None),
            ("2", ORDWR, None),
            ("2", OEXEC, Some(ERR_BADARG)),
            ("2", OREAD | ORCLOSE, Some(ERR_BADARG)),
        ] {
            let held = group.get(name.parse().expect("a number")).expect("it is open");
            let opened = open(name, mode);
            assert_eq!(opened.as_ref().err(), err.as_ref(), "{name} {mode}");
            assert!(opened.is_ok_and(|opened| Arc::ptr_eq(&opened, &held)) == err.is_none());
        }
        assert_eq!(group.get(2).expect("it is open").mode(), Some(ORDWR));
        assert_eq!(closes(), before);
    }

    /// `nctl` gives the descriptor's line, whole or in pieces, and opens to
    /// read only.  The longest name fits.
    #[test]
    fn a_ctl_file_describes_the_descriptor() {
        let (_guard, group) = setup(&[OREAD, OWRITE | ORCLOSE, ORDWR, OEXEC]);
        for (name, line) in [
            ("0ctl", "0 r t /file\n"),
            ("1ctl", "1 w t /file\n"),
            ("2ctl", "2 rw t /file\n"),
            ("3ctl", "3 r t /file\n"),
        ] {
            let ctl = open(name, OREAD).expect("it opens");
            assert_eq!(read(&ctl, 0, 100).as_deref(), Ok(line));
            assert_eq!(read(&ctl, 0, 3).as_deref(), Ok(&line[..3]));
            assert_eq!(read(&ctl, 3, 100).as_deref(), Ok(&line[3..]));
            for past in [line.len() as u64, u64::MAX] {
                assert_eq!(read(&ctl, past, 100).as_deref(), Ok(""));
            }
        }
        for mode in [OWRITE, ORDWR, OEXEC, OREAD | OTRUNC, OREAD | ORCLOSE] {
            assert_eq!(open("0ctl", mode).err(), Some(ERR_BADARG));
        }
        let qid = Qid { path: 1, version: 0, ty: 0 };
        let long = Chan::new_open(dev::COUNTING, qid, &[b'x'; NAME_LEN], ORDWR).expect("memory");
        for fd in 4..NFD {
            assert_eq!(group.alloc(&long, false), Ok(fd));
        }
        let line = read(&*open("63ctl", OREAD).expect("it opens"), 0, 2 * LINE_MAX);
        assert_eq!(line, Ok(format!("63 rw t {}\n", "x".repeat(NAME_LEN))));
    }

    /// A file whose descriptor has closed since the walk or the open is an
    /// error, and one that holds another file since gives that one.
    #[test]
    fn a_file_follows_its_descriptor() {
        let (_guard, group) = setup(&[OREAD]);
        let (walked, ctl) = (walk("0").expect("it is there"), open("0ctl", OREAD).expect("opens"));
        let mut buf = [0u8; dev::RECORD_MAX];
        group.close(0).expect("it closes");
        assert_eq!(dev::open(Arc::clone(&walked), OREAD).err(), Some(ERR_BADFD));
        assert_eq!(read(&ctl, 0, 100), Err(ERR_BADFD));
        assert_eq!(dev::stat(&ctl, &mut buf), Err(ERR_BADFD));

        let other = file(ORDWR);
        group.alloc(&other, false).expect("a free slot");
        assert!(Arc::ptr_eq(&dev::open(walked, OWRITE).expect("it opens"), &other));
        assert_eq!(read(&ctl, 0, 100).as_deref(), Ok("0 rw t /file\n"));
        let n = dev::stat(&ctl, &mut buf).expect("it stats");
        assert_eq!(ninep::Stat::decode(&buf[..n]).expect("a record").name, "0ctl");
    }

    /// A Chan of the device shows each process its own descriptors, also when
    /// it was opened by another.
    #[test]
    fn each_process_sees_its_own_descriptors() {
        let (_guard, _group) = setup(&[OREAD, OREAD]);
        let dir = dev::open(root(), OREAD).expect("the directory opens");
        let ctl = open("0ctl", OREAD).expect("it opens");
        let group = run_for_test("other");
        assert!(listing(&dir).is_empty());
        assert_eq!(read(&ctl, 0, 100), Err(ERR_BADFD));
        group.alloc(&file(OWRITE), false).expect("a free slot");
        assert_eq!(listing(&dir), ["0", "0ctl"]);
        assert_eq!(read(&ctl, 0, 100).as_deref(), Ok("0 w t /file\n"));
    }

    /// A close that cuts into an open anywhere leaves an open file or an error.
    /// The file closes once, after the last who has it, with interrupts on.
    #[test]
    fn an_open_cut_by_a_close_holds_the_file_or_fails() {
        let (_guard, group) = setup(&[]);
        let (mut held, mut lost) = (false, false);
        for (after, mode) in (0..).flat_map(|after| [(after, OREAD), (after, OWRITE)]) {
            group.alloc(&file(OREAD), false).expect("a free slot");
            let walked = walk("0").expect("it is there");
            let (before, masked) = (closes(), masked_closes());
            let shared = Arc::clone(&group);
            let other = move || shared.close(0).expect("it closes");
            let (opened, cut) = preempt_after(after, other, || dev::open(walked, mode));
            match opened {
                Ok(opened) => {
                    held |= cut;
                    assert_eq!((mode, closes()), (OREAD, before));
                    drop(opened);
                }
                Err(err) => {
                    lost |= err == ERR_BADFD;
                    assert!(err == ERR_BADFD || mode == OWRITE && err == ERR_BADUSE);
                }
            }
            assert_eq!((closes(), masked_closes()), (before + 1, masked));
            if !cut && mode == OWRITE {
                break;
            }
        }
        assert!(held && lost, "the close did not cut in everywhere");
    }
}
