//! `diskfs [-ar] [-s name] file` serves the file system that is on the disk `file`, such as
//! `/dev/sd0/data` or the partition `/dev/sd0/fs`, or in any other file that can be read and
//! written at an offset.  It posts the connection as `/srv/name`, for `mount`, and ends.
//! With no `-s` the name is the last two elements of the file's path put together, such as
//! `sd0data`.
//!
//! The file system is checked first, and when anything is wrong with it that is printed and
//! nothing is served.  `-r` repairs it, prints what that was, and serves it, unless something
//! cannot be repaired: then nothing is changed.  Neither is done when `/srv` has the name
//! already, unless it is another user's and this is the host's owner.  `-r` also gives a file its name back that was put aside, as `name.~old`, for another
//! that did not come to take its place.  A partition that is served can't be opened for writing, nor can one that shares
//! a sector with it, so it is not served again, repaired or formatted.  Any other file that
//! can be written can be: that destroys files.  The check needs memory: a bit for each block of 4096 bytes and a
//! byte for every four, which is 104 kilobytes for a gigabyte.
//!
//! A file whose mode lets nobody write it, such as a card that is locked, is served to be read, when
//! nothing is wrong with its file system.  Every change to it is refused, and `-r` repairs nothing.
//! `cargo xtask fsck -r` does that on another machine.
//!
//! A request is granted by the owner, the group and the mode of a file, as `fileserver` says.  Who is
//! in which group is in `/adm/users` of the same disk, which is read when it has changed and somebody
//! mounts.  Without it each user is alone in the group of their own name, and leads that if nobody else
//! could have removed the list.  A list that can't be used
//! counts for nothing, and nobody leads a group then.  Nor is one used that others could
//! change now, as anybody could give themselves a group: the root, `/adm` and the list must not be open
//! to others or the group to write, and the last two, and the last change of the list, must be of
//! `adm` or the owner of the root.  What is wrong is said at the console.
//! With `-a` nothing is refused for a lack of permission, and the owner of a file can be set, to put
//! a file system in order.
//!
//! `diskfs -f file` makes an empty file system of the size of the file, and serves nothing.
//! It refuses a file that has one already, which `-F` replaces.  Its root belongs to the user who
//! makes it.
//!
//! `diskfs -g user,... new file` gives all files of the users and groups listed to the user `new`, and
//! says how many those were.  It serves nothing, and wants a file system that needs no repair.
//!
//! `diskfs -O user file` gives a whole disk from before r9 had users to `user`, with a new `/adm`, and
//! serves nothing, so that nobody can act in between.  It repairs the file system first.  When it is
//! cut short the disk has no `/adm`, and it can be done again.  `diskfs -o user file` changes nothing
//! and says what that would do.
//!
//! The server is a child, which answers one request at a time.  It ends when nothing is
//! mounted from it, it is not posted, and nobody has a file of it open, as a program that was
//! started from it has its own for as long as it runs.  Every change is on the disk before its reply is
//! sent, so a server that is killed leaves at worst what `-r` repairs.  When the disk
//! fails to write, or to read in the middle of a change, all changes are refused from then on,
//! and files can still be read.
//!
//! The server keeps the blocks that it used last in memory, 1 MB of them, or less when that
//! would take nearly all that is left.  With none it is slow, and serves all the same.
//! Only one program at a time can have a partition open for writing, so nothing else changes
//! what it keeps.  Another file has no such guard, and must be left alone while it is served.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{boxed::Box, format, vec::Vec};

use diskfs::{Aside, BLOCK, Block, By, CACHE_MAX, Cache, Device, Finding, Fs, Settled};
use fileserver::Server;
use libr9::{Clock, Error, File, path};

/// The blocks that are kept while the file system is checked, and the fewest that are kept at
/// all.  More save little there.
const CHECK_BLOCKS: usize = 16;

/// The bytes of memory that the cache leaves to others, and to the server for the pages that it
/// shares until it writes to them.
const SPARE: usize = 512 * 1024;

/// The error for a file that `-f` would wipe.
const ERR_FORMATTED: &str = "has a file system already: -F replaces it";

/// The bits of a file's mode that let anyone write it.
const WRITE: u32 = 0o222;

/// The error for a name that `/srv` has.
const ERR_POSTED: &str = "/srv has a server of that name already";

/// The error for a file system that a repair can put in order.
const ERR_REPAIR: &str = "needs a repair: -r does it";

/// The error for a file system that needs a repair on a disk that can only be read.
const ERR_LOCKED: &str = "needs a repair, but the disk can only be read";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut name, mut is_repair, mut format) = (None, false, None);
    let (mut has_checks, mut givers, mut heir) = (true, None, None);
    while let Some(flag) = flags.next_flag() {
        match flag {
            's' => name = Some(flags.value().unwrap_or_else(|| usage())),
            'a' => has_checks = false,
            'g' => givers = Some(flags.value().unwrap_or_else(|| usage())),
            'o' | 'O' => heir = Some((flags.value().unwrap_or_else(|| usage()), flag == 'O')),
            'r' => is_repair = true,
            'f' => format = format.or(Some(false)),
            'F' => format = Some(true),
            _ => usage(),
        }
    }
    let mut names = flags.operands();
    let owner = givers.map(|_| names.next().unwrap_or_else(|| usage()));
    let (Some(file), None) = (names.next(), names.next()) else { usage() };
    let serves = is_repair || name.is_some() || !has_checks;
    let done = match (format, givers.zip(owner), heir) {
        (None, None, None) => start(file, is_repair, has_checks, name),
        _ if serves => usage(),
        (Some(is_forced), None, None) => make(file, is_forced),
        (None, Some((givers, owner)), None) => give(file, givers, owner),
        (None, None, Some((user, is_done))) => hand_over(file, user, is_done),
        _ => usage(),
    };
    done.unwrap_or_else(|err| libr9::fail(file, err))
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage(
        "diskfs [-ar] [-s name] file | diskfs -f|-F file | diskfs -g user,... new file | \
         diskfs -o|-O user file",
    )
}

/// Make an empty file system in `file`, in place of one that is there if `is_forced`.
fn make(file: &str, is_forced: bool) -> Result<(), Error> {
    let mut disk = Disk::open(file, true)?;
    match diskfs::scratch_len(&mut disk) {
        Ok(_) | Err(diskfs::ERR_CUT) if !is_forced => return Err(ERR_FORMATTED.into()),
        Ok(_) | Err(diskfs::ERR_CUT | diskfs::ERR_FORMAT) => {}
        Err(err) => return Err(err.into()),
    }
    disk.is_ordered = false;
    diskfs::format(&mut disk, By { uid: &libr9::own_user()?, time: Clock::open().now() })?;
    Ok(())
}

/// Give the files of the users `givers`, with commas between, in `file` to the user `owner`.
fn give(file: &str, givers: &str, owner: &str) -> Result<(), Error> {
    let mut disk = Disk::open(file, true)?;
    check(file, &mut disk, false)?;
    let givers: Vec<&str> = givers.split(',').collect();
    let given = Fs::mount(disk)?.give(&givers, owner)?;
    libr9::println!("diskfs: {file}: files given to {owner}: {given}");
    Ok(())
}

/// Say what it takes to give the whole disk in `file` to `user`, and do it if `is_done`.  It is opened
/// to be written in both cases, which a partition that is served refuses.
fn hand_over(file: &str, user: &str, is_done: bool) -> Result<(), Error> {
    let mut disk = Disk::open(file, true)?;
    let needs_repair = match check(file, &mut disk, is_done) {
        Err(err) if err == ERR_REPAIR && !is_done => true,
        checked => checked.map(|_| false)?,
    };
    let mut fs = Fs::mount(disk)?;
    let mut does =
        if is_done { fs.hand_over(user, Clock::open().now())? } else { fs.plan_hand_over(user)? };
    let start = format!("diskfs: {file}: ");
    if needs_repair {
        libr9::println!("{start}would repair the file system first, which may change the numbers");
    }
    does.is_complete &= !needs_repair;
    libr9::print!("{}", does.describe(&start, user, is_done));
    if !is_done && !does.is_complete {
        libr9::println!("{start}nothing is changed: copy the disk, then -O does it");
    }
    Ok(())
}

/// Check the file system in `file`, start its server and post that as `name`.
fn start(file: &str, is_repair: bool, has_checks: bool, name: Option<&str>) -> Result<(), Error> {
    let is_writable = libr9::path_stat(file)?.mode & WRITE != 0;
    let disk = Disk::open(file, is_writable)?;
    let name = match name {
        Some(name) => name.into(),
        None => {
            let path = disk.file.path()?;
            let (dir, last) = path::last_two(&path);
            format!("{dir}{last}")
        }
    };
    if let Ok(posted) = libr9::path_stat(&format!("/srv/{name}"))
        && !(libr9::is_host_owner()? && posted.uid != libr9::own_user()?)
    {
        return Err(ERR_POSTED.into());
    }
    let is_repair = is_repair && is_writable;
    let data = disk.file.fd();
    let keep = [data, disk.control.as_ref().map_or(data, File::fd)];
    let mut disk = Cache::new(disk, memory(CHECK_BLOCKS));
    let aside = check(file, &mut disk, is_repair)
        .map_err(|err| if err == ERR_REPAIR && !is_writable { ERR_LOCKED.into() } else { err })?;
    let mut fs = Fs::mount(disk)?;
    if is_repair && !aside.is_empty() {
        let by = By { uid: &libr9::own_user()?, time: Clock::open().now() };
        let settled = fs.settle(&aside, by, |settled| match settled {
            Settled::Back(name) => {
                libr9::eprintln!(
                    "diskfs: {file}: {name}: the old one, as the new one was cut short"
                )
            }
            Settled::Removed(name) => {
                libr9::eprintln!("diskfs: {file}: {name}: removed, as its writing was cut short")
            }
            Settled::Kept(name) => {
                libr9::eprintln!("diskfs: {file}: {name}: kept, as no file has the name it was for")
            }
        });
        settled.unwrap_or_else(|err| {
            libr9::eprintln!("diskfs: {file}: files put aside: {err}");
        });
    }
    fs.set_report(|text| libr9::eprintln!("diskfs: {text}"));
    let groups = if has_checks { fs.new_groups()? } else { None };
    fs.set_report(tell_console);
    let mut fs = Box::new(if is_writable { fs } else { fs.read_only() });
    let server = libr9::start_server(&keep, move |connection| {
        fs.device_mut().set_memory(memory(CACHE_MAX));
        let mut clock = Clock::open();
        let mut server = Box::new(Server::new(*fs, move || clock.now()));
        server.set_checks(has_checks);
        server.set_groups(groups.unwrap_or_default());
        let read = |buf: &mut [u8]| connection.read(buf).ok();
        let served = fileserver::serve(&mut server, read, |buf| connection.write(buf).is_ok());
        let flushed = server.tree_mut().flush();
        served.and(flushed)
    })?;
    libr9::post_server(&server, &name, if has_checks { 0o666 } else { 0o600 })
}

/// Print `text` at the console, as a server has no other output.
fn tell_console(text: &str) {
    let _ = File::open("#c/cons", libr9::OWRITE)
        .and_then(|console| console.write(format!("diskfs: {text}\n").as_bytes()));
}

/// Look over the file system on `disk`, which is in `file`, and print what is wrong with
/// it, which must be nothing unless it `is_repair` and that has put it right.  Return where files
/// may have been put aside.
fn check(file: &str, disk: &mut impl Device, is_repair: bool) -> Result<Aside, Error> {
    let len = diskfs::scratch_len(disk)?;
    let mut scratch: Vec<u8> = Vec::new();
    scratch.try_reserve_exact(len).map_err(|_| diskfs::ERR_SCRATCH)?;
    scratch.resize(len, 0);
    let report = |finding: Finding| {
        let note = if finding.is_repairable() { "" } else { ": cannot be repaired" };
        libr9::eprintln!("diskfs: {file}: {finding}{note}");
    };
    if is_repair {
        let diskfs::Summary { repairable: repaired, aside, .. } =
            diskfs::repair(disk, &mut scratch, report)?;
        if repaired > 0 {
            libr9::eprintln!("diskfs: {file}: {repaired} repaired");
        }
        return Ok(aside);
    }
    let summary = diskfs::check(disk, &mut scratch, report)?;
    match (summary.damage, summary.repairable) {
        (0, 0) => Ok(summary.aside),
        (0, _) => Err(ERR_REPAIR.into()),
        _ => Err(diskfs::ERR_DAMAGED.into()),
    }
}

/// Memory for `most` blocks, or for half as many, or half of that, down to [`CHECK_BLOCKS`] or
/// none, so that [`SPARE`] bytes are left when it is taken.  It looks for room from the least
/// up, as a look that finds none leaves nobody any memory while it lasts.
fn memory(most: usize) -> Vec<Block> {
    let mut count = 0;
    let mut next = CHECK_BLOCKS;
    while next <= most && has_room(next * BLOCK + SPARE) {
        count = next;
        next *= 2;
    }
    let mut blocks = Vec::new();
    if blocks.try_reserve_exact(count).is_ok() {
        blocks.resize(count, [0; BLOCK]);
    }
    blocks
}

/// Whether the machine has `len` bytes of memory, by taking them and giving them back.
fn has_room(len: usize) -> bool {
    let len = len.next_multiple_of(BLOCK) as isize;
    libr9::sbrk(len).is_some() && libr9::sbrk(-len).is_some()
}

/// The blocks of a file.  When it is a partition of a disk, the disk may hold back what is
/// written, and write it in another order, until it is told to flush by its `ctl`.
///
/// A file system needs its writes in order, so there is a flush after each.  Formatting
/// does not, but where it asks for a flush itself.
struct Disk {
    file: File,
    control: Option<File>,
    count: u32,
    /// Whether each write is to be on the disk before the next.
    is_ordered: bool,
    /// Whether anything was written since the last flush.
    is_changed: bool,
}

impl Disk {
    fn open(name: &str, is_writable: bool) -> Result<Disk, Error> {
        let file = File::open(name, if is_writable { libr9::ORDWR } else { libr9::OREAD })?;
        let (path, stat) = (file.path()?, file.stat()?);
        let control = match path::disk_dir(&path) {
            Some(dir) if stat.ty == u16::from(b'S') => {
                Some(File::open(&format!("{dir}/ctl"), libr9::OWRITE)?)
            }
            _ => None,
        };
        let count = u32::try_from(stat.length / BLOCK as u64).unwrap_or(u32::MAX);
        Ok(Disk { file, control, count, is_ordered: true, is_changed: false })
    }
}

/// Where the block `block` starts.
fn offset(block: u32) -> i64 {
    i64::from(block) * BLOCK as i64
}

impl Device for Disk {
    fn count(&self) -> u32 {
        self.count
    }

    fn read(&mut self, block: u32, data: &mut Block) -> Result<(), &'static str> {
        let mut done = 0;
        while done < BLOCK {
            let at = offset(block) + done as i64;
            match libr9::pread(self.file.fd(), &mut data[done..], at) {
                Some(len) if len > 0 => done += len,
                _ => return Err("cannot read disk"),
            }
        }
        Ok(())
    }

    fn write(&mut self, block: u32, data: &Block) -> Result<(), &'static str> {
        self.is_changed = true;
        self.file.write_at(data, offset(block)).map_err(|_| "cannot write disk")?;
        if self.is_ordered { self.flush() } else { Ok(()) }
    }

    fn flush(&mut self) -> Result<(), &'static str> {
        if let Some(control) = self.control.as_ref().filter(|_| self.is_changed) {
            control.write(b"flush").map_err(|_| "cannot flush disk")?;
        }
        self.is_changed = false;
        Ok(())
    }
}
