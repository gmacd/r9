//! The files of the editor for the commands that it runs: [`acme::Server`] says which there are.
//!
//! # How requests come
//!
//! The kernel is the client.  It writes the requests of all commands to one end of a pipe, and the
//! first process, which has the texts, writes the replies to the other.  It can't wait there for
//! requests, as it waits for its input, and it has only one place to wait.  So a process of its
//! own, the reader, takes them from the pipe and passes each on as a [`Report`], on the way that
//! has what commands print.  That was there already, and gives what is wanted:
//!
//! - Keys and the mouse never wait behind requests: these are taken when no input waits, and for a
//!   moment only before the next picture.
//! - What a command asks for is done in the order that it asks.  What it prints comes by its
//!   keeper, and so may come before or after that.
//! - It takes no more than one pipe, of the 32 that there are.
//!
//! # Why nobody waits for the other
//!
//! - The first process only writes replies.  The kernel reads them for as long as somebody waits
//!   for one, whatever that program does, so that there is room.  If a reply can't be written in
//!   [`REPLY_MAX`] milliseconds all the same, the files are given up, and what uses them gets an
//!   error.  A read of `event` gets its reply when there is one, and nothing waits for that here.
//! - The first process never has these files in its own name space, so it can't ask itself.
//! - A keeper mounts them for its command, before that runs, and so neither the first process nor
//!   the one that starts keepers waits for a mount.
//!
//! # Where commands have them
//!
//! On `/mnt/acme` and `/mnt/wsys`, whatever else is in `/mnt`, and in `/dev` after all that is
//! there. Only `/dev/cons` and `/dev/consctl` are in place of others.  When this editor was started
//! by a command of another, that one's files are taken out of `/dev` first.  When that can't be done,
//! a command runs without them, and `+Errors` says so once.
//!
//! # The end
//!
//! Only the first process and the reader have the server's end.  The reader ends with the others,
//! and looks now and then for the first, for the case that nobody tells it.  Then what is left of a
//! mount somewhere gives errors, and nothing that uses it hangs.  A program that lives on has such a
//! mount at the head of its `/mnt`, which can't be listed then, but what is below it is found.
//!
//! When the reader ends before the others, the first process finds that out with the next input, or
//! within [`LOOK`](crate::programs::LOOK) while a command runs, and closes the files.  All that a
//! command left behind may wait until then.  A keeper that is killed in the middle of its mount can
//! end the connection for all.

use alloc::vec::Vec;

use acme::{MSIZE, REPORT_MAX, Report, Server, Session};
use libr9::{Error, File};

use crate::disk::Disk;
use crate::processes::{BARE, start, within};
use crate::programs::{group_of, kill};

/// The milliseconds that a reply may take to be written.
const REPLY_MAX: u64 = 5000;

/// The milliseconds from one look of the reader for the first process to the next.
const LOOK: u64 = 2000;

/// Where the files are, and the names there that are in place of those in `/dev`.
const MOUNTED: &str = "/mnt/acme";
const CONSOLE: [(&str, &str); 2] =
    [("/mnt/acme/cons", "/dev/cons"), ("/mnt/acme/consctl", "/dev/consctl")];

/// The files, as the first process has them.
pub struct Files {
    pipe: File,
    reader: u64,
    server: Server,
    /// Replies that are to be written.
    replies: Vec<u8>,
}

impl Files {
    /// Start the reader, which passes on what comes from `pipe`.
    pub fn start(pipe: File, reports: &File, input: &File) -> Result<Files, Error> {
        let first = libr9::own_pid()?;
        let reader = start(BARE, &[&pipe, reports, input], || {
            let result = pass_requests(&pipe, reports, input, first);
            input.write(b"o")?;
            result
        })?;
        Ok(Files { pipe, reader, server: Server::new(&libr9::own_user()?), replies: Vec::new() })
    }

    /// Whether requests can still come.
    pub fn is_served(&self) -> bool {
        group_of(self.reader).is_ok()
    }

    /// Do what a request asks for and reply, and return whether the program is to end.
    pub fn request(
        &mut self,
        message: &[u8],
        session: &mut Session,
        disk: &mut Disk,
    ) -> Result<bool, Error> {
        let is_end = self.server.request(message, session, disk, &mut self.replies)?;
        if !is_end {
            self.reply()?;
        }
        Ok(is_end)
    }

    /// Have the windows be as if no program had the files.
    pub fn end(&mut self, session: &mut Session, disk: &mut Disk) {
        self.server.end(session, disk);
    }

    /// Reply to what waited for something that has happened now.
    pub fn answer(&mut self, session: &mut Session, disk: &mut Disk) -> Result<(), Error> {
        self.server.answer(session, disk, &mut self.replies);
        self.reply()
    }

    fn reply(&mut self) -> Result<(), Error> {
        let mut left = &self.replies[..];
        while !left.is_empty() {
            match within(REPLY_MAX, || libr9::write(self.pipe.fd(), left)) {
                Some(len @ 1..) => left = &left[len..],
                _ => return Err(libr9::last_error()),
            }
        }
        self.replies.clear();
        Ok(())
    }
}

impl Drop for Files {
    /// Close the server's end, which the reader has too.
    fn drop(&mut self) {
        kill(self.reader);
    }
}

/// Pass on each request, for as long as the process `first` is there.
fn pass_requests(pipe: &File, reports: &File, input: &File, first: u64) -> Result<(), Error> {
    let mut bytes = [0; MSIZE];
    let mut len = 0;
    loop {
        match within(LOOK, || pipe.read(&mut bytes[len..])) {
            Err(err) if err.is_interrupted() => drop(group_of(first)?),
            Err(err) => return Err(err),
            Ok(0) => return Ok(()),
            Ok(count) => len += count,
        }
        while len >= 4 {
            let wanted = ninep::msg::message_len(&bytes[..len])?;
            if wanted > MSIZE {
                return Err("request too large".into());
            }
            if len < wanted {
                break;
            }
            let report = Report::Message(&bytes[..wanted]);
            reports.write(report.write(0, &mut [0; REPORT_MAX]))?;
            input.write(b"o")?;
            bytes.copy_within(wanted..len, 0);
            len -= wanted;
        }
    }
}

/// Take the files of the editor that started this one, if one did, out of `/dev`.
pub fn leave_outer() {
    while libr9::path_unmount(Some(MOUNTED), "/dev").is_ok() {}
}

/// Put the files, whose client's end is `client`, in the name space of this process, for a command
/// that is run in the directory `dir`.
pub fn mount(client: &File, dir: &str) -> Result<(), Error> {
    libr9::path_mount(client, "/mnt", libr9::MBEFORE, Some(dir))?;
    libr9::path_bind(MOUNTED, "/dev", libr9::MAFTER)?;
    CONSOLE.into_iter().try_for_each(|(new, old)| libr9::path_bind(new, old, libr9::MREPL))
}
