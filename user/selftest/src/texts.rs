//! The checks of the text of programs, which the processes that run one file share.  That
//! they do shows in what the kernel asks the server of the file: the second to run it reads
//! less than the first.

use super::harness::{capture, expect, read_file, remove_all, write_file, write_program};
use super::interrupt::child;
use super::notes::collect;
use super::*;
use libr9::File;

/// The types of the 9P messages that ask for a read and for a remove.
const TREAD: u8 = 116;
const TREMOVE: u8 = 122;

/// The bytes the files of the server that tells may take.
const BUDGET: usize = 1024 * 1024;

/// Run every check.
pub fn check() {
    check_shared();
    check_rewritten();
    libr9::println!("texts: ok");
}

/// A `cat` that runs, with both its input and its output
/// at the other end of a pipe, and its pid.  One that starts later has that end of the pipe
/// too, so it must end first, unless this one is killed.
struct Cat(File, u64);

impl Cat {
    /// Run the program at `path`, a copy of `cat`, and return once it has answered.
    fn start(path: &str) -> Cat {
        let (ours, theirs) = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
        let pid = child(libr9::RFFDG, || {
            let is_ready = theirs.dup_to(0).is_ok() && theirs.dup_to(1).is_ok();
            let is_closed = [&ours, &theirs].map(|end| libr9::close(end.fd())) == [true; 2];
            expect(is_ready && is_closed, "a cat has no pipe");
            libr9::exec(path, &[]);
            libr9::fail(path, libr9::last_error())
        });
        drop(theirs);
        let cat = Cat(ours, pid);
        cat.expect_answer();
        cat
    }

    /// Expect a line to come back.
    fn expect_answer(&self) {
        let mut line = [0; 16];
        let is_sent = self.0.write(b"a line\n").is_ok();
        let len = self.0.read(&mut line).unwrap_or(0);
        expect(is_sent && line[..len] == *b"a line\n", "a cat gave no line back");
    }

    /// End its input, and expect it to end well.
    fn end(self) {
        self.expect_answer();
        drop(self.0);
        collect("");
    }

    fn kill(self) {
        expect(write_ctl(self.1, b"kill"), "a kill failed");
        collect("killed");
    }
}

/// A server on `/mnt` that writes the type of each message for a read or a remove to a pipe,
/// whose other end this is.
struct Teller(u64);

impl Teller {
    fn new() -> Teller {
        let (Some((ours, theirs)), Some((told, tells))) = (libr9::pipe(), libr9::pipe()) else {
            libr9::exits("selftest: the pipes of a server were not made")
        };
        child(libr9::RFFDG | libr9::RFCNAMEG, || {
            expect(libr9::close(ours) && libr9::close(told), "a server did not start");
            let tell = |message: &[u8]| {
                if let TREAD | TREMOVE = message[4] {
                    expect(libr9::write_all(tells, &message[4..5]), "a server told nothing");
                }
                false
            };
            let read = |buf: &mut [u8]| libr9::read(theirs, buf);
            let write = |buf: &[u8]| libr9::write_all(theirs, buf);
            if let Ok(tree) = memfs::Tree::new(BUDGET, "none") {
                let mut server = fileserver::Server::new(tree, || 0);
                server.set_checks(false);
                let _ = fileserver::serve_holding(&mut server, tell, read, write);
            }
            libr9::exits("served")
        });
        expect(libr9::close(theirs) && libr9::close(tells), "the ends of a server did not close");
        let is_mounted = libr9::mount(ours, u64::MAX, "/mnt", libr9::MREPL | libr9::MCREATE, None);
        expect(is_mounted && libr9::close(ours), "a server was not mounted");
        Teller(told)
    }

    /// The reads there were since the last call.
    fn reads(&self) -> usize {
        write_file("/mnt/mark", b"");
        remove_all(&["/mnt/mark"]);
        let mut reads = 0;
        let mut kind = [0];
        while libr9::read(self.0, &mut kind) == Some(1) && kind[0] == TREAD {
            reads += 1;
        }
        expect(kind[0] == TREMOVE, "a server ended early");
        reads
    }

    fn end(self) {
        expect(libr9::unmount(None, "/mnt") && libr9::close(self.0), "a server was not unmounted");
        collect("served");
    }
}

/// The program `cat`.
fn cat() -> Vec<u8> {
    read_file("/boot/bin/cat")
}

/// A `cat` that differs only in the first instruction it runs, which is none: its headers
/// are the same, and it ends with a fault.
fn broken_cat() -> Vec<u8> {
    const E_ENTRY: usize = 24;
    const E_PHOFF: usize = 32;
    const PHDR: usize = 56;
    const P_OFFSET: usize = 8;
    const P_VADDR: usize = 16;
    const P_FILESZ: usize = 32;

    let mut program = cat();
    let field = |at: usize| {
        let bytes = program.get(at..at + 8).and_then(|bytes| bytes.try_into().ok());
        bytes.map_or(usize::MAX, |bytes| u64::from_le_bytes(bytes) as usize)
    };
    let entry = field(E_ENTRY);
    let mut headers = (field(E_PHOFF)..program.len()).step_by(PHDR);
    let in_file = headers.find_map(|at| {
        let into = entry.checked_sub(field(at + P_VADDR))?;
        (into < field(at + P_FILESZ)).then(|| field(at + P_OFFSET) + into)
    });
    let at = in_file.unwrap_or_else(|| libr9::exits("selftest: a program has no entry"));
    program[at..at + 4].fill(0);
    program
}

/// Two processes run one program, and the second has the text from the first, which is
/// killed before it ends.  When both have ended nobody has the text, and the next reads as
/// much as the first did.
fn check_shared() {
    let teller = Teller::new();
    write_file("/mnt/cat", &cat());
    teller.reads();
    let first = Cat::start("/mnt/cat");
    let whole = teller.reads();
    let second = Cat::start("/mnt/cat");
    let rest = teller.reads();
    first.kill();
    second.end();
    let third = Cat::start("/mnt/cat");
    let again = teller.reads();
    third.end();
    if !(rest < whole && again == whole) {
        libr9::eprintln!("selftest: texts: {whole}, {rest} and {again} reads");
    }
    expect(rest < whole, "a second process read the text again");
    expect(again == whole, "a text outlived its processes");
    teller.end();
}

/// A program is written over while it runs, and then removed and made again.  Each time what
/// runs then is what the file holds, though its headers are as before, and the processes from
/// before go on.
fn check_rewritten() {
    const PATH: &str = "/tmp/program";
    let runs_broken = || {
        let ran = capture(PATH, &[], b"");
        expect(ran.status.starts_with("fault: "), "an old text ran");
    };
    write_program(PATH, &cat());
    let first = Cat::start(PATH);
    write_program(PATH, &broken_cat());
    runs_broken();
    first.expect_answer();

    write_program(PATH, &cat());
    let second = Cat::start(PATH);
    remove_all(&[PATH]);
    write_program(PATH, &broken_cat());
    runs_broken();
    second.end();
    first.end();
    remove_all(&[PATH]);
}
