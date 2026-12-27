//! Plan 9's `cat`: it copies each named file, or standard input when it
//! has no arguments, to standard output.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The most bytes one read moves: the ring a pipe's queue holds, so a
/// copy through a pipe moves in whole parts.
const COPY_BUF_LEN: usize = 8 * 1024;

/// The program's main: the runtime's `_start` calls it.  It copies each
/// named file to descriptor 1, opening and closing it in turn, or
/// descriptor 0 when it was given no arguments.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut named = 0;
    for path in libr9::args().skip(1) {
        named += 1;
        let fd = match libr9::open(path, libr9::OREAD) {
            Some(fd) => fd,
            None => libr9::exits("cat: open failed"),
        };
        copy(fd);
        if !libr9::close(fd) {
            libr9::exits("cat: close failed");
        }
    }
    if named == 0 {
        copy(0);
    }
}

/// Copy the file the descriptor `fd` names to descriptor 1 until the end
/// of the file: each read gives what is there, up to the buffer, and the
/// bytes all go out before the next.  A read or a write that fails ends the
/// process with a message that says so.
fn copy(fd: u64) {
    let mut buf = [0u8; COPY_BUF_LEN];
    loop {
        let n = match libr9::read(fd, &mut buf) {
            Some(0) => return,
            Some(n) => n,
            None => libr9::exits("cat: read failed"),
        };
        if !libr9::write_all(1, &buf[..n]) {
            libr9::exits("cat: write failed");
        }
    }
}
