//! Plan 9's `test`: `test expr` ends with an empty status when the expression is true, and
//! with `false` when it is not or there is none.  A wrong one is reported, and what is
//! wrong with it is the status.  The `command` crate has the language.
//!
//! `-r`, `-w` and `-x` go by the permissions a file has for everybody, until there are
//! users.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use core::mem::ManuallyDrop;

use libr9::expression::{self, Files};
use libr9::{File, OwnedStat, TIME};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let args: Vec<&str> = libr9::args().skip(1).collect();
    match expression::is_true(&args, &mut System) {
        Ok(true) => {}
        Ok(false) => libr9::exits("false"),
        Err((what, why)) => libr9::fail(what, why.into()),
    }
}

/// The kernel, as an expression uses it.
struct System;

impl Files for System {
    fn stat(&mut self, path: &str) -> Option<OwnedStat> {
        libr9::path_stat(path).ok()
    }

    fn user(&mut self) -> String {
        let mut name = [0; 64];
        let len = File::open("/dev/user", libr9::OREAD).and_then(|file| file.read(&mut name));
        let len = len.unwrap_or_else(|err| libr9::fail("/dev/user", err));
        String::from_utf8_lossy(&name[..len]).into()
    }

    fn is_console(&mut self, fd: u64) -> bool {
        ManuallyDrop::new(File::from_fd(fd)).is_console()
    }

    fn now(&mut self) -> i64 {
        let now = libr9::file_number(TIME).unwrap_or_else(|err| libr9::fail(TIME, err));
        now.cast_signed()
    }
}
