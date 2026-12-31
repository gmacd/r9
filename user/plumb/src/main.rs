//! Plan 9's `plumb`: send a message to the plumber, which has its rules say who gets it.
//! `plumb [-n] [-a attributes] [-d port] [-s source] [-t type] [-w directory] text ...`, or with
//! `-i` and no text all of the input.  The words of the text are joined with blanks.
//!
//! Without options it is from `plumb`, of the type `text`, and names in it are from the current
//! directory.  With `-i` it has the attribute `action=showdata`, unless `-a` gives an `action`.
//!
//! With `-n` nothing is sent.  It prints which rules would take the message, by file and line, and
//! what they would do, and where each one before them failed.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{Error, File, PLUMBER};
use plumb::{Attributes, ERR_LONG, MESSAGE_MAX, Message};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut is_trial, mut is_input) = (false, false);
    let mut message = Message { src: b"plumb".into(), kind: b"text".into(), ..Message::default() };
    let mut wdir = None;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'n' => is_trial = true,
            'i' => is_input = true,
            _ => {
                let Some(value) = flags.value() else { usage() };
                match flag {
                    'a' => add_attributes(&mut message, value),
                    'd' => message.dst = value.into(),
                    's' => message.src = value.into(),
                    't' => message.kind = value.into(),
                    'w' => wdir = Some(String::from(value)),
                    _ => usage(),
                }
            }
        }
    }
    let words: Vec<_> = flags.operands().collect();
    if is_input != words.is_empty() {
        usage()
    }
    let wdir = wdir.map_or_else(libr9::path_current, Ok);
    message.wdir = wdir.unwrap_or_else(|err| libr9::fail(".", err)).into_bytes();
    if is_input {
        message.data = read_input().unwrap_or_else(|err| libr9::fail("input", err));
        if message.attributes.get(b"action").is_none() {
            add_attributes(&mut message, "action=showdata");
        }
    } else {
        message.data = words.join(" ").into_bytes();
    }
    let packed = message.pack().unwrap_or_else(|why| libr9::fail("message", why.into()));
    let mounted = libr9::change_groups(libr9::RFNAMEG).and_then(|()| libr9::mount_plumber());
    if let Err(err) = mounted {
        libr9::fail("plumber", err)
    }
    let result = if is_trial { try_out(&packed) } else { send(&packed) };
    if let Err(err) = result {
        libr9::fail("plumber", err)
    }
}

fn add_attributes(message: &mut Message, text: &str) {
    let added = Attributes::parse(text.as_bytes()).and_then(|attributes| {
        attributes.iter().try_for_each(|(name, value)| message.attributes.set(name, value))
    });
    if let Err(why) = added {
        libr9::fail(text, why.into())
    }
}

fn read_input() -> Result<Vec<u8>, Error> {
    let mut data = Vec::new();
    let mut block = [0; 4096];
    loop {
        match File::stdin().read(&mut block)? {
            0 => return Ok(data),
            len => data.extend_from_slice(&block[..len]),
        }
        if data.len() > MESSAGE_MAX {
            return Err(ERR_LONG.into());
        }
    }
}

fn send(packed: &[u8]) -> Result<(), Error> {
    File::open(&format!("{PLUMBER}/send"), libr9::OWRITE)?.write(packed)
}

fn try_out(packed: &[u8]) -> Result<(), Error> {
    let trial = File::open(&format!("{PLUMBER}/trial"), libr9::ORDWR)?;
    trial.write(packed)?;
    trial.seek(0, libr9::SEEK_SET)?;
    let mut block = [0; 4096];
    loop {
        match trial.read(&mut block)? {
            0 => return Ok(()),
            len => File::stdout().write(&block[..len])?,
        }
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("plumb [-n] [-a attr] [-d port] [-s src] [-t type] [-w wdir] text ... | -i")
}
