//! Asking at the console.

use crate::{Error, File, OREAD, OWRITE, eprintln, print};

/// The console while it shows nothing of what is typed, from [`open`](Unseen::open) until this is dropped.
pub struct Unseen {
    cons: File,
    _raw: File,
}

impl Unseen {
    pub fn open() -> Result<Unseen, Error> {
        let cons = File::open("/dev/cons", OREAD)?;
        let raw = File::open("/dev/consctl", OWRITE)?;
        raw.write(b"rawon")?;
        Ok(Unseen { cons, _raw: raw })
    }

    /// Print `prompt` to descriptor 2 and give `take` each byte that is typed, until it returns
    /// something.  An end of the console is the error `interrupted`.
    pub fn ask<T>(&self, prompt: &str, mut take: impl FnMut(u8) -> Option<T>) -> Result<T, Error> {
        print(2, format_args!("{prompt}"));
        let mut byte = [0];
        let taken = loop {
            match self.cons.read(&mut byte) {
                Ok(0) => break Err("interrupted".into()),
                Ok(_) => {}
                Err(err) => break Err(err),
            }
            if let Some(taken) = take(byte[0]) {
                break Ok(taken);
            }
        };
        eprintln!();
        taken
    }
}
