//! The watchdog device `#w`: Plan 9's, a directory with the one file `wdctl`.
//! A machine whose watchdog resets it when a countdown runs out gives the
//! device that countdown with [`Watchdogs::register`].
//!
//! `wdctl` reads as `enabled 3 restarts`, with how often the countdown was
//! started again since it was enabled, or as `disabled`, or as nothing when the
//! machine has no watchdog.  A write is one of three messages:
//!
//! - `enable` starts the countdown, and leaves it to the writer to write
//!   `restart` before it runs out.
//! - `restart` starts it again.
//! - `disable` stops it, until the next `enable`.
//!
//! The kernel restarts the countdown, with [`Watchdogs::keep_alive`], until a
//! program writes `enable`, and again once the file that program wrote it to is
//! closed.  Plan 9's kernel never does, and its watchdog is off until it is
//! enabled.  Here a hang of the kernel is caught all the time, and one of user
//! space while a program has taken over.

use core::fmt::Write;

use alloc::sync::Arc;

use crate::chan::{Chan, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED};
use crate::mcslock::IrqLock;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error string for a restart of a countdown that is stopped.
pub const ERR_DISABLED: &str = "watchdog is disabled";

/// A machine's countdown.  The operations are called one at a time, with
/// interrupts masked.
pub trait Countdown: Sync {
    /// Start the countdown, whether or not it runs.
    fn start(&self);

    /// Start it again from the top.  It is running.
    fn restart(&self);

    /// Stop it, so that it doesn't reset the machine.
    fn stop(&self);
}

/// The watchdog device, and the machine's countdown if it has one.
pub struct Watchdogs(IrqLock<Option<State>>);

/// The machine's watchdog, which the device serves.
pub static WATCHDOG: Watchdogs = Watchdogs::new();

/// A countdown and who restarts it.
struct State {
    countdown: &'static dyn Countdown,
    enabled: bool,
    restarts: u64,

    /// The open Chan that `enable` was written to, by its address, which is its
    /// own until it closes.  With none, the kernel restarts the countdown.
    holder: Option<usize>,
}

impl State {
    fn restart(&mut self) {
        self.countdown.restart();
        self.restarts += 1;
    }

    /// Do what `message`, written to the Chan at the address `writer`, asks.
    fn control(&mut self, message: &[u8], writer: usize) -> crate::Result<()> {
        match message {
            b"enable" => {
                self.countdown.start();
                (self.enabled, self.restarts, self.holder) = (true, 0, Some(writer));
            }
            b"disable" => {
                self.countdown.stop();
                (self.enabled, self.holder) = (false, None);
            }
            b"restart" if self.enabled => self.restart(),
            b"restart" => return Err(ERR_DISABLED),
            _ => return Err(ERR_BADARG),
        }
        Ok(())
    }
}

/// The most bytes `wdctl` reads as.
const LINE_MAX: usize = "enabled 18446744073709551615 restarts\n".len();

/// Text of at most [`LINE_MAX`] bytes.
struct Line {
    bytes: [u8; LINE_MAX],
    len: usize,
}

impl Write for Line {
    fn write_str(&mut self, text: &str) -> core::fmt::Result {
        let end = self.len + text.len();
        self.bytes.get_mut(self.len..end).ok_or(core::fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

const ROOT_PATH: u64 = 0;

/// The files of the directory.
const CHILDREN: [(Qid, &str); 1] = [(Qid { path: 1, version: 0, ty: 0 }, "wdctl")];

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

/// The address that tells an open Chan from the others.
fn address(chan: &Chan) -> usize {
    core::ptr::from_ref(chan).addr()
}

impl Watchdogs {
    const fn new() -> Self {
        Self(IrqLock::new("watchdog", None))
    }

    /// Serve `countdown`, which is running.
    pub fn register(&self, countdown: &'static dyn Countdown) {
        let state = State { countdown, enabled: true, restarts: 0, holder: None };
        self.0.with(|slot| *slot = Some(state));
    }

    /// Restart the countdown for the kernel, unless a program has taken that
    /// over or it is stopped.
    pub fn keep_alive(&self) {
        self.0.with(|state| {
            if let Some(state) = state
                && state.enabled
                && state.holder.is_none()
            {
                state.restart();
            }
        })
    }

    /// What `wdctl` reads as.
    fn line(&self) -> Line {
        let state =
            self.0.with(|state| state.as_ref().map(|state| (state.enabled, state.restarts)));
        let mut line = Line { bytes: [0; LINE_MAX], len: 0 };
        let _ = match state {
            Some((true, restarts)) => writeln!(line, "enabled {restarts} restarts"),
            Some((false, _)) => writeln!(line, "disabled"),
            None => Ok(()),
        };
        line
    }
}

impl Dev for Watchdogs {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Qid> {
        if spec.is_empty() { Ok(root_qid()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
        let found = CHILDREN.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(qid, _)| *qid).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let [(_, file)] = CHILDREN;
        let name = if chan.qid().is_dir() {
            let name = crate::devroot::last_component(chan.name());
            core::str::from_utf8(name).map_err(|_| ERR_NOENT)?
        } else {
            file
        };
        dev::record_of(dev::WATCHDOG, chan.qid(), name).encode(buf)
    }

    /// `OTRUNC` does nothing to the file, which has no length to cut.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
        } else if !matches!(mode & !OTRUNC, OREAD | OWRITE | ORDWR) {
            return Err(ERR_BADARG);
        }
        Ok(chan)
    }

    /// Give the countdown back to the kernel, with all its time left, when the
    /// Chan that took it over closes.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        self.0.with(|state| {
            if let Some(state) = state
                && state.holder == Some(address(chan))
            {
                state.holder = None;
                state.restart();
            }
        });
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return dev::read_records(dev::WATCHDOG, offset, buf, &CHILDREN);
        }
        let Line { bytes, len } = self.line();
        let start = usize::try_from(offset).unwrap_or(len).min(len);
        let n = buf.len().min(len - start);
        buf[..n].copy_from_slice(&bytes[start..start + n]);
        Ok(n)
    }

    /// One message, with or without a newline after it.  The offset means
    /// nothing, so a program can write one message after another.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return Err(ERR_UNSUPPORTED);
        }
        let message = buf.strip_suffix(b"\n").unwrap_or(buf);
        self.0
            .with(|state| state.as_mut().ok_or(ERR_UNSUPPORTED)?.control(message, address(chan)))?;
        Ok(buf.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Mutex;

    /// A countdown that records what is done to it.
    struct Recorder(Mutex<Vec<&'static str>>);

    impl Recorder {
        fn new() -> &'static Recorder {
            Box::leak(Box::new(Recorder(Mutex::new(vec![]))))
        }

        fn take(&self) -> Vec<&'static str> {
            core::mem::take(&mut self.0.lock().unwrap())
        }
    }

    impl Countdown for Recorder {
        fn start(&self) {
            self.0.lock().unwrap().push("start");
        }

        fn restart(&self) {
            self.0.lock().unwrap().push("restart");
        }

        fn stop(&self) {
            self.0.lock().unwrap().push("stop");
        }
    }

    fn registered() -> (Watchdogs, &'static Recorder) {
        let (watchdog, countdown) = (Watchdogs::new(), Recorder::new());
        watchdog.register(countdown);
        (watchdog, countdown)
    }

    /// A Chan of `wdctl` that isn't open, so its drop runs no close.
    fn wdctl() -> Arc<Chan> {
        Chan::new(dev::WATCHDOG, CHILDREN[0].0, b"/dev/wdctl").unwrap()
    }

    fn text(watchdog: &Watchdogs) -> String {
        let mut buf = [0; 64];
        let n = watchdog.read(&wdctl(), 0, &mut buf).unwrap();
        String::from_utf8(buf[..n].to_vec()).unwrap()
    }

    #[test]
    fn the_kernel_keeps_it_alive_until_a_program_takes_over() {
        let (watchdog, countdown) = registered();
        watchdog.keep_alive();
        watchdog.keep_alive();
        assert_eq!(text(&watchdog), "enabled 2 restarts\n");
        assert_eq!(countdown.take(), ["restart", "restart"]);

        let program = wdctl();
        assert_eq!(watchdog.write(&program, 0, b"enable"), Ok(6));
        watchdog.keep_alive();
        assert_eq!(text(&watchdog), "enabled 0 restarts\n");
        assert_eq!(watchdog.write(&program, 6, b"restart\n"), Ok(8));
        assert_eq!(text(&watchdog), "enabled 1 restarts\n");
        assert_eq!(countdown.take(), ["start", "restart"]);
    }

    #[test]
    fn only_the_file_that_took_over_gives_it_back() {
        let (watchdog, countdown) = registered();
        let (program, reader) = (wdctl(), wdctl());
        watchdog.write(&program, 0, b"enable").unwrap();
        watchdog.close(&reader).unwrap();
        watchdog.keep_alive();
        assert_eq!(countdown.take(), ["start"]);

        watchdog.close(&program).unwrap();
        watchdog.keep_alive();
        assert_eq!(countdown.take(), ["restart", "restart"]);
    }

    #[test]
    fn a_later_program_takes_it_from_the_first() {
        let (watchdog, countdown) = registered();
        let (first, second) = (wdctl(), wdctl());
        watchdog.write(&first, 0, b"enable").unwrap();
        watchdog.write(&second, 0, b"enable").unwrap();
        watchdog.close(&first).unwrap();
        watchdog.keep_alive();
        assert_eq!(countdown.take(), ["start", "start"]);
    }

    #[test]
    fn it_stays_disabled_until_it_is_enabled() {
        let (watchdog, countdown) = registered();
        let program = wdctl();
        watchdog.write(&program, 0, b"enable").unwrap();
        watchdog.write(&program, 0, b"disable\n").unwrap();
        watchdog.close(&program).unwrap();
        watchdog.keep_alive();
        assert_eq!(text(&watchdog), "disabled\n");
        assert_eq!(watchdog.write(&wdctl(), 0, b"restart"), Err(ERR_DISABLED));
        assert_eq!(countdown.take(), ["start", "stop"]);

        watchdog.write(&program, 0, b"enable").unwrap();
        assert_eq!(text(&watchdog), "enabled 0 restarts\n");
        assert_eq!(countdown.take(), ["start"]);
    }

    #[test]
    fn other_messages_are_refused() {
        let (watchdog, countdown) = registered();
        for message in [&b""[..], b"\n", b"enabl", b"enable now", b"Enable", b"enable\n\n"] {
            assert_eq!(watchdog.write(&wdctl(), 0, message), Err(ERR_BADARG));
        }
        assert_eq!(countdown.take(), Vec::<&str>::new());
    }

    #[test]
    fn a_machine_without_one_reads_as_nothing() {
        let watchdog = Watchdogs::new();
        watchdog.keep_alive();
        assert_eq!(text(&watchdog), "");
        assert_eq!(watchdog.write(&wdctl(), 0, b"enable"), Err(ERR_UNSUPPORTED));
        watchdog.close(&wdctl()).unwrap();
    }

    #[test]
    fn a_read_goes_on_from_its_offset() {
        let (watchdog, _) = registered();
        let mut buf = [0; 8];
        assert_eq!(watchdog.read(&wdctl(), 8, &mut buf), Ok(8));
        assert_eq!(&buf, b"0 restar");
        assert_eq!(watchdog.read(&wdctl(), 19, &mut buf), Ok(0));
        assert_eq!(watchdog.read(&wdctl(), u64::MAX, &mut buf), Ok(0));
    }

    #[test]
    fn the_longest_line_fits() {
        let (watchdog, _) = registered();
        watchdog.0.with(|state| state.as_mut().unwrap().restarts = u64::MAX);
        assert_eq!(text(&watchdog).len(), LINE_MAX);
    }
}
