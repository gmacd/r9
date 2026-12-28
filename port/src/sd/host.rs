//! The host controller (H 2.2 and 3).  All its registers are read and written as words of 32
//! bits, as controllers of this family may take no others.

use core::sync::atomic::{AtomicBool, Ordering};

use super::BLOCK;
use crate::arch::monotonic_ns;
use crate::mcslock::IrqLock;
use crate::sleep::Rendez;

/// The controller's registers.
pub trait Registers {
    fn read32(&self, offset: usize) -> u32;
    fn write32(&self, offset: usize, value: u32);
}

/// Where the registers are that a word starts with.
const BLOCKS: usize = 0x04;
const ARGUMENT: usize = 0x08;
const COMMAND: usize = 0x0c;
const RESPONSE: usize = 0x10;
const STOP_RESPONSE: usize = 0x1c;
const PORT: usize = 0x20;
const PRESENT: usize = 0x24;
const CONTROL: usize = 0x28;
const CLOCK: usize = 0x2c;
const STATUS: usize = 0x30;
const STATUS_ENABLE: usize = 0x34;
const SIGNAL_ENABLE: usize = 0x38;
const CAPABILITIES: usize = 0x40;
const VERSION: usize = 0xfc;

/// In [`COMMAND`]: the transfer mode, and the command in the upper half.
const COUNTED: u32 = 1 << 1;
const AUTO_STOP: u32 = 1 << 2;
const TO_HOST: u32 = 1 << 4;
const MANY: u32 = 1 << 5;
const CHECK_CRC: u32 = 1 << 19;
const CHECK_INDEX: u32 = 1 << 20;
const HAS_DATA: u32 = 1 << 21;
const IS_ABORT: u32 = 3 << 22;

/// In [`PRESENT`]: that the command line or the data lines are in use.
const INHIBIT: u32 = 1 << 0;
const INHIBIT_DATA: u32 = 1 << 1;

/// In [`CONTROL`]: four data lines, and the card's power on, at 3.3 V.
const FOUR_LINES: u32 = 1 << 1;
const POWER: u32 = 0xf << 8;

/// In [`CLOCK`]: the clock's enables, the longest data timeout, and the resets.
const INTERNAL_CLOCK: u32 = 1 << 0;
const IS_STABLE: u32 = 1 << 1;
const CARD_CLOCK: u32 = 1 << 2;
const LONGEST: u32 = 0xe << 16;
const RESET_ALL: u32 = 1 << 24;
const RESET_LINES: u32 = 3 << 25;

/// In [`STATUS`]: the events, and the errors in the upper half.
const COMMAND_DONE: u32 = 1 << 0;
const TRANSFER_DONE: u32 = 1 << 1;
const WRITE_READY: u32 = 1 << 4;
const READ_READY: u32 = 1 << 5;
const NO_ANSWER: u32 = 1 << 16;
const ERRORS: u32 = 0x017f << 16;
const EVENTS: u32 = COMMAND_DONE | TRANSFER_DONE | WRITE_READY | READ_READY | ERRORS;

/// How long the controller may take for a step, in milliseconds.  Its own limit for the data
/// lines comes first with most clocks.
const STEP_MS: u64 = 2000;
const RESET_MS: u64 = 100;
const CLOCK_MS: u64 = 150;

/// How long the card's supply takes to rise, and the 74 clocks it needs then, in milliseconds.
const POWER_MS: u64 = 10;
const WAKE_MS: u64 = 1;

/// The error for a command that no card answers, and the others of a request.
pub const ERR_SILENT: &str = "the card does not answer";
const ERR_STATUS: &str = "the controller reports an error";
const ERR_LATE: &str = "the controller takes too long";

/// What a card answers to a command (P 4.9).
#[derive(Clone, Copy, PartialEq)]
pub enum Answer {
    None,
    Short,
    /// One that holds no CRC and no index.
    Unchecked,
    /// One after which the card may be busy.
    Busy,
    /// One of 136 bits.
    Long,
}

#[derive(Clone, Copy)]
pub struct Command {
    index: u32,
    answer: Answer,
}

impl Command {
    pub const fn new(index: u32, answer: Answer) -> Command {
        Command { index, answer }
    }

    /// The upper half of [`COMMAND`].
    fn bits(self) -> u32 {
        let answer = match self.answer {
            Answer::None => 0,
            Answer::Long => 1 << 16 | CHECK_CRC,
            Answer::Unchecked => 2 << 16,
            Answer::Short => 2 << 16 | CHECK_CRC | CHECK_INDEX,
            Answer::Busy => 3 << 16 | CHECK_CRC | CHECK_INDEX,
        };
        self.index << 24 | answer
    }
}

const STOP: Command = Command::new(12, Answer::Busy);

/// The data of a transfer, which is of whole blocks.
pub enum Data<'a> {
    /// Fill `buf` with what comes after `skip` bytes.
    Read {
        skip: usize,
        buf: &'a mut [u8],
    },
    Write(&'a [u8]),
}

impl Data<'_> {
    pub fn blocks(&self) -> usize {
        match self {
            Data::Read { skip, buf } => (skip + buf.len()).div_ceil(BLOCK),
            Data::Write(data) => data.len().div_ceil(BLOCK),
        }
    }
}

pub struct Controller<R> {
    regs: R,

    /// The rate of its clock in hertz, from which the card's is made.
    base: u32,

    /// The events that the controller had and no wait has taken.  Its holders do nothing else, so
    /// that the condition of a sleep can take it.
    events: IrqLock<u32>,
    changed: Rendez,

    /// Whether there are interrupts, and a process that can sleep.
    is_live: AtomicBool,
}

/// Test `is_done` until it is true, or `ms` milliseconds have passed, and give whether it was.
pub fn poll(ms: u64, mut is_done: impl FnMut() -> crate::Result<bool>) -> crate::Result<bool> {
    let start = monotonic_ns();
    loop {
        let is_late = monotonic_ns().wrapping_sub(start) > ms * 1_000_000;
        if is_done()? {
            return Ok(true);
        }
        if is_late {
            return Ok(false);
        }
        core::hint::spin_loop();
    }
}

/// Have the controller behind `regs` not interrupt.
pub fn silence(regs: &impl Registers) {
    regs.write32(SIGNAL_ENABLE, 0);
}

impl<R: Registers> Controller<R> {
    /// Reset the controller, and give the card power and a clock of at most `hertz`.  `clock` is
    /// the rate of the controller's own, which counts when it doesn't say one.
    pub fn start(regs: R, clock: Option<u32>, hertz: u32) -> crate::Result<Controller<R>> {
        if regs.read32(VERSION) >> 16 & 0xff < 2 {
            return Err("the controller is older than version 3");
        }
        let base = match regs.read32(CAPABILITIES) >> 8 & 0xff {
            0 => clock.filter(|&hertz| hertz > 0).ok_or("the controller does not say its clock")?,
            mhz => mhz * 1_000_000,
        };
        let controller = Controller {
            regs,
            base,
            events: IrqLock::new("sd events", 0),
            changed: Rendez::new(),
            is_live: AtomicBool::new(false),
        };
        controller.reset(RESET_ALL)?;
        let regs = &controller.regs;
        silence(regs);
        regs.write32(STATUS_ENABLE, EVENTS);
        regs.write32(CONTROL, POWER);
        controller.pause(POWER_MS);
        controller.set_clock(hertz)?;
        controller.pause(WAKE_MS);
        Ok(controller)
    }

    /// Let `ms` milliseconds pass, with an eye on the controller.
    fn pause(&self, ms: u64) {
        let _ = poll(ms, || {
            self.regs.read32(PRESENT);
            Ok(false)
        });
    }

    /// Reset what `bits` say, and wait until that is done.
    fn reset(&self, bits: u32) -> crate::Result<()> {
        let clock = self.regs.read32(CLOCK) & !(0xff << 24);
        self.regs.write32(CLOCK, clock | bits);
        match poll(RESET_MS, || Ok(self.regs.read32(CLOCK) & bits == 0))? {
            true => Ok(()),
            false => Err("the controller does not end its reset"),
        }
    }

    /// Give the card a clock of at most `hertz` (H 3.2).
    pub fn set_clock(&self, hertz: u32) -> crate::Result<()> {
        let half = if self.base <= hertz { 0 } else { self.base.div_ceil(2 * hertz) };
        if half > 0x3ff {
            return Err("the controller's clock is too fast");
        }
        let clock = (half & 0xff) << 8 | (half >> 8) << 6 | LONGEST;
        self.regs.write32(CLOCK, self.regs.read32(CLOCK) & !CARD_CLOCK);
        self.regs.write32(CLOCK, clock | INTERNAL_CLOCK);
        if !poll(CLOCK_MS, || Ok(self.regs.read32(CLOCK) & IS_STABLE != 0))? {
            return Err("the controller's clock is not stable");
        }
        self.regs.write32(CLOCK, clock | INTERNAL_CLOCK | CARD_CLOCK);
        Ok(())
    }

    /// Use four data lines, as the card was told to.
    pub fn set_four_lines(&self) {
        self.regs.write32(CONTROL, POWER | FOUR_LINES);
    }

    pub fn go_live(&self) {
        self.is_live.store(true, Ordering::Release);
        self.regs.write32(SIGNAL_ENABLE, EVENTS);
    }

    /// Keep the events that the controller has, and wake who waits for one.
    pub fn interrupt(&self) {
        if self.gather() != 0 {
            self.changed.wakeup();
        }
    }

    /// Take the events from the controller, whose line falls, and give those not taken by a
    /// wait yet.
    fn gather(&self) -> u32 {
        self.events.with_leaf(|events| {
            let new = self.regs.read32(STATUS) & EVENTS;
            if new != 0 {
                self.regs.write32(STATUS, new);
            }
            *events |= new;
            *events
        })
    }

    /// Wait for `event`, or fail when there is an error first or it does not come.
    fn wait(&self, event: u32) -> crate::Result<()> {
        let is_there = |events: u32| events & (event | ERRORS) != 0;
        if self.is_live.load(Ordering::Acquire) {
            self.changed.tsleep(|| self.events.with_leaf(|events| is_there(*events)), STEP_MS);
        } else {
            poll(STEP_MS, || Ok(is_there(self.gather())))?;
        }
        let events = self.events.with_leaf(|events| {
            let had = *events;
            *events &= !event;
            had
        });
        match events {
            _ if events & NO_ANSWER != 0 => Err(ERR_SILENT),
            _ if events & ERRORS != 0 => Err(ERR_STATUS),
            _ if events & event != 0 => Ok(()),
            _ => Err(ERR_LATE),
        }
    }

    /// Test `is_done` as [`poll`] does, with sleeps between once there are processes.
    pub fn wait_for(
        &self,
        ms: u64,
        mut is_done: impl FnMut() -> crate::Result<bool>,
    ) -> crate::Result<bool> {
        let is_live = self.is_live.load(Ordering::Acquire);
        poll(ms, || {
            let is_done = is_done()?;
            if !is_done && is_live {
                crate::sleep::sleep_ms_uninterrupted(1);
            }
            Ok(is_done)
        })
    }

    /// Issue `command` with the transfer mode and the flags `more`, and wait for its answer.
    fn issue(&self, command: Command, argument: u32, more: u32) -> crate::Result<u32> {
        let uses_data = more & HAS_DATA != 0 || command.answer == Answer::Busy;
        let is_free = |present: u32| {
            present & INHIBIT == 0
                && (present & INHIBIT_DATA == 0 || !uses_data || more & IS_ABORT != 0)
        };
        if !poll(RESET_MS, || Ok(is_free(self.regs.read32(PRESENT))))? {
            return Err(ERR_LATE);
        }
        self.gather();
        self.events.with_leaf(|events| *events = 0);
        self.regs.write32(ARGUMENT, argument);
        self.regs.write32(COMMAND, command.bits() | more);
        self.wait(COMMAND_DONE)?;
        let answer = self.regs.read32(RESPONSE);
        if command.answer == Answer::Busy {
            self.wait(TRANSFER_DONE)?;
        }
        Ok(answer)
    }

    /// Do a command without data, and give the first word of its answer.  After an error the
    /// lines are free again.
    pub fn command(&self, command: Command, argument: u32) -> crate::Result<u32> {
        self.issue(command, argument, 0).inspect_err(|_| {
            self.free_lines();
        })
    }

    /// The answer of 136 bits to the last command, without its lowest 8 bits.
    pub fn long_answer(&self) -> u128 {
        (0..4).fold(0, |answer, n| {
            answer | u128::from(self.regs.read32(RESPONSE + 4 * n)) << (32 * n)
        })
    }

    /// Do a command with `data`, if the card takes it (H 3.7.2.1).
    /// The card stops by itself after more than one block, and [`stop_answer`] is what it said
    /// to that.  [`free_lines`] and [`stop`] must follow an error.
    ///
    /// [`stop_answer`]: Controller::stop_answer
    /// [`free_lines`]: Controller::free_lines
    /// [`stop`]: Controller::stop
    pub fn transfer(&self, command: Command, argument: u32, data: Data) -> crate::Result<()> {
        let blocks = data.blocks();
        let is_read = matches!(data, Data::Read { .. });
        let many = if blocks > 1 { MANY | COUNTED | AUTO_STOP } else { 0 };
        let direction = if is_read { TO_HOST } else { 0 };
        self.regs.write32(BLOCKS, (blocks as u32) << 16 | BLOCK as u32);
        super::checked(self.issue(command, argument, HAS_DATA | many | direction)?)?;
        match data {
            Data::Read { skip, buf } => {
                for block in 0..blocks {
                    self.wait(READ_READY)?;
                    self.read_block((block * BLOCK) as isize - skip as isize, buf);
                }
            }
            Data::Write(data) => {
                for block in data.chunks(BLOCK) {
                    self.wait(WRITE_READY)?;
                    for word in block.as_chunks().0 {
                        self.regs.write32(PORT, u32::from_le_bytes(*word));
                    }
                }
            }
        }
        self.wait(TRANSFER_DONE)
    }

    /// Read a block from the port, of which the first byte belongs at `at` in `buf`.  What is
    /// before or after `buf` is dropped.
    fn read_block(&self, at: isize, buf: &mut [u8]) {
        for n in 0..BLOCK / 4 {
            let word = self.regs.read32(PORT).to_le_bytes();
            let start = at + 4 * n as isize;
            for (n, byte) in word.into_iter().enumerate() {
                let place = usize::try_from(start + n as isize).ok();
                if let Some(place) = place.and_then(|place| buf.get_mut(place)) {
                    *place = byte;
                }
            }
        }
    }

    /// The card's answer to the stop that ended the last transfer of more than one block.
    pub fn stop_answer(&self) -> u32 {
        self.regs.read32(STOP_RESPONSE)
    }

    /// Give up what the controller does on the lines.
    pub fn free_lines(&self) {
        let _ = self.reset(RESET_LINES);
    }

    /// Have the card end its transfer.  One that has none doesn't answer.
    pub fn stop(&self) {
        let _ = self.issue(STOP, 0, IS_ABORT);
        self.free_lines();
    }
}
