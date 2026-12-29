//! An SD card behind a standard host controller, as a [`Disk`].
//!
//! The facts are in `spike/reference/sd.md`, from the SD Association's simplified
//! specifications: P is the physical layer's, 9.10, and H the host controller's, 4.20.
//!
//! [`Card::start`] finds out what card there is, at boot, while it watches the controller.
//! After [`Card::go_live`] a process sleeps for each step of its request until the
//! controller interrupts.  Requests take turns.  To wait for the turn can be interrupted, and a
//! request that has begun goes on to its end, so a process that is killed leaves no transfer half
//! done.  Every wait for the controller has a limit, as a card can be pulled out.
//!
//! The data goes through the controller's port, word by word, so no memory is shared with a
//! device.
//!
//! # What lasts
//!
//! A card may have a cache, which is off until the host enables it (P 4.17), and this driver
//! doesn't.  So what is written lasts once the card has programmed it.  A write waits for that, and
//! fails if the card says that something went wrong.  There is nothing left for a
//! flush.

mod host;

use crate::dev::ERR_PERM;
use crate::devsd::{Disk, ERR_IO, Geometry};
use crate::qlock::QLock;
use host::{Answer, Command, Controller, Data};
pub use host::{Registers, silence};

/// The bytes of a block of every transfer.
const BLOCK: usize = 512;

/// The clock while the card is identified, and after that, in hertz (H 2.2.15).
const SLOW: u32 = 400_000;
const FULL: u32 = 25_000_000;

/// The commands (P 4.7.4).
const GO_IDLE: Command = Command::new(0, Answer::None);
const ALL_SEND_CID: Command = Command::new(2, Answer::Long);
const SEND_RCA: Command = Command::new(3, Answer::Short);
const SET_BUS_WIDTH: Command = Command::new(6, Answer::Short);
const SELECT: Command = Command::new(7, Answer::Busy);
const SEND_IF_COND: Command = Command::new(8, Answer::Short);
const SEND_CSD: Command = Command::new(9, Answer::Long);
const SEND_STATUS: Command = Command::new(13, Answer::Short);
const SET_BLOCK_LEN: Command = Command::new(16, Answer::Short);
const READ: Command = Command::new(17, Answer::Short);
const READ_MANY: Command = Command::new(18, Answer::Short);
const WRITE: Command = Command::new(24, Answer::Short);
const WRITE_MANY: Command = Command::new(25, Answer::Short);
const SEND_OP_COND: Command = Command::new(41, Answer::Unchecked);
const APP: Command = Command::new(55, Answer::Short);

/// The argument of [`SEND_IF_COND`]: 3.3 V, and a pattern that the card gives back.
const IF_COND: u32 = 0x1aa;

/// The argument and the answer of [`SEND_OP_COND`] (P 4.2.3.1): the voltages about 3.3 V, that the
/// host knows cards which count blocks, that the card is ready, and that it is one.
const VOLTAGES: u32 = 0xff_8000;
const HIGH_CAPACITY: u32 = 1 << 30;
const READY: u32 = 1 << 31;

/// How long a card may take to get ready, and to program what was written, in milliseconds
/// (P 4.2.3, 4.6.2).
const READY_MS: u64 = 1500;
const PROGRAM_MS: u64 = 1000;

/// The card's status (P 4.10.1): the errors, that it takes data, and the state, which is
/// [`TRANSFER`] when it waits for a command, and [`SENDING`] or [`RECEIVING`] in a transfer.
const ERRORS: u32 = 0xfdf9_8008;
const OUT_OF_RANGE: u32 = 1 << 31;
const READY_FOR_DATA: u32 = 1 << 8;
const TRANSFER: u32 = 4;
const SENDING: u32 = 5;
const RECEIVING: u32 = 6;

/// A card and its controller.
pub struct Card<R> {
    controller: Controller<R>,
    geometry: Geometry,

    /// The card's address on the bus, in the upper half.
    address: u32,

    /// Whether an address on the card is a block's number, not a byte's.
    counts_blocks: bool,
    turn: QLock<()>,
}

impl<R: Registers> Card<R> {
    /// Start the controller behind `regs` and the card in it.  `None` is that there is no card.
    /// The interrupts stay off.  `clock` is the rate of the controller's clock in hertz, for one
    /// that doesn't say it.
    pub fn start(regs: R, clock: Option<u32>) -> crate::Result<Option<Card<R>>> {
        let controller = Controller::start(regs, clock, SLOW)?;
        let ask = |command, argument| controller.command(command, argument);
        ask(GO_IDLE, 0)?;
        let is_version_2 = match ask(SEND_IF_COND, IF_COND) {
            Ok(answer) if answer & 0xfff == IF_COND => true,
            Ok(_) => return Err("the card does not work with 3.3 V"),
            Err(host::ERR_SILENT) => false,
            Err(err) => return Err(err),
        };
        let argument = VOLTAGES | if is_version_2 { HIGH_CAPACITY } else { 0 };
        let mut condition = 0;
        let is_ready = host::poll(READY_MS, || {
            condition = ask(APP, 0).and_then(|_| ask(SEND_OP_COND, argument))?;
            Ok(condition & READY != 0)
        });
        match is_ready {
            Ok(true) => {}
            Ok(false) => return Err("the card does not get ready"),
            Err(host::ERR_SILENT) if !is_version_2 => return Ok(None),
            Err(err) => return Err(err),
        }
        let counts_blocks = condition & HIGH_CAPACITY != 0;

        ask(ALL_SEND_CID, 0)?;
        let address = ask(SEND_RCA, 0)? & 0xffff_0000;
        ask(SEND_CSD, address)?;
        let geometry = geometry(controller.long_answer())?;
        checked(ask(SELECT, address)?)?;
        checked(ask(APP, address)?)?;
        checked(ask(SET_BUS_WIDTH, 2)?)?;
        controller.set_four_lines();
        if !counts_blocks {
            checked(ask(SET_BLOCK_LEN, BLOCK as u32)?)?;
        }
        controller.set_clock(FULL)?;
        let turn = QLock::new(());
        Ok(Some(Card { controller, geometry, address, counts_blocks, turn }))
    }

    /// Have the controller interrupt from now on, for which [`interrupt`](Card::interrupt) must
    /// be called, and requests come from processes.
    pub fn go_live(&self) {
        self.controller.go_live();
    }

    /// Take the controller's interrupt.
    pub fn interrupt(&self) {
        self.controller.interrupt();
    }

    /// Transfer the blocks from `sector` on that `data` is.  After an error the card is made to
    /// wait for the next command.
    ///
    /// The card says how a transfer of many blocks went as it stops, and only then: the errors
    /// are gone from its status after that.  The controller may end the transfer before it has that
    /// answer (H 2.2.18), but takes no command before, so a write looks at it after the card's
    /// status.  It may say that it is out of range after a read of
    /// its last block, then or in its next answer, which means nothing (P 4.3.3, H 3.7.1.2).
    fn transfer(&self, sector: u64, data: Data) -> crate::Result<()> {
        let is_read = matches!(data, Data::Read { .. });
        let command = match (is_read, data.blocks() > 1) {
            (true, false) => READ,
            (true, true) => READ_MANY,
            (false, false) => WRITE,
            (false, true) => WRITE_MANY,
        };
        let is_many = data.blocks() > 1;
        let is_last = sector + data.blocks() as u64 == self.geometry.sectors;
        let ignores_range = is_many && is_read && is_last;
        let ignored = if ignores_range { OUT_OF_RANGE } else { 0 };
        let unit = if self.counts_blocks { 1 } else { BLOCK as u64 };
        let argument = u32::try_from(sector * unit).map_err(|_| ERR_IO)?;
        let done = self
            .controller
            .transfer(command, argument, data)
            .and_then(|()| match (is_read, ignores_range) {
                (false, _) => self.settle(),
                (true, true) => checked(self.status()? & !ignored),
                (true, false) => Ok(()),
            })
            .and_then(|()| match is_many {
                true => checked(self.controller.stop_answer() & !ignored),
                false => Ok(()),
            });
        done.map_err(|_| {
            self.recover();
            ERR_IO
        })
    }

    fn status(&self) -> crate::Result<u32> {
        self.controller.command(SEND_STATUS, self.address)
    }

    /// Have the card wait for a command after an error (H 3.8.1).  One that programs does not take
    /// the stop, and is given its time.
    fn recover(&self) {
        self.controller.free_lines();
        for _ in 0..2 {
            self.controller.stop();
            let is_done = self.controller.wait_for(PROGRAM_MS, || match self.status()? {
                status if matches!(state(status), SENDING | RECEIVING) => Err(ERR_IO),
                status => Ok(is_idle(status)),
            });
            if is_done == Ok(true) {
                return;
            }
        }
    }

    /// Wait until the card has programmed what it was given, and fail if it says that something
    /// went wrong.
    fn settle(&self) -> crate::Result<()> {
        let is_done = self.controller.wait_for(PROGRAM_MS, || {
            let status = self.status()?;
            checked(status)?;
            Ok(is_idle(status))
        })?;
        if is_done { Ok(()) } else { Err(ERR_IO) }
    }
}

/// The state in the card's `status`.
fn state(status: u32) -> u32 {
    status >> 9 & 0xf
}

/// Whether the card waits for a command, by its `status`.
fn is_idle(status: u32) -> bool {
    status & READY_FOR_DATA != 0 && state(status) == TRANSFER
}

/// Fail if the card's `status` has an error.
fn checked(status: u32) -> crate::Result<()> {
    if status & ERRORS == 0 { Ok(()) } else { Err(ERR_IO) }
}

/// What the card's CSD register says of its size (P 5.3).  `csd` has the register's bit 8 in its
/// bit 0.
fn geometry(csd: u128) -> crate::Result<Geometry> {
    let field = |high: u32, low: u32| (csd >> (low - 8)) as u64 & ((1 << (high - low + 1)) - 1);
    let sectors = match field(127, 126) {
        0 => {
            let blocks = (field(73, 62) + 1) << (field(49, 47) + 2);
            let block_len = 1 << field(83, 80);
            blocks * block_len / BLOCK as u64
        }
        1 => (field(69, 48) + 1) * 1024,
        _ => return Err("the card is of a kind that is not known"),
    };
    let is_read_only = field(13, 12) != 0 || field(9, 9) != 0;
    Ok(Geometry { sectors, sector_size: BLOCK, is_read_only })
}

impl<R: Registers + Sync> Disk for Card<R> {
    fn geometry(&self) -> Geometry {
        self.geometry
    }

    fn read(&self, sector: u64, skip: usize, buf: &mut [u8]) -> crate::Result<()> {
        self.geometry.check(sector, (skip + buf.len()).next_multiple_of(BLOCK))?;
        self.turn.with_interruptible(|_| self.transfer(sector, Data::Read { skip, buf }))
    }

    fn write(&self, sector: u64, data: &[u8]) -> crate::Result<()> {
        if self.geometry.is_read_only {
            return Err(ERR_PERM);
        }
        self.geometry.check(sector, data.len())?;
        self.turn.with_interruptible(|_| self.transfer(sector, Data::Write(data)))
    }

    /// Every write has waited until it lasts.
    fn flush(&self) -> crate::Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests;
