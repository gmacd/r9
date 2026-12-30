//! Stops RP1's Ethernet MAC, which the firmware boots over.
//!
//! The firmware may leave it receiving, and the reset of the PCIe link doesn't reset what
//! is in RP1.  With RP1 a bus master, the MAC would then write each packet that comes to
//! wherever its old buffers were.  So [`stop`] turns it off before that, on every boot, and
//! prints what the firmware left.  RP1 is kept from memory if the MAC can't be stopped, but
//! not if none answers, as it is most likely off then.
//!
//! The PHY, the clocks, and what RP1 has around the MAC stay as they are.  With the clock
//! for sending off the MAC may still receive, because the PHY brings the clock for that.
//!
//! It takes 2 ms, and [`WATCH_NS`] more if the MAC was receiving.
//!
//! The registers and the order are those of `spike/hardware/rp1-ethernet.md`, part 1.
//! No register says that the MAC's last write has left it, so 1 ms has to do for that.

use core::fmt;

use port::Result;
use port::fdt::DeviceTree;
use port::mem::PhysRange;
#[cfg(not(test))]
use port::println;

use crate::deviceutil::{self, BusErrors, Print, Registers, complete_accesses};
use crate::pcie;
use crate::timer::{self, Wait};

const COMPATIBLE: &str = "raspberrypi,rp1-gem";

/// The MAC's registers here end before this offset.
const REGS_LEN: usize = 0x660;

const CONTROL: usize = 0x000;
const CONTROL_RECEIVE: u32 = 1 << 2;
const CONTROL_SEND: u32 = 1 << 3;
const CONTROL_BOTH: u32 = CONTROL_RECEIVE | CONTROL_SEND;

/// What starts to send, halts the transmitter, and has the link idle at low power.
const CONTROL_ACTIONS: u32 = 1 << 9 | 1 << 10 | 1 << 19;

const DMA: usize = 0x010;
const DMA_64_BIT: u32 = 1 << 30;

/// The statuses of both ways, whose bits a 1 clears.
const SEND_STATUS: usize = 0x014;
const SEND_STATUS_ACTIVE: u32 = 1 << 3;
const SEND_STATUS_BUS_ERROR: u32 = 1 << 8;
const RECEIVE_STATUS: usize = 0x020;
const RECEIVE_STATUS_BUS_ERROR: u32 = 1 << 3;

/// Where the MAC is in the rings of queue 0, and the high words of all queues.
const RECEIVE_POINTER: usize = 0x018;
const SEND_POINTER: usize = 0x01c;
const SEND_POINTER_HIGH: usize = 0x4c8;
const RECEIVE_POINTER_HIGH: usize = 0x4d4;

/// The mask of queue 0's interrupts, which can only be read.
const INTERRUPT_MASK: usize = 0x030;

/// The kind in bits 27:16, 2 or more for this family, and the revision in 15:0.
const IDENTITY: usize = 0x0fc;
const IDENTITY_KIND_SHIFT: u32 = 16;
const IDENTITY_KIND: u32 = 0xfff;
const LEAST_KIND: u32 = 2;

/// What the identity reads as when no MAC answers.
const NO_MAC: [u32; 2] = [0, !0];

/// Bit 23 is 1 if reading an interrupt status clears it, and 0 if a 1 does.
const BUILD_1: usize = 0x280;
const BUILD_1_READ_CLEARS: u32 = 1 << 23;

/// Bits 7:1 say which of the queues 7 to 1 exist.
const BUILD_6: usize = 0x294;
const BUILD_6_QUEUES: u32 = 0xfe;

/// RP1's own registers for the MAC, from the MAC's: control, status and clock generator.
const AROUND: u64 = 0x4000;
const AROUND_REGS: [usize; 3] = [0x00, 0x04, 0x14];

/// The page of the clock registers among RP1's peripherals, and there the control and the
/// divisor of the clock for sending and of that for time stamps.
const CLOCKS: u64 = 0x1_8000;
const CLOCK_ETH: [usize; 2] = [0x64, 0x68];
const CLOCK_TSU: [usize; 2] = [0x134, 0x138];
const CLOCK_ENABLE: u32 = 1 << 11;

/// How long to watch whether the receive pointer moves, if the MAC is receiving.
const WATCH_NS: u64 = 100_000_000;

/// How long what is under way gets to end, and then how long the pointer has to stay.
const SETTLE_NS: u64 = 1_000_000;

fn interrupt_status(queue: usize) -> usize {
    if queue == 0 { 0x024 } else { 0x400 + 4 * (queue - 1) }
}

fn interrupt_disable(queue: usize) -> usize {
    if queue == 0 { 0x02c } else { 0x620 + 4 * (queue - 1) }
}

/// What the firmware left in the MAC.
struct Left {
    identity: u32,
    control: u32,
    dma: u32,
    send_status: u32,
    receive_status: u32,
    receive_pointer: u64,
    send_pointer: u64,
    moves: bool,
    build_1: u32,

    /// A bit for each queue that exists.
    queues: u32,
    interrupts: u32,
}

impl Left {
    /// Read it from the MAC with the identity `identity`.  This writes nothing, but may
    /// clear the interrupts' status, which is why that comes last.
    fn read(regs: &impl Registers, identity: u32, wait: &Wait<'_>) -> Self {
        let dma = regs.read32(DMA);
        let pointer = |low, high| {
            let high = if dma & DMA_64_BIT != 0 { regs.read32(high) } else { 0 };
            u64::from(high) << 32 | u64::from(regs.read32(low))
        };
        let receive_pointer = || pointer(RECEIVE_POINTER, RECEIVE_POINTER_HIGH);
        let mut left = Self {
            identity,
            control: regs.read32(CONTROL),
            dma,
            send_status: regs.read32(SEND_STATUS),
            receive_status: regs.read32(RECEIVE_STATUS),
            receive_pointer: receive_pointer(),
            send_pointer: pointer(SEND_POINTER, SEND_POINTER_HIGH),
            moves: false,
            build_1: regs.read32(BUILD_1),
            queues: regs.read32(BUILD_6) & BUILD_6_QUEUES | 1,
            interrupts: 0,
        };
        if left.control & CONTROL_RECEIVE != 0 {
            wait(WATCH_NS, &mut || false);
            left.moves = receive_pointer() != left.receive_pointer;
        }
        left.interrupts = regs.read32(interrupt_status(0));
        left
    }

    fn queues(&self) -> impl Iterator<Item = usize> {
        let queues = self.queues;
        (0..8).filter(move |queue| queues >> queue & 1 != 0)
    }
}

impl fmt::Display for Left {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { identity, control, send_status, receive_status, .. } = self;
        let Self { receive_pointer, send_pointer, queues, interrupts, .. } = self;
        let does = match (control & CONTROL_RECEIVE != 0, control & CONTROL_SEND != 0) {
            (true, true) => "receiving and sending",
            (true, false) => "receiving",
            (false, true) => "sending",
            (false, false) => "stopped",
        };
        let moves = match (control & CONTROL_RECEIVE != 0, self.moves) {
            (true, true) => " moving",
            (true, false) => " not moving",
            (false, _) => "",
        };
        let bits = if self.dma & DMA_64_BIT != 0 { 64 } else { 32 };
        let has_error = receive_status & RECEIVE_STATUS_BUS_ERROR != 0
            || send_status & SEND_STATUS_BUS_ERROR != 0;
        let error = if has_error { "bus error" } else { "no bus error" };
        let clears = if self.build_1 & BUILD_1_READ_CLEARS != 0 { "read" } else { "write" };
        write!(
            f,
            "id {identity:#010x}, control {control:#x} ({does}), rx at {receive_pointer:#x}{moves}, \
             tx at {send_pointer:#x}, {bits}-bit, {error} (rx {receive_status:#x}, tx {send_status:#x}), \
             queues {queues:#x}, irq {interrupts:#x} cleared by {clears}"
        )
    }
}

/// Whether the identity of a MAC that answers is of this family.
fn is_known(identity: u32) -> bool {
    identity >> IDENTITY_KIND_SHIFT & IDENTITY_KIND >= LEAST_KIND
}

/// Stop the MAC, mask its interrupts, and clear what is pending.  An error says why it may
/// still run.
fn stop_mac(regs: &impl Registers, left: &Left, wait: &Wait<'_>) -> Result<()> {
    let is_off = |control| control & CONTROL_BOTH == 0;
    let off = left.control & !(CONTROL_BOTH | CONTROL_ACTIONS);
    let mut stays_off = is_off(regs.write32_and_wait(CONTROL, off));
    for queue in left.queues() {
        regs.write32(interrupt_disable(queue), !0);
    }
    regs.read32(INTERRUPT_MASK);
    complete_accesses();

    wait(SETTLE_NS, &mut || false);
    let pointer = regs.read32(RECEIVE_POINTER);
    let is_sending = regs.read32(SEND_STATUS) & SEND_STATUS_ACTIVE != 0;
    wait(SETTLE_NS, &mut || false);
    let moves = regs.read32(RECEIVE_POINTER) != pointer;
    stays_off &= is_off(regs.read32(CONTROL));

    regs.write32(SEND_STATUS, !0);
    regs.write32(RECEIVE_STATUS, !0);
    for queue in left.queues() {
        regs.read32(interrupt_status(queue));
        if left.build_1 & BUILD_1_READ_CLEARS == 0 {
            regs.write32(interrupt_status(queue), !0);
        }
    }
    regs.read32(IDENTITY);
    complete_accesses();

    if !stays_off {
        Err("it doesn't turn off")
    } else if is_sending {
        Err("its transmitter stays active")
    } else if moves {
        Err("its receive pointer still moves")
    } else {
        Ok(())
    }
}

/// Print the MAC's two clocks, and what RP1 has around the MAC at `mac` among its
/// peripherals.
fn print_around<R: Registers>(rp1: &pcie::Rp1<R>, mac: u64, print: &mut Print<'_>) -> Result<()> {
    let clocks = rp1.map_peripherals(CLOCKS)?;
    let around = rp1.map_peripherals(mac + AROUND)?;
    let clock = |regs: [usize; 2]| {
        let [control, divisor] = regs.map(|reg| clocks.read32(reg));
        let is_on = if control & CLOCK_ENABLE != 0 { "on" } else { "off" };
        fmt::from_fn(move |f| write!(f, "{is_on} ({control:#x}, {divisor:#x})"))
    };
    let (eth, tsu) = (clock(CLOCK_ETH), clock(CLOCK_TSU));
    let [control, status, generator] = AROUND_REGS.map(|reg| around.read32(reg));
    print(format_args!(
        "clk_eth {eth}, clk_eth_tsu {tsu}, cfg {control:#x} {status:#x} {generator:#x}"
    ));
    Ok(())
}

/// Print how the firmware left the MAC whose registers are at `range` by the tree, and stop
/// it.  An error says why it may still run.
///
/// One that doesn't answer is left alone, and is no error: it is most likely off, and without
/// memory for RP1 there is no USB.
fn look_and_stop<R: Registers>(
    range: PhysRange,
    rp1: &pcie::Rp1<R>,
    wait: &Wait<'_>,
    errors: &mut BusErrors<'_>,
    print: &mut Print<'_>,
) -> Result<()> {
    if range.size() < REGS_LEN {
        return Err("it has too few registers in the tree");
    }
    let regs = rp1.map_device(range)?;
    let start = rp1.peripherals_address().ok_or("no outbound window covers rp1")?;
    if let Err(msg) = print_around(rp1, range.start.addr() - start, print) {
        print(format_args!("its clocks can't be read: {msg}"));
    }
    errors.check(format_args!("after reading what is around the mac"), print);

    let identity = regs.read32(IDENTITY);
    errors.check(format_args!("after the mac's first read"), print);
    if NO_MAC.contains(&identity) {
        print(format_args!("id {identity:#010x}: no mac answers, left alone"));
        return Ok(());
    }
    if !is_known(identity) {
        print(format_args!("id {identity:#010x}"));
        return Err("it is no known mac");
    }
    let left = Left::read(&regs, identity, wait);
    print(format_args!("firmware left {left}"));
    let result = stop_mac(&regs, &left, wait);
    errors.check(format_args!("after the stop"), print);
    result
}

/// Do as [`stop`] does.  `bus_error` says whether a bus error is pending.
///
/// The node counts even if the tree has it disabled, as the firmware may have used the MAC
/// all the same.
fn stop_in<R: Registers>(
    dt: &DeviceTree,
    rp1: &mut pcie::Rp1<R>,
    wait: &Wait<'_>,
    bus_error: &dyn Fn() -> bool,
    print: &mut Print<'_>,
) {
    let Some(node) = dt.find_compatible(COMPATIBLE).next() else {
        return;
    };
    let mut errors = BusErrors::new(bus_error);
    errors.check(format_args!("before the ethernet is touched"), print);
    let result = dt
        .node_reg(node, 0)
        .ok_or("it has no registers in the tree")
        .and_then(|range| look_and_stop(range, rp1, wait, &mut errors, print));
    if let Err(msg) = result {
        print(format_args!("can't be stopped, so rp1 is kept from memory: {msg}"));
        rp1.keep_from_memory();
    }
}

/// Stop RP1's Ethernet MAC, and print how the firmware left it.  Does nothing on a machine
/// without it.  RP1 must not be a bus master yet, and it stays kept from memory if the MAC
/// can't be stopped.
pub fn stop(dt: &DeviceTree, rp1: Option<&mut pcie::Rp1>) {
    if let Some(rp1) = rp1 {
        let bus_error = &deviceutil::serror_is_pending;
        stop_in(dt, rp1, &timer::wait_for, bus_error, &mut |line| println!("ethernet: {line}"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcie::tests::{Board, FakeRegisters, Peripheral, WAIT, placed_rp1, wait_on};
    use std::cell::{Cell, RefCell};
    use std::rc::Rc;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    /// Where the tree has the MAC, by CPU address, and its offset in BAR1.
    const MAC: PhysRange = PhysRange::with_end(0x1f_0010_0000, 0x1f_0010_4000);
    const OFFSET: u64 = 0x10_0000;

    /// The registers, by the numbers of the sheet.
    const RECEIVE_RING: u32 = 0x3b41_2000;
    const SEND_RING: u32 = 0x3b41_8000;
    const MASKS: [u64; 8] = [0x02c, 0x620, 0x624, 0x628, 0x62c, 0x630, 0x634, 0x638];
    const STATUSES: [u64; 8] = [0x024, 0x400, 0x404, 0x408, 0x40c, 0x410, 0x414, 0x418];

    /// A MAC, which checks that each access is one that belongs in the stop.
    #[derive(Clone)]
    struct Mac {
        identity: u32,
        identity_read: bool,
        control: u32,
        dma: u32,
        send_status: u32,
        receive_status: u32,

        /// The high words of the rings of receiving and of sending.
        high: [u32; 2],
        queues: u32,
        read_clears: bool,
        pending: [u32; 8],
        masked: [bool; 8],

        /// Where the transmitter is in its ring.
        sent: u32,

        /// When it stopped receiving, and how long the pointer goes on after that.
        stopped_at: Option<u64>,
        runs_on_ns: u64,

        /// The transmitter stays active, the enables stay on, and they come on again.
        stays_active: bool,
        ignores_control: bool,
        turns_on_again: bool,

        /// All registers read as ones once the identity was read.
        vanishes: bool,
    }

    impl Mac {
        /// Receiving and sending, with something pending everywhere.
        fn running() -> Self {
            Self {
                identity: 0x0007_0109,
                identity_read: false,
                control: 0x0008_061c,
                dma: 0x4018_0f10,
                send_status: 0x29,
                receive_status: 0x2,
                high: [0x10, 0x11],
                queues: 0x2,
                read_clears: true,
                pending: [0x82, 0x2, 0, 0, 0, 0, 0, 0],
                masked: [false; 8],
                sent: 0x40,
                stopped_at: None,
                runs_on_ns: 0,
                stays_active: false,
                ignores_control: false,
                turns_on_again: false,
                vanishes: false,
            }
        }

        fn stopped() -> Self {
            Self {
                control: 0x10,
                dma: 0x0002_0704,
                send_status: 0,
                receive_status: 0,
                queues: 0,
                pending: [0; 8],
                sent: 0,
                stopped_at: Some(0),
                ..Self::running()
            }
        }

        fn has_queue(&self, queue: usize) -> bool {
            queue == 0 || self.queues >> queue & 1 != 0
        }

        fn queue(&self, registers: [u64; 8], reg: u64) -> Option<usize> {
            let queue = registers.iter().position(|at| *at == reg)?;
            assert!(self.has_queue(queue), "queue {queue} doesn't exist");
            Some(queue)
        }

        fn received(&self, now: u64) -> u32 {
            let end = self.stopped_at.map_or(now, |at| now.min(at.saturating_add(self.runs_on_ns)));
            (end / 100_000) as u32 * 16
        }

        fn is_quiet(&self) -> bool {
            self.control & 0xc == 0
                && self.pending == [0; 8]
                && (0..8).all(|queue| self.masked[queue] == self.has_queue(queue))
                && self.send_status & !0x8 == 0
                && self.receive_status == 0
        }
    }

    impl Peripheral for Rc<RefCell<Mac>> {
        fn read(&mut self, now: u64, offset: u64) -> u32 {
            let mac = &mut *self.borrow_mut();
            let reg = offset - OFFSET;
            if reg == 0x0fc {
                mac.identity_read = true;
                return mac.identity;
            }
            assert!(mac.identity_read, "{reg:#x} is read before the identity");
            if mac.vanishes {
                return !0;
            }
            if let Some(queue) = mac.queue(STATUSES, reg) {
                let pending = mac.pending[queue];
                if mac.read_clears {
                    mac.pending[queue] = 0;
                }
                return pending;
            }
            match reg {
                0x000 if mac.turns_on_again && mac.stopped_at.is_some_and(|at| now > at) => {
                    mac.control | 0x4
                }
                0x000 => mac.control,
                0x010 => mac.dma,
                0x014 => mac.send_status,
                0x018 => RECEIVE_RING + mac.received(now),
                0x01c => SEND_RING + mac.sent,
                0x020 => mac.receive_status,
                0x030 => !0,
                0x280 => u32::from(mac.read_clears) << 23 | 0x0270_1111,
                0x294 => mac.queues | 0x0080_0000,
                0x4d4 => mac.high[0],
                0x4c8 => mac.high[1],
                _ => panic!("a read of the mac at {reg:#x}"),
            }
        }

        fn write(&mut self, now: u64, offset: u64, value: u32) {
            let mac = &mut *self.borrow_mut();
            let reg = offset - OFFSET;
            assert_eq!(mac.identity, 0x0007_0109, "a write to what is no mac");
            if mac.vanishes || reg == 0x000 && mac.ignores_control {
                return;
            }
            if let Some(queue) = mac.queue(MASKS, reg) {
                assert_eq!(value, !0);
                mac.masked[queue] = true;
                return;
            }
            if let Some(queue) = mac.queue(STATUSES, reg) {
                assert!(!mac.read_clears, "a write to a status that reading clears");
                mac.pending[queue] &= !value;
                return;
            }
            match reg {
                0x000 => {
                    assert_eq!(value, mac.control & !0x0008_060c, "the other bits stay");
                    mac.control = value;
                    mac.stopped_at.get_or_insert(now);
                    mac.sent = 0;
                    if !mac.stays_active {
                        mac.send_status &= !0x8;
                    }
                }
                0x014 => mac.send_status &= !value | 0x8,
                0x020 => mac.receive_status &= !value,
                _ => panic!("a write to the mac at {reg:#x}"),
            }
        }
    }

    type Shared = Rc<RefCell<Mac>>;

    /// RP1 with a MAC in it, whose clock for sending is on.
    fn board_with(mac: Mac) -> (pcie::Rp1<FakeRegisters>, Rc<RefCell<Board>>, Shared) {
        let (rp1, board) = placed_rp1(Board::new());
        board.borrow_mut().rp1_regs.extend([
            (0x1_8064, 0x840),
            (0x1_8068, 4),
            (0x1_8134, 0),
            (0x1_8138, 1),
            (0x10_4000, 0),
            (0x10_4004, 0xd),
            (0x10_4014, 0x80),
        ]);
        let mac = Rc::new(RefCell::new(mac));
        board.borrow_mut().ethernet = Some(Box::new(mac.clone()));
        (rp1, board, mac)
    }

    /// Stop `mac`.  Returns what came of it, the lines, and the MAC and the writes after it.
    /// Every line but those of bus errors comes before the first write.
    fn stop(mac: Mac) -> (Result<()>, Vec<String>, Mac, Vec<(usize, u32)>) {
        stop_with(mac, &|| false)
    }

    fn stop_with(
        mac: Mac,
        bus_error: &dyn Fn() -> bool,
    ) -> (Result<()>, Vec<String>, Mac, Vec<(usize, u32)>) {
        let (rp1, board, mac) = board_with(mac);
        let mut lines = vec![];
        let print = &mut |line: fmt::Arguments<'_>| {
            let line = line.to_string();
            let wrote = board.borrow().writes.iter().any(|(at, _)| *at != WAIT);
            assert!(!wrote || line.contains("serror"), "printed after a write: {line}");
            lines.push(line);
        };
        let mut errors = BusErrors::new(bus_error);
        let result = look_and_stop(MAC, &rp1, &wait_on(&board), &mut errors, print);
        board.borrow().check_all_arrived();
        let writes = board.borrow().writes.clone();
        let mac = mac.borrow().clone();
        (result, lines, mac, writes)
    }

    const AROUND_LINE: &str =
        "clk_eth on (0x840, 0x4), clk_eth_tsu off (0x0, 0x1), cfg 0x0 0xd 0x80";

    #[test]
    fn a_running_mac_is_printed_and_stopped() {
        let (result, lines, mac, writes) = stop(Mac::running());
        assert_eq!(result, Ok(()));
        let at = |time: u32| 0x10_0000_0000 + u64::from(RECEIVE_RING + time / 100 * 16);
        let start = (mac.stopped_at.unwrap() - WATCH_NS) / 1000;
        assert_eq!(
            lines,
            [
                AROUND_LINE.to_string(),
                format!(
                    "firmware left id 0x00070109, control 0x8061c (receiving and sending), \
                     rx at {:#x} moving, tx at 0x113b418040, 64-bit, \
                     no bus error (rx 0x2, tx 0x29), queues 0x3, irq 0x82 cleared by read",
                    at(start as u32)
                ),
            ]
        );
        assert!(mac.is_quiet());
        let base = MAC.start.addr() as usize;
        assert_eq!(
            writes,
            [
                (WAIT, 100_000),
                (base, 0x10),
                (base + 0x2c, !0),
                (base + 0x620, !0),
                (WAIT, 1000),
                (WAIT, 1000),
                (base + 0x14, !0),
                (base + 0x20, !0),
            ]
        );
    }

    #[test]
    fn a_stopped_mac_is_printed_and_stopped_all_the_same() {
        let (result, lines, mac, writes) = stop(Mac::stopped());
        assert_eq!(result, Ok(()));
        assert_eq!(
            lines[1],
            "firmware left id 0x00070109, control 0x10 (stopped), rx at 0x3b412000, \
             tx at 0x3b418000, 32-bit, no bus error (rx 0x0, tx 0x0), queues 0x1, \
             irq 0x0 cleared by read"
        );
        assert!(mac.is_quiet());
        assert!(!writes.contains(&(WAIT, 100_000)), "it is watched");
        assert!(writes.contains(&(MAC.start.addr() as usize, 0x10)));
    }

    #[test]
    fn a_receiver_that_gets_nothing_is_not_moving() {
        let (result, lines, ..) = stop(Mac { stopped_at: Some(0), ..Mac::running() });
        assert_eq!(result, Ok(()));
        assert!(lines[1].contains(", rx at 0x103b412000 not moving, "), "{}", lines[1]);
    }

    #[test]
    fn a_status_is_cleared_in_the_way_that_the_mac_has() {
        for read_clears in [true, false] {
            let mac = Mac { read_clears, pending: [1; 8], queues: 0xfe, ..Mac::running() };
            let (result, lines, mac, _) = stop(mac);
            assert_eq!(result, Ok(()));
            assert!(mac.is_quiet(), "{read_clears}");
            let way = if read_clears { "cleared by read" } else { "cleared by write" };
            assert!(lines[1].contains("queues 0xff") && lines[1].ends_with(way), "{}", lines[1]);
        }
    }

    #[test]
    fn either_way_and_its_bus_error_are_named() {
        let line = |control, receive_status, send_status| {
            let mac = Mac { control, receive_status, send_status, ..Mac::running() };
            stop(mac).1.remove(1)
        };
        assert!(line(0x4, 0x8, 0).contains("(receiving), "));
        assert!(line(0x4, 0x8, 0).contains(", bus error (rx 0x8, tx 0x0)"));
        assert!(line(0x8, 0, 0x100).contains("(sending), "));
        assert!(line(0x8, 0, 0x100).contains(", bus error (rx 0x0, tx 0x100)"));
        assert!(line(0x8, 0x100, 0x8).contains("no bus error"));
    }

    #[test]
    fn what_is_no_mac_is_not_written_to() {
        for (identity, expected, line) in [
            (0, Ok(()), "id 0x00000000: no mac answers, left alone"),
            (!0, Ok(()), "id 0xffffffff: no mac answers, left alone"),
            (0x0001_0109, Err("it is no known mac"), "id 0x00010109"),
            (0xf000_0109, Err("it is no known mac"), "id 0xf0000109"),
        ] {
            let (result, lines, _, writes) = stop(Mac { identity, ..Mac::running() });
            assert_eq!(result, expected);
            assert_eq!(lines, [AROUND_LINE, line]);
            assert_eq!(writes, []);
        }
    }

    #[test]
    fn a_mac_that_goes_on_is_an_error() {
        let after = |mac| stop(mac).0;
        let running = Mac::running;
        assert_eq!(
            after(Mac { runs_on_ns: u64::MAX, ..running() }),
            Err("its receive pointer still moves")
        );
        assert_eq!(
            after(Mac { stays_active: true, ..running() }),
            Err("its transmitter stays active")
        );
        assert_eq!(after(Mac { ignores_control: true, ..running() }), Err("it doesn't turn off"));
        assert_eq!(after(Mac { turns_on_again: true, ..running() }), Err("it doesn't turn off"));
        assert_eq!(after(Mac { vanishes: true, ..running() }), Err("it doesn't turn off"));
    }

    #[test]
    fn a_pointer_may_move_until_the_first_look() {
        assert_eq!(stop(Mac { runs_on_ns: 900_000, ..Mac::running() }).0, Ok(()));
    }

    #[test]
    fn a_bus_error_is_printed_once_where_it_is_first_seen() {
        for (looks, when) in [
            (0, "after reading what is around the mac"),
            (1, "after the mac's first read"),
            (2, "after the stop"),
        ] {
            let count = Cell::new(0);
            let (result, lines, ..) =
                stop_with(Mac::running(), &|| count.replace(count.get() + 1) >= looks);
            assert_eq!(result, Ok(()));
            let errors: Vec<_> = lines.iter().filter(|line| line.contains("serror")).collect();
            assert_eq!(errors, [&format!("a bus error (serror) is pending {when}")]);
        }
    }

    #[test]
    fn registers_that_are_elsewhere_or_too_few_are_an_error() {
        let (rp1, board, _) = board_with(Mac::running());
        for (start, len) in [(0x1f_0010_0000, 0x600), (0x20_0000_0000, 0x4000)] {
            let range = PhysRange::with_len(start, len);
            let errors = &mut BusErrors::new(&|| false);
            let result = look_and_stop(range, &rp1, &wait_on(&board), errors, &mut |_| {});
            assert!(result.is_err());
        }
        assert_eq!(board.borrow().writes, []);
    }

    /// The lines of [`stop_in`] with the tree `dtb`, and whether RP1 is kept from memory.
    fn stop_by(dtb: &[u8], mac: Mac) -> (Vec<String>, bool, Mac) {
        let (mut rp1, board, mac) = board_with(mac);
        let mut lines = vec![];
        let dt = DeviceTree::new(dtb).unwrap();
        let command = board.borrow().config[&0x04];
        let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
        stop_in(&dt, &mut rp1, &wait_on(&board), &|| false, print);
        assert_eq!(board.borrow().config[&0x04], command, "rp1's bus mastering changed");
        let kept = rp1.set_bus_master(true).is_err();
        let mac = mac.borrow().clone();
        (lines, kept, mac)
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn rp1_is_kept_from_memory_only_if_the_mac_may_run() {
        let (lines, kept, mac) = stop_by(PI500_DTB, Mac::running());
        assert!(!kept && lines.len() == 2 && mac.is_quiet(), "{lines:?}");

        for mac in [
            Mac { runs_on_ns: u64::MAX, ..Mac::running() },
            Mac { identity: 0x0001_0109, ..Mac::running() },
        ] {
            let (lines, kept, _) = stop_by(PI500_DTB, mac);
            assert!(kept);
            let last = lines.last().unwrap();
            assert!(last.starts_with("can't be stopped, so rp1 is kept from memory: "), "{last}");
        }

        for identity in [0, !0] {
            let (lines, kept, _) = stop_by(PI500_DTB, Mac { identity, ..Mac::running() });
            assert!(!kept && lines.len() == 2, "{lines:?}");
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_mac_that_the_tree_has_disabled_is_stopped() {
        let find = |from: usize, text: &[u8]| {
            from + PI500_DTB[from..].windows(text.len()).position(|at| at == text).unwrap()
        };
        let status = find(find(0, COMPATIBLE.as_bytes()), b"okay\0");
        let mut dtb = PI500_DTB.to_vec();
        dtb[status..status + 5].copy_from_slice(b"fail\0");
        let dt = DeviceTree::new(&dtb).unwrap();
        let node = dt.find_compatible(COMPATIBLE).next().unwrap();
        assert!(!dt.node_is_enabled(&node));

        let (lines, kept, mac) = stop_by(&dtb, Mac::running());
        assert!(!kept && lines.len() == 2 && mac.is_quiet(), "{lines:?}");
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_tree_without_the_mac_changes_nothing() {
        let (lines, kept, mac) = stop_by(RPI4_DTB, Mac::running());
        assert!(lines.is_empty() && !kept && !mac.identity_read);
    }
}
