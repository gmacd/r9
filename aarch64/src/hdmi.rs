//! The BCM2712's HDMI port that shows the screen: sound over it.
//!
//! The registers are described in `spike/hardware/bcm2712-hdmi-audio.md`.  This is a trial of
//! them, a stage after the other, and not a driver yet.

use core::sync::atomic::{AtomicU32, Ordering};

use port::Result;
use port::fdt::DeviceTree;
use port::iec60958::Encoder;
use port::mem::{PhysAddr, PhysRange, VirtRange};

use crate::deviceutil::{self, Registers, map_device_register};
use crate::io::Mmio;
use crate::{display, gic, mailbox, pagealloc, timer, vm, watchdog};

#[cfg(not(test))]
use port::println;

const PORTS: [&str; 2] = ["brcm,bcm2712-hdmi0", "brcm,bcm2712-hdmi1"];
const CLOCK_GATES: &str = "brcm,brcm2711-dvp";
const DMA: &str = "brcm,bcm2712-dma";

/// The entries of a port's `reg` property.
const CORE: usize = 0;
const PACKETS: usize = 4;
const FIFO: usize = 8;

/// The firmware's number for the clock of the HDMI core.  While it is off, an access to
/// the core's registers never ends.
const CORE_CLOCK: u32 = 13;

/// Try the sound of the port that shows the screen.
pub fn init(dt: &DeviceTree) {
    let Some(port) = display::port() else {
        return;
    };
    match trial(dt, port) {
        Ok(()) => println!("hdmi{port}: every stage is ok"),
        Err(err) => println!("hdmi{port}: stopped: {err}"),
    }
    println!("hdmi{port}: trial done");
}

/// Registers of the core.
const CHANNEL_MAP: usize = 0xa4;
const BUS_CONFIG: usize = 0xa8;
const SOUND_PACKETS: usize = 0xc0;
const PACKET_CONFIG: usize = 0xc4;
const PACKET_STATUS: usize = 0xcc;
const CLOCK_N: usize = 0xd0;
const CLOCK_CTS: [usize; 2] = [0xd4, 0xd8];
const MODE: usize = 0xe8;

const MODE_HDMI: u32 = 0b11;
const PACKETS_ON: u32 = 1 << 16;

/// The packet that has the audio infoframe, and where its words are.
const INFO_PACKET: u32 = 1 << 4;
const INFO_WORDS: usize = 0x90;
const INFO: [u32; 9] = [0x000a_0184, 0x0000_0170, 0, 0, 0, 0, 0, 0, 0];

/// Registers of the FIFO, from where a port's start.
const FIFO_CONTROL: usize = 0x10;
const FIFO_THRESHOLDS: usize = 0x14;
const FIFO_FORMAT: usize = 0x18;
const FIFO_DATA: usize = 0x1c;
const FIFO_DIVIDER: usize = 0x20;
const FIFO_PORT_LEN: usize = 0x20;

const FIFO_RESET: u32 = 0x8207;
const FIFO_RUN: u32 = 0x3028;
const FIFO_ERRORS: u32 = 1 << 1 | 1 << 2 | 1 << 15;
const FIFO_EMPTY: u32 = 1 << 10;
const FIFO_FULL: u32 = 1 << 11;

/// Registers of a DMA channel.
const DMA_CONTROL: usize = 0x00;
const DMA_BLOCK: usize = 0x04;
const DMA_DEBUG: usize = 0x0c;
const DMA_SOURCE: usize = 0x14;
const DMA_ACTIVE: u32 = 1 << 0;
const DMA_INTERRUPT: u32 = 1 << 2;
const DMA_ERROR: u32 = 1 << 10;
const DMA_BUSY: u32 = 1 << 25;
const DMA_PRIORITY: u32 = 0x00fa_0300;
const DMA_RESET: u32 = 1 << 23;

const RATE: u64 = 48_000;
const PERIOD_FRAMES: usize = 384;
const PERIODS: usize = 4;
const PERIOD_LEN: usize = PERIOD_FRAMES * 8;
const RING_LEN: usize = PERIOD_LEN * PERIODS;

/// Where things are in the memory for DMA: the ring, then the control blocks.
const BLOCKS: usize = RING_LEN;
const BLOCK_LEN: usize = 32;
const COPY: usize = RING_LEN + 4096;
const MEMORY_LEN: usize = COPY + 4096;

const MS: u64 = 1_000_000;

static INTERRUPTS: AtomicU32 = AtomicU32::new(0);
static ERRORS: AtomicU32 = AtomicU32::new(0);
static CHANNEL: port::once::Once<Mmio> = port::once::Once::new();

fn interrupt(_intid: usize) {
    let Some(dma) = CHANNEL.get() else { return };
    if dma.read32(DMA_CONTROL) & DMA_ERROR != 0 {
        ERRORS.fetch_or(dma.read32(DMA_DEBUG) | 1 << 31, Ordering::Relaxed);
    }
    let active = if dma.read32(DMA_BLOCK) == 0 { 0 } else { DMA_ACTIVE };
    dma.write32_and_wait(DMA_CONTROL, DMA_PRIORITY | DMA_INTERRUPT | active);
    INTERRUPTS.fetch_add(1, Ordering::Relaxed);
}

/// A square wave, `half` frames up and as many down, not loud.
fn square(frame: usize, half: usize) -> [i16; 2] {
    let level = if (frame / half).is_multiple_of(2) { 2000 } else { -2000 };
    [level; 2]
}

struct Sound {
    port: usize,
    core: Mmio,
    core_at: usize,
    packets_at: usize,
    fifo: Mmio,
    dma: Mmio,
    request: u32,
    data: PhysAddr,
    memory: VirtRange,
    memory_at: PhysAddr,
}

fn wait(ms: u64, mut done: impl FnMut() -> bool) -> bool {
    timer::wait_for(ms * MS, &mut done)
}

/// Wait, for less time than the watchdog's.  Its own process doesn't run yet.
fn pause(ms: u64) {
    watchdog::feed();
    wait(ms, || false);
}

fn trial(dt: &DeviceTree, port: usize) -> Result<()> {
    let sound = Sound::new(dt, port)?;
    sound.start()?;
    sound.measure()?;
    sound.tone_by_cpu()?;
    sound.copy_by_dma()?;
    sound.play_one_block()?;
    sound.ring()
}

impl Sound {
    fn new(dt: &DeviceTree, port: usize) -> Result<Sound> {
        let clock = mailbox::get_clock(CORE_CLOCK).map_err(|_| "its clock is not known")?;
        if !clock.on || clock.rate == 0 {
            return Err("its clock is off");
        }
        let node = dt.find_compatible(PORTS[port]).next().ok_or("it is not in the tree")?;
        let block = |index| dt.node_reg(node, index).ok_or("it lacks registers");
        let base = dt.find_compatible_reg(CLOCK_GATES, 0).ok_or("it has no clock gates")?.start;
        let all = PhysRange::new(base, block(PACKETS)?.end);
        let core = map_device_register(all, vm::PageSize::Page4K)?;
        let offset = |range: PhysRange| (range.start.addr() - base.addr()) as usize;
        let fifo_range = block(FIFO)?;
        let fifo = map_device_register(fifo_range, vm::PageSize::Page4K)?;
        let data =
            PhysAddr::new(fifo_range.start.addr() + (FIFO_PORT_LEN * port + FIFO_DATA) as u64);
        let requests = dt.property(&node, "dmas").ok_or("it has no DMA request")?;
        let request = dt.property_value_as_u32_iter(&requests).nth(1);
        let request = request.ok_or("it has no DMA request")? & 0x1f;

        let dma_node = dt.find_compatible(DMA).nth(1).ok_or("there is no second controller")?;
        let dma = dt.node_reg(dma_node, 0).ok_or("the DMA controller has no registers")?;
        let dma = map_device_register(dma, vm::PageSize::Page4K)?;
        if dma.read32(DMA_BLOCK) != 0 || dma.read32(DMA_CONTROL) & DMA_ACTIVE != 0 {
            return Err("the DMA channel is in use");
        }
        CHANNEL.set(dma).map_err(|_| "tried twice")?;
        gic::try_enable(gic::intid_from_dt(dt, dma_node, 0)?, interrupt)?;

        let pages = pagealloc::allocate_physrange(MEMORY_LEN, PhysAddr::new(1 << 32))
            .map_err(|_| "no memory for DMA")?;
        let memory = deviceutil::map_uncached(pages)?;
        deviceutil::clean_and_invalidate(memory);
        println!("hdmi{port}: request line {request}, FIFO at {:#x}", data.addr());
        Ok(Sound {
            port,
            core,
            core_at: offset(block(CORE)?),
            packets_at: offset(block(PACKETS)?),
            fifo,
            dma,
            request,
            data,
            memory,
            memory_at: pages.start,
        })
    }

    fn core(&self, offset: usize) -> u32 {
        self.core.read32(self.core_at + offset)
    }

    fn set_core(&self, offset: usize, value: u32) -> bool {
        self.core.write32_and_wait(self.core_at + offset, value) == value
    }

    fn fifo(&self, offset: usize) -> u32 {
        self.fifo.read32(FIFO_PORT_LEN * self.port + offset)
    }

    fn set_fifo(&self, offset: usize, value: u32) -> bool {
        self.fifo.write32_and_wait(FIFO_PORT_LEN * self.port + offset, value) == value
    }

    /// Give the FIFO a frame, once it has room.
    fn put(&self, words: [u32; 2]) -> bool {
        words.iter().all(|word| {
            let has_room = wait(10, || self.fifo(FIFO_CONTROL) & FIFO_FULL == 0);
            self.fifo.write32(FIFO_PORT_LEN * self.port + FIFO_DATA, *word);
            has_room
        })
    }

    /// Set the port up for sound, up to its first sample.
    fn start(&self) -> Result<()> {
        let port = self.port;
        if self.core(MODE) & MODE_HDMI != MODE_HDMI {
            return Err("the link is DVI, which has no sound");
        }
        let gates = self.core.read32(0x8);
        self.core.write32_and_wait(0x8, gates & !(1 << (3 + port)));
        self.set_fifo(FIFO_CONTROL, FIFO_RESET);
        let mut is_kept = self.set_fifo(FIFO_DIVIDER, 0x0008_ca00);
        self.set_fifo(FIFO_CONTROL, FIFO_RUN);
        is_kept &= self.set_fifo(FIFO_FORMAT, 0x0002_0900);
        is_kept &= self.set_fifo(FIFO_THRESHOLDS, 0x0808_0e1c);
        is_kept &= self.set_core(BUS_CONFIG, 0x0c00_0003);
        is_kept &= self.set_core(CHANNEL_MAP, 0x0000_0010);
        is_kept &= self.set_core(SOUND_PACKETS, 0x2100_2003);
        is_kept &= self.set_core(CLOCK_N, 0x0100_1800);
        println!("hdmi{port}: registers keep what is written: {is_kept}");
        for offset in CLOCK_CTS {
            self.set_core(offset, 148_500);
        }
        self.send_info()?;
        println!("hdmi{port}: infoframe ok, fifo {:#x}", self.fifo(FIFO_CONTROL));
        Ok(())
    }

    fn send_info(&self) -> Result<()> {
        let config = self.core(PACKET_CONFIG) | PACKETS_ON;
        self.set_core(PACKET_CONFIG, config & !INFO_PACKET);
        if !wait(100, || self.core(PACKET_STATUS) & INFO_PACKET == 0) {
            return Err("the old packet does not stop");
        }
        for (i, word) in INFO.iter().enumerate() {
            self.core.write32(self.packets_at + INFO_WORDS + 4 * i, *word);
        }
        self.set_core(PACKET_CONFIG, config | INFO_PACKET);
        if !wait(100, || self.core(PACKET_STATUS) & INFO_PACKET != 0) {
            return Err("the infoframe is not sent");
        }
        Ok(())
    }

    /// Fill the FIFO with silence, and see how much it takes and how long that lasts.
    fn measure(&self) -> Result<()> {
        let port = self.port;
        let mut encoder = Encoder::new();
        let status = port::arch::splhi();
        let mut words = 0;
        while words < 1000 && self.fifo(FIFO_CONTROL) & FIFO_FULL == 0 {
            for word in encoder.encode([0, 0]) {
                self.fifo.write32(FIFO_PORT_LEN * port + FIFO_DATA, word);
            }
            words += 2;
        }
        let from = timer::monotonic_ns();
        let is_empty = wait(100, || self.fifo(FIFO_CONTROL) & FIFO_EMPTY != 0);
        let us = (timer::monotonic_ns() - from) / 1000;
        port::arch::splx(status);
        println!("hdmi{port}: fifo took {words} words and was empty ({is_empty}) after {us} us");
        println!("hdmi{port}: fifo {:#x}", self.fifo(FIFO_CONTROL));
        if !is_empty || us == 0 {
            return Err("the FIFO does not drain");
        }
        Ok(())
    }

    /// A second of silence and two of 1 kHz.
    fn tone_by_cpu(&self) -> Result<()> {
        let port = self.port;
        println!("hdmi{port}: 1 kHz for 2 s, by the CPU");
        let mut encoder = Encoder::new();
        watchdog::feed();
        self.set_fifo(FIFO_CONTROL, FIFO_RUN | FIFO_ERRORS);
        let from = timer::monotonic_ns();
        for frame in 0..3 * RATE as usize {
            let samples = if frame < RATE as usize { [0, 0] } else { square(frame, 24) };
            if !self.put(encoder.encode(samples)) {
                return Err("the FIFO stays full");
            }
        }
        let ms = (timer::monotonic_ns() - from) / MS;
        println!("hdmi{port}: it took {ms} ms, fifo {:#x}", self.fifo(FIFO_CONTROL));
        Ok(())
    }

    fn write_memory(&self, at: usize, word: u32) {
        assert!(at.is_multiple_of(4) && at + 4 <= self.memory.size());
        // SAFETY: the word is in the memory, which is mapped here for this alone.
        unsafe { core::ptr::write_volatile((self.memory.start + at) as *mut u32, word) };
    }

    fn read_memory(&self, at: usize) -> u32 {
        assert!(at.is_multiple_of(4) && at + 4 <= self.memory.size());
        // SAFETY: as in `write_memory`.
        unsafe { core::ptr::read_volatile((self.memory.start + at) as *const u32) }
    }

    fn physical(&self, at: usize) -> u64 {
        self.memory_at.addr() + at as u64
    }

    fn write_block(&self, index: usize, words: [u32; 6], next: Option<usize>) {
        let at = |index| BLOCKS + BLOCK_LEN * index;
        for (i, word) in words.iter().enumerate() {
            self.write_memory(at(index) + 4 * i, *word);
        }
        let next = next.map_or(0, |next| (self.physical(at(next)) >> 5) as u32);
        self.write_memory(at(index) + 24, next);
        self.write_memory(at(index) + 28, 0);
    }

    /// The control block that plays the period `index`.
    fn write_period(&self, index: usize, next: Option<usize>) {
        let from = self.physical(PERIOD_LEN * index);
        let words = [
            0x8005 | self.request << 9,
            from as u32,
            0x5300 | (from >> 32) as u32,
            self.data.addr() as u32,
            0x0300 | (self.data.addr() >> 32) as u32,
            PERIOD_LEN as u32,
        ];
        self.write_block(index, words, next);
    }

    fn go(&self) {
        INTERRUPTS.store(0, Ordering::Relaxed);
        deviceutil::complete_accesses();
        self.dma.write32_and_wait(DMA_BLOCK, (self.physical(BLOCKS) >> 5) as u32);
        self.dma.write32_and_wait(DMA_CONTROL, DMA_PRIORITY | DMA_ACTIVE);
    }

    fn has_ended(&self) -> bool {
        self.dma.read32(DMA_BLOCK) == 0
    }

    fn report(&self, what: &str) {
        let port = self.port;
        println!(
            "hdmi{port}: {what}: {} interrupts, errors {:#x}, control {:#x}, debug {:#x}, fifo {:#x}",
            INTERRUPTS.load(Ordering::Relaxed),
            ERRORS.swap(0, Ordering::Relaxed),
            self.dma.read32(DMA_CONTROL),
            self.dma.read32(DMA_DEBUG),
            self.fifo(FIFO_CONTROL)
        );
    }

    /// Copy memory to memory, without the port.
    fn copy_by_dma(&self) -> Result<()> {
        for i in 0..1024 {
            self.write_memory(4 * i, (i as u32).wrapping_mul(0x9e37_79b9));
            self.write_memory(COPY + 4 * i, 0);
        }
        let (from, to) = (self.physical(0), self.physical(COPY));
        let info = |address: u64| 0x5300 | (address >> 32) as u32;
        let words = [0x5, from as u32, info(from), to as u32, info(to), 4096];
        self.write_block(0, words, None);
        self.go();
        let has_ended = wait(100, || self.has_ended());
        pause(1);
        let is_same = (0..1024).all(|i| self.read_memory(4 * i) == self.read_memory(COPY + 4 * i));
        self.report("copy");
        if !has_ended || !is_same {
            self.stop();
            return Err("DMA does not copy");
        }
        Ok(())
    }

    /// Fill the ring with 500 Hz.
    fn fill(&self) {
        let mut encoder = Encoder::new();
        for frame in 0..PERIOD_FRAMES * PERIODS {
            let [left, right] = encoder.encode(square(frame, 48));
            self.write_memory(8 * frame, left);
            self.write_memory(8 * frame + 4, right);
        }
    }

    /// Play a period, which takes 8 ms less what the FIFO holds.
    fn play_one_block(&self) -> Result<()> {
        self.fill();
        self.write_period(0, None);
        let from = timer::monotonic_ns();
        self.go();
        let has_ended = wait(100, || self.has_ended());
        let us = (timer::monotonic_ns() - from) / 1000;
        pause(5);
        self.report("one period");
        println!("hdmi{}: it ended ({has_ended}) after {us} us", self.port);
        if !has_ended {
            self.stop();
            return Err("the FIFO asks for no data");
        }
        if us < 2000 {
            return Err("the FIFO does not pace DMA");
        }
        Ok(())
    }

    fn start_ring(&self) {
        for i in 0..PERIODS {
            self.write_period(i, Some((i + 1) % PERIODS));
        }
        self.go();
        self.set_fifo(FIFO_CONTROL, FIFO_RUN | FIFO_ERRORS);
    }

    /// Play 500 Hz for 10 s, and then start and stop ten times.
    fn ring(&self) -> Result<()> {
        let port = self.port;
        println!("hdmi{port}: 500 Hz for 10 s, by DMA");
        self.start_ring();
        for _ in 0..5 {
            pause(2000);
            let place = self.dma.read32(DMA_SOURCE).wrapping_sub(self.physical(0) as u32);
            println!("hdmi{port}: at byte {place}, fifo {:#x}", self.fifo(FIFO_CONTROL));
        }
        self.report("ring");
        let interrupts = INTERRUPTS.load(Ordering::Relaxed);
        let mut has_stopped = self.stop();
        for _ in 0..10 {
            pause(100);
            self.start_ring();
            pause(100);
            has_stopped &= self.stop();
        }
        self.report("ten more");
        if !has_stopped {
            return Err("DMA does not stop");
        }
        if !(1240..=1260).contains(&interrupts) {
            return Err("the ring has the wrong speed");
        }
        Ok(())
    }

    /// Stop DMA, and return whether that went well.
    fn stop(&self) -> bool {
        let status = port::arch::splhi();
        self.dma.write32_and_wait(DMA_CONTROL, DMA_PRIORITY);
        let is_quiet = wait(10, || self.dma.read32(DMA_CONTROL) & DMA_BUSY == 0);
        self.dma.write32_and_wait(DMA_CONTROL, 0x300);
        let debug = self.dma.read32(DMA_DEBUG);
        self.dma.write32_and_wait(DMA_DEBUG, debug | DMA_RESET);
        port::arch::splx(status);
        is_quiet && self.has_ended()
    }
}
