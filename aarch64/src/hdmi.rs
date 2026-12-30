//! Sound over the BCM2712's HDMI port that shows the screen.
//!
//! The firmware sets the port up for the picture.  [`init`] only finds it and offers it to the sound
//! device, [`port::devaudio`], which starts it when a program first plays something.  From then on a
//! DMA channel goes round a ring of [`PERIODS`] periods and gives the port's FIFO a word whenever
//! that has room.  It interrupts after each period, and the handler fills those that were played.
//!
//! The registers are described in `spike/hardware/bcm2712-hdmi-audio.md`, for D0 silicon.

use port::Result;
use port::devaudio::{AUDIO, Frame, Output};
use port::fdt::DeviceTree;
use port::iec60958::{BLOCK_FRAMES, Encoder};
use port::mcslock::IrqLock;
use port::mem::PAGE_SIZE_4K;
use port::mem::{PhysAddr, PhysRange, VirtRange};
use port::once::Once;

use crate::deviceutil::{self, Registers, map_device_register};
use crate::io::Mmio;
use crate::{display, gic, mailbox, pagealloc, timer, vm};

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

/// The rate in Hz that the firmware gives [`CORE_CLOCK`] when the power is switched on.
const CORE_RATE: u32 = 648_000_000;

/// The register with a bit for each port that stops its audio clock, and port 0's bit.
const GATES: usize = 0x08;
const GATE_SHIFT: usize = 3;

/// Registers of the core.
const CHANNEL_MAP: usize = 0xa4;
const BUS_CONFIG: usize = 0xa8;
const SOUND_PACKETS: usize = 0xc0;
const PACKET_CONFIG: usize = 0xc4;
const PACKET_STATUS: usize = 0xcc;
const CLOCK_N: usize = 0xd0;
const CLOCK_CTS: [usize; 2] = [0xd4, 0xd8];
const MODE: usize = 0xe8;

/// HDMI and not DVI, as asked for and as it is.
const MODE_HDMI: u32 = 0b11;

/// The left and right channel, 24 bits of each word used, and zeros for the others.
const BUS_STEREO: u32 = 0x0c00_0003;
const MAP_STEREO: u32 = 0x0000_0010;
const SOUND_PACKETS_STEREO: u32 = 0x2100_2003;

/// N for 48 kHz.  The hardware works out CTS from it.  The value of CTS is for 1080p at 60 Hz, and
/// only used if it didn't.
const N_AUTOMATIC: u32 = 0x0100_1800;
const CTS: u32 = 148_500;

const PACKETS_ON: u32 = 1 << 16;

/// The packet that has the audio infoframe, and where its words are.  The firmware has the name of
/// the board there, which is lost.
const INFO_PACKET: u32 = 1 << 4;
const INFO_WORDS: usize = 0x90;

/// The audio infoframe for two channels.
const INFO: [u32; 9] = [0x000a_0184, 0x0000_0170, 0, 0, 0, 0, 0, 0, 0];

/// Registers of a port's part of the FIFO block, each part [`FIFO_PORT_LEN`] long.
const FIFO_CONTROL: usize = 0x10;
const FIFO_THRESHOLDS: usize = 0x14;
const FIFO_FORMAT: usize = 0x18;
const FIFO_DATA: usize = 0x1c;
const FIFO_DIVIDER: usize = 0x20;
const FIFO_PORT_LEN: usize = 0x20;

/// Reset and flush, and clear the errors.
const FIFO_RESET: u32 = 0x8207;

/// Run with two channels, and parity as the words have it.
const FIFO_RUN: u32 = 0x3028;

/// Stop taking words, and flush those that wait.
const FIFO_STOP: u32 = 0x8006;
const FIFO_ERRORS: u32 = 1 << 1 | 1 << 2 | 1 << 15;

const RATE: u32 = 48_000;

/// The audio clock of 108 MHz over [`RATE`], in bits 31:8.
const DIVIDER: u32 = (108_000_000 / RATE) << 8;
const FORMAT_PCM_48K: u32 = 0x0002_0900;
const THRESHOLDS: u32 = 0x0808_0e1c;

/// Registers of a DMA channel.
const DMA_LEN: usize = 0x100;
const DMA_CONTROL: usize = 0x00;
const DMA_BLOCK: usize = 0x04;
const DMA_DEBUG: usize = 0x0c;
const DMA_SOURCE: usize = 0x14;

const DMA_ACTIVE: u32 = 1 << 0;
const DMA_INTERRUPT: u32 = 1 << 2;
const DMA_ERROR: u32 = 1 << 10;

/// The bus priorities and the access rights that go with every write of the control register.
const DMA_RIGHTS: u32 = 0x00fa_0300;

/// Words of a control block: an interrupt at the end, waits for the writes' answers, and writes
/// that a request line paces.  The source goes up 16 bytes at a time, and the destination takes
/// single words in bursts of 4.
const TRANSFER: u32 = 0x8005;
const TRANSFER_REQUEST_SHIFT: u32 = 9;
const SOURCE_MEMORY: u32 = 0x5300;
const DESTINATION_FIFO: u32 = 0x0300;

/// The ring: 8 ms a period.  A period holds whole blocks of IEC 60958, so each starts one.
const PERIODS: usize = 4;
const PERIOD_FRAMES: usize = 384;
const PERIOD_LEN: usize = PERIOD_FRAMES * size_of::<[u32; 2]>();
const RING_LEN: usize = PERIODS * PERIOD_LEN;
const _: () = assert!(PERIOD_FRAMES.is_multiple_of(BLOCK_FRAMES));

/// The control blocks follow the ring in memory.
const BLOCK_LEN: usize = 32;
const MEMORY_LEN: usize = RING_LEN + PERIODS * BLOCK_LEN;

/// How long the ring plays, in nanoseconds.  An interrupt later than that finds its periods
/// played again.
const RING_NS: u64 = (PERIODS * PERIOD_FRAMES) as u64 * 1_000_000_000 / RATE as u64;

const PACKET_LIMIT_NS: u64 = 100_000_000;

static SOUND: Once<Sound> = Once::new();

/// The port, and the DMA channel that feeds it.
struct Sound {
    port: usize,
    /// The registers from the clock gates to the packets, and where two blocks are in them.
    core: Mmio,
    core_at: usize,
    packets_at: usize,
    fifo: Mmio,
    dma: Mmio,
    intid: usize,
    /// The request line of the FIFO, and the address of its data register.
    request: u32,
    data: PhysAddr,
    memory: VirtRange,
    memory_at: PhysAddr,
    /// What only the handler has, once DMA goes.
    progress: IrqLock<Progress>,
}

struct Progress {
    /// The next period to fill.
    next: usize,
    /// When the handler last ran, and at first when DMA started.
    time: u64,
    /// An error of DMA was reported.
    is_reported: bool,
}

/// Offer the port that shows the screen to the sound device, if it can carry sound.
pub fn init(dt: &DeviceTree) {
    let Some(port) = display::port() else {
        return;
    };
    match Sound::new(dt, port) {
        Ok(sound) => {
            if let Ok(sound) = SOUND.set(sound) {
                AUDIO.register(sound);
                println!("sound: over HDMI, port {port}");
            }
        }
        Err(err) => println!("sound: none: {err}"),
    }
}

/// Stop the sound for good, when the kernel does.  DMA would go on without it and repeat the
/// ring.  This takes no lock and waits for nothing.
pub fn silence() {
    if let Some(sound) = SOUND.get() {
        sound.dma.write32_and_wait(DMA_CONTROL, DMA_RIGHTS);
        sound.set_fifo(FIFO_CONTROL, FIFO_STOP);
    }
}

fn interrupt(_intid: usize) {
    if let Some(sound) = SOUND.get() {
        sound.interrupt();
    }
}

impl Output for Sound {
    fn rate(&self) -> u32 {
        RATE
    }

    fn start(&self) -> Result<()> {
        self.set_up()?;
        for period in 0..PERIODS {
            self.write_period(period, &[[0, 0]; PERIOD_FRAMES]);
            self.write_block(period);
        }
        // The firmware may have left an interrupt pending.
        self.dma.write32_and_wait(DMA_CONTROL, DMA_RIGHTS | DMA_INTERRUPT);
        self.progress.with(|progress| progress.time = port::arch::monotonic_ns());
        gic::try_enable(self.intid, interrupt)?;
        deviceutil::complete_accesses();
        let first = self.physical(RING_LEN) >> 5;
        self.dma.write32_and_wait(DMA_BLOCK, first as u32);
        self.dma.write32_and_wait(DMA_CONTROL, DMA_RIGHTS | DMA_ACTIVE);
        self.set_fifo(FIFO_CONTROL, FIFO_RUN | FIFO_ERRORS);
        Ok(())
    }
}

/// Have the clock of the port's registers run, without which to read one stops the CPU.  When the
/// board was restarted from Linux the firmware leaves it off or without a rate.  Then the rate
/// that it is set to isn't enough: the firmware must have measured one too.
fn start_clock() -> Result<()> {
    let clock = || mailbox::get_clock(CORE_CLOCK).map_err(|_| "HDMI's clock is not known");
    let runs = |clock: mailbox::Clock| clock.on && clock.rate > 0;
    let before = clock()?;
    if runs(before) {
        return Ok(());
    }
    let turned_on = mailbox::turn_clock_on(CORE_CLOCK);
    let set = mailbox::set_clock_rate(CORE_CLOCK, CORE_RATE);
    let after = clock()?;
    let measured = mailbox::measure_clock(CORE_CLOCK);
    println!("hdmi: clock before: {before:?}, turned on: {turned_on:?}, rate set: {set:?}");
    println!("hdmi: clock after: {after:?}, measured: {measured:?}");
    if runs(after) && measured.is_ok_and(|rate| rate > 0) {
        Ok(())
    } else {
        Err("HDMI's clock stays off")
    }
}

impl Sound {
    /// Find the registers and check them.  Nothing of the port is changed.
    fn new(dt: &DeviceTree, port: usize) -> Result<Sound> {
        start_clock()?;
        let node = dt.find_compatible(PORTS[port]).next().ok_or("the board has no known port")?;
        let block = |index| dt.node_reg(node, index).ok_or("the port lacks registers");
        let gates = dt.find_compatible_reg(CLOCK_GATES, 0).ok_or("there are no clock gates")?;
        let offset = |range: PhysRange| (range.start.addr() - gates.start.addr()) as usize;
        let (core_range, packets, fifo_range) = (block(CORE)?, block(PACKETS)?, block(FIFO)?);
        let core = PhysRange::new(gates.start, packets.end);
        let core = map_device_register(core, vm::PageSize::Page4K)?;
        if core.read32(offset(core_range) + MODE) & MODE_HDMI != MODE_HDMI {
            return Err("the display is connected as DVI");
        }
        let requests = dt.property(&node, "dmas").ok_or("the port has no DMA request")?;
        let request = dt.property_value_as_u32_iter(&requests).nth(1);
        let request = request.ok_or("the port has no DMA request")? & 0x1f;

        // The second controller is the one that both ports name.
        let node = dt.find_compatible(DMA).nth(1).ok_or("there is no DMA controller")?;
        let dma = dt.node_reg(node, 0).ok_or("the DMA controller has no registers")?;
        let dma = PhysRange::with_len(dma.start.addr(), DMA_LEN);
        let dma = map_device_register(dma, vm::PageSize::Page4K)?;
        if dma.read32(DMA_BLOCK) != 0 || dma.read32(DMA_CONTROL) & DMA_ACTIVE != 0 {
            return Err("the DMA channel is in use");
        }
        let intid = gic::intid_from_dt(dt, node, 0)?;

        let fifo = map_device_register(fifo_range, vm::PageSize::Page4K)?;
        let pages = pagealloc::allocate_physrange(MEMORY_LEN, PAGE_SIZE_4K, PhysAddr::new(1 << 32))
            .map_err(|_| "there is not enough memory")?;
        let memory = deviceutil::map_uncached(pages)?;
        deviceutil::clean_and_invalidate(memory);
        Ok(Sound {
            port,
            core,
            core_at: offset(core_range),
            packets_at: offset(packets),
            fifo,
            dma,
            intid,
            request,
            data: PhysAddr::new(
                fifo_range.start.addr() + (FIFO_PORT_LEN * port + FIFO_DATA) as u64,
            ),
            memory,
            memory_at: pages.start,
            progress: IrqLock::new("hdmi", Progress { next: 0, time: 0, is_reported: false }),
        })
    }

    fn core(&self, offset: usize) -> u32 {
        self.core.read32(self.core_at + offset)
    }

    fn set_core(&self, offset: usize, value: u32) {
        self.core.write32_and_wait(self.core_at + offset, value);
    }

    fn set_fifo(&self, offset: usize, value: u32) {
        self.fifo.write32_and_wait(FIFO_PORT_LEN * self.port + offset, value);
    }

    /// Set the port up for sound, up to its first sample.  Doing it again does no harm.
    fn set_up(&self) -> Result<()> {
        let gates = self.core.read32(GATES);
        self.core.write32_and_wait(GATES, gates & !(1 << (GATE_SHIFT + self.port)));
        self.set_fifo(FIFO_CONTROL, FIFO_RESET);
        self.set_fifo(FIFO_DIVIDER, DIVIDER);
        self.set_fifo(FIFO_CONTROL, FIFO_RUN);
        self.set_fifo(FIFO_FORMAT, FORMAT_PCM_48K);
        self.set_fifo(FIFO_THRESHOLDS, THRESHOLDS);
        self.set_core(BUS_CONFIG, BUS_STEREO);
        self.set_core(CHANNEL_MAP, MAP_STEREO);
        self.set_core(SOUND_PACKETS, SOUND_PACKETS_STEREO);
        self.set_core(CLOCK_N, N_AUTOMATIC);
        for offset in CLOCK_CTS {
            self.set_core(offset, CTS);
        }
        self.send_info()
    }

    /// Put the audio infoframe in its packet, which must not be sent meanwhile.
    fn send_info(&self) -> Result<()> {
        let is_sent = |wanted: bool| {
            let mut done = || (self.core(PACKET_STATUS) & INFO_PACKET != 0) == wanted;
            timer::wait_for(PACKET_LIMIT_NS, &mut done)
        };
        let config = self.core(PACKET_CONFIG) | PACKETS_ON;
        self.set_core(PACKET_CONFIG, config & !INFO_PACKET);
        if !is_sent(false) {
            return Err("the display's packets do not stop");
        }
        for (i, word) in INFO.iter().enumerate() {
            self.core.write32(self.packets_at + INFO_WORDS + 4 * i, *word);
        }
        self.set_core(PACKET_CONFIG, config | INFO_PACKET);
        if is_sent(true) { Ok(()) } else { Err("the display is not told of sound") }
    }

    fn write_memory(&self, at: usize, word: u32) {
        assert!(at.is_multiple_of(4) && at < self.memory.size(), "outside the memory for DMA");
        // SAFETY: the word is in memory that was mapped for this alone, and only written.
        unsafe { core::ptr::write_volatile((self.memory.start + at) as *mut u32, word) };
    }

    fn physical(&self, at: usize) -> u64 {
        self.memory_at.addr() + at as u64
    }

    /// Write the control block of `period`, which goes on to the next one's.
    fn write_block(&self, period: usize) {
        let block = |period: usize| RING_LEN + BLOCK_LEN * (period % PERIODS);
        let (from, to) = (self.physical(PERIOD_LEN * period), self.data.addr());
        let words = [
            TRANSFER | self.request << TRANSFER_REQUEST_SHIFT,
            from as u32,
            SOURCE_MEMORY | (from >> 32) as u32,
            to as u32,
            DESTINATION_FIFO | (to >> 32) as u32,
            PERIOD_LEN as u32,
            (self.physical(block(period + 1)) >> 5) as u32,
            0,
        ];
        for (i, word) in words.into_iter().enumerate() {
            self.write_memory(block(period) + 4 * i, word);
        }
    }

    fn write_period(&self, period: usize, frames: &[Frame; PERIOD_FRAMES]) {
        let mut encoder = Encoder::new();
        for (i, frame) in frames.iter().enumerate() {
            let at = PERIOD_LEN * period + 8 * i;
            let [left, right] = encoder.encode(*frame);
            self.write_memory(at, left);
            self.write_memory(at + 4, right);
        }
    }

    /// Fill all periods up to the one that is being played.
    fn interrupt(&self) {
        let has_failed = self.dma.read32(DMA_CONTROL) & DMA_ERROR != 0;
        self.dma.write32_and_wait(DMA_CONTROL, DMA_RIGHTS | DMA_INTERRUPT | DMA_ACTIVE);
        let source = self.dma.read32(DMA_SOURCE).wrapping_sub(self.memory_at.addr() as u32);
        let playing = source as usize / PERIOD_LEN % PERIODS;
        self.progress.with(|progress| {
            let now = port::arch::monotonic_ns();
            if now - core::mem::replace(&mut progress.time, now) >= RING_NS {
                AUDIO.count_late();
            }
            if has_failed {
                // The read clears the error.
                let error = self.dma.read32(DMA_DEBUG);
                if !core::mem::replace(&mut progress.is_reported, true) {
                    println!("sound: DMA failed: {error:#x}");
                }
            }
            while progress.next != playing {
                let mut frames = [[0, 0]; PERIOD_FRAMES];
                AUDIO.play(&mut frames);
                self.write_period(progress.next, &frames);
                progress.next = (progress.next + 1) % PERIODS;
            }
        });
        deviceutil::complete_accesses();
    }
}
