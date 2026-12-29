//! The game's music: Chocolate Doom's player for a sound card's OPL chip, and its emulator of that
//! chip.  Here is what its C asks of a machine: the chip's ports, and calls at a set time.  The
//! time is that of the music itself, which goes on by the frames that are made.

use core::cell::Cell;
use core::ffi::{c_char, c_float, c_int, c_uint, c_void};
use core::ptr;

use doomport::sound::{Frame, RATE};

const US_PER_S: u64 = 1_000_000;

type Callback = extern "C" fn(*mut c_void);

/// The emulated chip, whose size only the C knows.
#[repr(C)]
struct Chip([u8; 0]);

/// The calls that are to come, in the order of their times.
#[repr(C)]
struct Queue([u8; 0]);

unsafe extern "C" {
    static mut doom_chip: Chip;

    fn OPL3_Reset(chip: *mut Chip, rate: u32);
    fn OPL3_WriteRegBuffered(chip: *mut Chip, register: u16, value: u8);
    fn OPL3_GenerateStream(chip: *mut Chip, samples: *mut i16, frames: u32);

    fn OPL_Queue_Create() -> *mut Queue;
    fn OPL_Queue_Destroy(queue: *mut Queue);
    fn OPL_Queue_IsEmpty(queue: *mut Queue) -> c_int;
    fn OPL_Queue_Clear(queue: *mut Queue);
    fn OPL_Queue_Push(queue: *mut Queue, callback: Callback, data: *mut c_void, time: u64);
    fn OPL_Queue_Pop(
        queue: *mut Queue,
        callback: *mut Option<Callback>,
        data: *mut *mut c_void,
    ) -> c_int;
    fn OPL_Queue_Peek(queue: *mut Queue) -> u64;
    fn OPL_Queue_AdjustCallbacks(queue: *mut Queue, time: u64, factor: c_float);
}

/// A machine with the chip, as the player's C knows it.
#[repr(C)]
pub struct Driver {
    name: *const c_char,
    init: extern "C" fn(c_uint) -> c_int,
    shutdown: extern "C" fn(),
    read_port: extern "C" fn(c_int) -> c_uint,
    write_port: extern "C" fn(c_int, c_uint),
    set_callback: extern "C" fn(u64, Callback, *mut c_void),
    clear_callbacks: extern "C" fn(),
    lock: extern "C" fn(),
    unlock: extern "C" fn(),
    set_paused: extern "C" fn(c_int),
    adjust_callbacks: extern "C" fn(c_float),
}

// SAFETY: it is never written.
unsafe impl Sync for Driver {}

/// The C has a list of machines, of which this is the only one left.
#[unsafe(no_mangle)]
static opl_sdl_driver: Driver = Driver {
    name: c"r9".as_ptr(),
    init,
    shutdown,
    read_port,
    write_port,
    set_callback,
    clear_callbacks,
    lock: nothing,
    unlock: nothing,
    set_paused,
    adjust_callbacks,
};

/// The ports: the number of a register, its value, and the number of one in the second half.
const REGISTER_PORT: c_int = 0;
const DATA_PORT: c_int = 1;
const REGISTER_PORT_2: c_int = 2;

const TIMER_1: u16 = 2;
const TIMER_2: u16 = 3;
const TIMER_CONTROL: u16 = 4;

/// The length of a step of the first timer.
const TIMER_1_US: u64 = 80;

/// The music, of the one thread that a program has.  Nothing is borrowed while a callback runs,
/// as that calls back.
struct Player {
    /// Null while there is no music.
    queue: Cell<*mut Queue>,
    /// The frames of music that were made.  It stands still in a pause, in which the chip goes on.
    frames: Cell<u64>,
    is_paused: Cell<bool>,
    register: Cell<u16>,
    /// The first timer's start value, and when it is over if it runs.  The game looks for the chip
    /// with it, and doesn't use the second.
    timer: Cell<u8>,
    timer_end: Cell<Option<u64>>,
}

// SAFETY: a process has one thread.
unsafe impl Sync for Player {}

static PLAYER: Player = Player {
    queue: Cell::new(ptr::null_mut()),
    frames: Cell::new(0),
    is_paused: Cell::new(false),
    register: Cell::new(0),
    timer: Cell::new(0),
    timer_end: Cell::new(None),
};

impl Player {
    /// The music's time, in microseconds.
    fn now(&self) -> u64 {
        self.frames.get() * US_PER_S / u64::from(RATE)
    }

    /// The queue, if there is music.
    fn queue(&self) -> Option<*mut Queue> {
        Some(self.queue.get()).filter(|queue| !queue.is_null())
    }

    /// Make the next `frames`, and do the calls whose time has come after them.  They are fewer than
    /// asked for when a call comes before.  Returns how many.
    fn make(&self, queue: *mut Queue, frames: &mut [Frame]) -> usize {
        let mut len = frames.len();
        // SAFETY: the queue is there while the music is.
        if !self.is_paused.get() && unsafe { OPL_Queue_IsEmpty(queue) } == 0 {
            // SAFETY: as above, and it isn't empty.
            let at = (unsafe { OPL_Queue_Peek(queue) } * u64::from(RATE)).div_ceil(US_PER_S);
            let until = at.saturating_sub(self.frames.get());
            len = len.min(usize::try_from(until).unwrap_or(usize::MAX));
        }
        // SAFETY: the chip was reset, and there is room for as many frames.
        unsafe { OPL3_GenerateStream(&raw mut doom_chip, frames.as_mut_ptr().cast(), len as u32) };
        if self.is_paused.get() {
            return len;
        }
        self.frames.set(self.frames.get() + len as u64);
        let mut callback = None;
        let mut data = ptr::null_mut();
        // A call can end the music, or pause it.
        while self.queue() == Some(queue)
            && !self.is_paused.get()
            // SAFETY: the queue is there, and is asked for its first only if there is one.
            && unsafe { OPL_Queue_IsEmpty(queue) == 0 && OPL_Queue_Peek(queue) <= self.now() }
            // SAFETY: both can be written to.
            && unsafe { OPL_Queue_Pop(queue, &mut callback, &mut data) } != 0
        {
            if let Some(callback) = callback {
                callback(data);
            }
        }
        len
    }
}

/// Add the next of the music to `frames`.  What is too loud is cut off.
pub fn mix(mut frames: &mut [Frame]) {
    let mut made = [[0; 2]; 256];
    while let Some(queue) = PLAYER.queue().filter(|_| !frames.is_empty()) {
        let len = PLAYER.make(queue, &mut made[..frames.len().min(256)]);
        let (now, later) = frames.split_at_mut(len);
        for (sample, more) in now.iter_mut().flatten().zip(made.iter().flatten()) {
            *sample = sample.saturating_add(*more);
        }
        frames = later;
    }
}

extern "C" fn nothing() {}

extern "C" fn init(_port: c_uint) -> c_int {
    shutdown();
    // SAFETY: the chip is only used by the one thread, and not now.
    unsafe {
        OPL3_Reset(&raw mut doom_chip, RATE);
        PLAYER.queue.set(OPL_Queue_Create());
    }
    PLAYER.frames.set(0);
    PLAYER.is_paused.set(false);
    PLAYER.timer_end.set(None);
    1
}

extern "C" fn shutdown() {
    if let Some(queue) = PLAYER.queue() {
        PLAYER.queue.set(ptr::null_mut());
        // SAFETY: nothing has it any more.
        unsafe { OPL_Queue_Destroy(queue) };
    }
}

/// The chip's status, which says whether its timer is over.
extern "C" fn read_port(port: c_int) -> c_uint {
    match PLAYER.timer_end.get() {
        _ if port == REGISTER_PORT_2 => 0xff,
        Some(end) if PLAYER.now() >= end => 0xc0,
        _ => 0,
    }
}

extern "C" fn write_port(port: c_int, value: c_uint) {
    let value = value as u8;
    match (port, PLAYER.register.get()) {
        (REGISTER_PORT, _) => PLAYER.register.set(value.into()),
        (REGISTER_PORT_2, _) => PLAYER.register.set(0x100 | u16::from(value)),
        (DATA_PORT, TIMER_1) => PLAYER.timer.set(value),
        (DATA_PORT, TIMER_2) => {}
        (DATA_PORT, TIMER_CONTROL) => {
            let steps = 256 - u64::from(PLAYER.timer.get());
            let runs = value & 0xc1 == 1;
            PLAYER.timer_end.set(runs.then(|| PLAYER.now() + steps * TIMER_1_US));
        }
        // SAFETY: the chip was reset.
        (DATA_PORT, register) => unsafe {
            OPL3_WriteRegBuffered(&raw mut doom_chip, register, value);
        },
        _ => {}
    }
}

extern "C" fn set_callback(us: u64, callback: Callback, data: *mut c_void) {
    if let Some(queue) = PLAYER.queue() {
        // SAFETY: the queue is there.
        unsafe { OPL_Queue_Push(queue, callback, data, PLAYER.now() + us) };
    }
}

extern "C" fn clear_callbacks() {
    if let Some(queue) = PLAYER.queue() {
        // SAFETY: the queue is there.
        unsafe { OPL_Queue_Clear(queue) };
    }
}

extern "C" fn set_paused(is_paused: c_int) {
    PLAYER.is_paused.set(is_paused != 0);
}

extern "C" fn adjust_callbacks(factor: c_float) {
    if let Some(queue) = PLAYER.queue() {
        // SAFETY: the queue is there.
        unsafe { OPL_Queue_AdjustCallbacks(queue, PLAYER.now(), factor) };
    }
}

/// The C waits for one of its calls by a condition, which another thread would signal.  Here the
/// music goes on in the wait, unheard.
#[unsafe(no_mangle)]
extern "C" fn SDL_CondWait(_condition: *mut c_void, _mutex: *mut c_void) -> c_int {
    if let Some(queue) = PLAYER.queue() {
        PLAYER.make(queue, &mut [[0; 2]; 16]);
    }
    0
}

#[unsafe(no_mangle)]
extern "C" fn SDL_CondSignal(_condition: *mut c_void) -> c_int {
    0
}

#[unsafe(no_mangle)]
extern "C" fn SDL_CreateCond() -> *mut c_void {
    ptr::null_mut()
}

#[unsafe(no_mangle)]
extern "C" fn SDL_DestroyCond(_condition: *mut c_void) {}

#[unsafe(no_mangle)]
extern "C" fn SDL_CreateMutex() -> *mut c_void {
    ptr::null_mut()
}

#[unsafe(no_mangle)]
extern "C" fn SDL_DestroyMutex(_mutex: *mut c_void) {}

#[unsafe(no_mangle)]
extern "C" fn SDL_LockMutex(_mutex: *mut c_void) -> c_int {
    0
}

#[unsafe(no_mangle)]
extern "C" fn SDL_UnlockMutex(_mutex: *mut c_void) -> c_int {
    0
}
