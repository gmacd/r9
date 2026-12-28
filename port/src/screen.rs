//! The screen a machine has: pixels in memory that the display hardware shows.
//! The kernel only hands the pixels out, and never draws.

use crate::Result;
use crate::mem::{PhysRange, VirtRange};
use crate::once::Once;

/// The bytes of a pixel, a little-endian word whose bits 7:0 are blue, 15:8 green
/// and 23:16 red.  Bits 31:24 are written as ones, because some displays take
/// them for opacity.
pub const PIXEL_LEN: usize = 4;

/// The sizes of a screen, as its firmware reports them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Geometry {
    /// In pixels.
    pub width: usize,
    /// In rows.
    pub height: usize,
    /// The bytes from the start of one row to the start of the next.
    pub pitch: usize,
}

impl Geometry {
    /// Check that rows hold pixels of [`PIXEL_LEN`] bytes, and that `memory` has
    /// room for all of them.  Firmware can report a depth that the rows don't
    /// have, so only the pitch counts.
    pub fn check(&self, memory: &PhysRange) -> Result<()> {
        let Geometry { width, height, pitch } = *self;
        if width == 0 || height == 0 {
            return Err("the screen has no pixels");
        }
        if pitch / width != PIXEL_LEN {
            return Err("the screen is not 32 bits deep");
        }
        if pitch.checked_mul(height).is_none_or(|len| len > memory.size()) {
            return Err("the screen's rows don't fit in its memory");
        }
        Ok(())
    }
}

/// A screen, and where its pixels are mapped.
pub struct Screen {
    pub geometry: Geometry,
    pub pixels: VirtRange,
    /// Where the pixels are, from a page on.  All of the last page is the screen's.
    pub memory: PhysRange,
    /// A buffer to draw in while the other is shown, if there is memory for one.
    pub second: Option<Second>,
}

/// A screen's second buffer, as long as its first.
pub struct Second {
    pub pixels: VirtRange,
    /// As for the first.
    pub memory: PhysRange,
    /// What changes the buffer that is shown.  Without it the first always is.
    pub display: Option<&'static dyn Flip>,
}

/// Display hardware that shows one of a screen's two buffers.
pub trait Flip: Sync {
    /// Show `buffer`, 0 for the first and 1 for the second, and wait until the
    /// display has stopped reading the other.  After an error the display goes
    /// on with the other.  The calls come one at a time, from a process.
    fn show(&self, buffer: usize) -> Result<()>;
}

static SCREEN: Once<Screen> = Once::new();

/// Make `screen` the machine's.  Only the first call does anything.
pub fn register(screen: Screen) {
    let _ = SCREEN.set(screen);
}

/// The machine's screen, or `None` if it has none.
pub fn get() -> Option<&'static Screen> {
    SCREEN.get()
}

#[cfg(test)]
mod tests {
    use super::*;

    const HD: Geometry = Geometry { width: 1920, height: 1080, pitch: 7680 };

    fn check(geometry: Geometry, len: usize) -> Result<()> {
        geometry.check(&PhysRange::with_len(0x3f40_0000, len))
    }

    #[test]
    fn a_whole_screen_passes() {
        assert_eq!(check(HD, 0x7e_9000), Ok(()));
        // Rows can be longer than their pixels.
        assert_eq!(check(Geometry { width: 1366, height: 768, pitch: 5504 }, 0x40_8000), Ok(()));
    }

    #[test]
    fn a_16_bit_screen_is_refused() {
        let pitch = 3840;
        assert_eq!(
            check(Geometry { pitch, ..HD }, 0x7e_9000),
            Err("the screen is not 32 bits deep")
        );
    }

    #[test]
    fn a_screen_without_pixels_or_room_is_refused() {
        assert!(check(Geometry { width: 0, ..HD }, 0x7e_9000).is_err());
        assert!(check(Geometry { height: 0, ..HD }, 0x7e_9000).is_err());
        assert!(check(HD, 0x7e_8fff).is_err());
        assert!(check(Geometry { height: usize::MAX, ..HD }, 0x7e_9000).is_err());
    }
}
