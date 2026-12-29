//! Sound as IEC 60958 has it, which is how an HDMI port takes it: each sample in a word with a
//! preamble, a bit of the channel status and a parity bit.
//!
//! The layout of a word is in `spike/hardware/bcm2712-hdmi-audio.md`.

/// The frames of a block, over which the channel status is spread, a bit in each.
pub const BLOCK_FRAMES: usize = 192;

/// The channel status: PCM for consumers, with no copyright claimed, as an original from a PCM
/// coder, at 48 kHz and in 16 bits.  The rest of its 24 bytes are 0.
const STATUS: [u8; 5] = [0x04, 0x82, 0x00, 0x02, 0x02];

/// The preambles: of the left sample that starts a block, of the other left ones, and of the
/// right ones.
const BLOCK_START: u32 = 8;
const LEFT: u32 = 2;
const RIGHT: u32 = 4;

const SAMPLE_SHIFT: u32 = 12;
const STATUS_BIT: u32 = 1 << 30;
const PARITY_BIT: u32 = 1 << 31;

/// Makes words of samples, and knows the place in the block.
#[derive(Debug, Default)]
pub struct Encoder {
    frame: usize,
}

impl Encoder {
    /// An encoder that starts a block.
    pub const fn new() -> Self {
        Self { frame: 0 }
    }

    /// The words of the next frame, left and right.
    pub fn encode(&mut self, [left, right]: [i16; 2]) -> [u32; 2] {
        let preamble = if self.frame == 0 { BLOCK_START } else { LEFT };
        let byte = STATUS.get(self.frame / 8).copied().unwrap_or(0);
        let status = byte >> (self.frame % 8) & 1 != 0;
        self.frame = (self.frame + 1) % BLOCK_FRAMES;
        [word(left, status, preamble), word(right, status, RIGHT)]
    }
}

/// The word of `sample`.  The parity bit makes the number of ones even, without the preamble.
fn word(sample: i16, status: bool, preamble: u32) -> u32 {
    let mut word = u32::from(sample as u16) << SAMPLE_SHIFT;
    if status {
        word |= STATUS_BIT;
    }
    if !word.count_ones().is_multiple_of(2) {
        word |= PARITY_BIT;
    }
    word | preamble
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The words of the frame `frame` of a block.
    fn at(frame: usize, samples: [i16; 2]) -> [u32; 2] {
        Encoder { frame }.encode(samples)
    }

    #[test]
    fn words_are_as_the_sheet_has_them() {
        assert_eq!(at(0, [0, 0]), [0x0000_0008, 0x0000_0004]);
        assert_eq!(at(1, [0, 0])[0], 0x0000_0002);
        assert_eq!(at(2, [0, 0]), [0xc000_0002, 0xc000_0004]);
        assert_eq!(at(0, [1, -1]), [0x8000_1008, 0x0fff_f004]);
        assert_eq!(at(2, [0, 1])[1], 0x4000_1004);
        assert_eq!(at(0, [0x1234, 0])[0], 0x8123_4008);
        assert_eq!(at(5, [i16::MIN, 0])[0], 0x8800_0002);
    }

    #[test]
    fn a_block_has_one_start_and_the_status_once() {
        let mut encoder = Encoder::new();
        for _ in 0..2 {
            let words: [_; BLOCK_FRAMES] = core::array::from_fn(|_| encoder.encode([0, 0]));
            let starts = words.iter().filter(|[left, _]| left & 0xf == BLOCK_START).count();
            assert_eq!((starts, words[0][0] & 0xf), (1, BLOCK_START));
            let marked = |channel: usize| {
                let has_bit = move |i: &usize| words[*i][channel] & STATUS_BIT != 0;
                (0..BLOCK_FRAMES).filter(has_bit)
            };
            assert!(marked(0).eq([2, 9, 15, 25, 33]));
            assert!(marked(1).eq([2, 9, 15, 25, 33]));
        }
    }

    #[test]
    fn parity_is_even_for_every_sample() {
        for sample in i16::MIN..=i16::MAX {
            for frame in [0, 1, 2] {
                for word in at(frame, [sample, sample]) {
                    assert!((word >> 4).count_ones().is_multiple_of(2));
                    assert_eq!((word << 4) as i32 >> 16, sample.into());
                }
            }
        }
    }
}
