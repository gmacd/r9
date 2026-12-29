//! The game's sound effects: 8-bit samples of any rate, mixed to 16-bit stereo.

use alloc::rc::Rc;
use alloc::vec::Vec;

/// Frames a second of what is mixed.
pub const RATE: u32 = 48_000;

/// The channels that the game can use at once.  It has 8 unless it is told otherwise.
pub const CHANNELS: usize = 32;

/// The loudest that the game asks for, and the place that is all the way to the right.
pub const VOLUME_MAX: i32 = 127;
pub const RIGHT: i32 = 254;

/// A left and a right sample.
pub type Frame = [i16; 2];

/// The samples of an effect.
pub struct Effect {
    rate: u32,
    /// Around 0, from -128 to 127.
    samples: Vec<i8>,
}

impl Effect {
    /// Read an effect as the game's file has it: the number 3, the rate, the count of samples,
    /// and the unsigned samples, of which the first and the last 16 are padding.
    pub fn parse(lump: &[u8]) -> Option<Effect> {
        const PADDING: usize = 16;
        let (header, rest) = lump.split_first_chunk::<8>()?;
        let [3, 0, low, high, a, b, c, d] = *header else { return None };
        let rate = u32::from(u16::from_le_bytes([low, high]));
        let len = usize::try_from(u32::from_le_bytes([a, b, c, d])).ok()?;
        let samples = rest.get(..len)?.get(PADDING..len.checked_sub(PADDING)?)?;
        let samples: Vec<i8> = samples.iter().map(|&sample| (sample ^ 0x80) as i8).collect();
        (rate > 0 && !samples.is_empty()).then_some(Effect { rate, samples })
    }
}

/// An effect that is played.
struct Voice {
    effect: Rc<Effect>,
    /// The place in the samples, in 65536ths.
    at: u64,
    gains: [i32; 2],
}

impl Voice {
    /// The next sample, between two of the effect's, in 256ths of theirs.
    fn next(&mut self) -> Option<i32> {
        let samples = &self.effect.samples;
        let index = (self.at >> 16) as usize;
        let from = i32::from(*samples.get(index)?);
        let to = samples.get(index + 1).map_or(0, |&sample| i32::from(sample));
        let part = (self.at >> 8 & 0xff) as i32;
        self.at += (u64::from(self.effect.rate) << 16) / u64::from(RATE);
        Some(from * 256 + (to - from) * part)
    }
}

/// How loud each side is for a `volume` up to [`VOLUME_MAX`] and a `place` up to [`RIGHT`].
fn gains(volume: i32, place: i32) -> [i32; 2] {
    let (volume, place) = (volume.clamp(0, VOLUME_MAX), place.clamp(0, RIGHT));
    [(RIGHT - place) * volume / VOLUME_MAX, place * volume / VOLUME_MAX]
}

/// The channels.
pub struct Mixer {
    voices: [Option<Voice>; CHANNELS],
}

impl Default for Mixer {
    fn default() -> Self {
        Self::new()
    }
}

impl Mixer {
    pub const fn new() -> Self {
        Self { voices: [const { None }; CHANNELS] }
    }

    /// Play `effect` on `channel` instead of what it plays.  Returns false if there is no such
    /// channel.
    pub fn start(&mut self, channel: usize, effect: Rc<Effect>, volume: i32, place: i32) -> bool {
        let voice = Voice { effect, at: 0, gains: gains(volume, place) };
        self.voices.get_mut(channel).map(|slot| *slot = Some(voice)).is_some()
    }

    pub fn stop(&mut self, channel: usize) {
        if let Some(slot) = self.voices.get_mut(channel) {
            *slot = None;
        }
    }

    pub fn is_playing(&self, channel: usize) -> bool {
        self.voices.get(channel).is_some_and(Option::is_some)
    }

    /// Change the volume and the place of what `channel` plays.
    pub fn place(&mut self, channel: usize, volume: i32, place: i32) {
        if let Some(Some(voice)) = self.voices.get_mut(channel) {
            voice.gains = gains(volume, place);
        }
    }

    /// Add what the channels play next to `frames`.  What is too loud is cut off.
    pub fn mix(&mut self, frames: &mut [Frame]) {
        for frame in frames {
            let mut sums = frame.map(i32::from);
            for slot in &mut self.voices {
                let Some(voice) = slot else { continue };
                match voice.next() {
                    Some(sample) => {
                        for (sum, gain) in sums.iter_mut().zip(voice.gains) {
                            *sum += (sample * gain) >> 8;
                        }
                    }
                    None => *slot = None,
                }
            }
            *frame = sums.map(|sum| sum.clamp(i16::MIN.into(), i16::MAX.into()) as i16);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lump(rate: u16, samples: &[u8]) -> Vec<u8> {
        let mut lump = vec![3, 0];
        lump.extend(rate.to_le_bytes());
        lump.extend((samples.len() as u32 + 32).to_le_bytes());
        lump.extend([1; 16]);
        lump.extend(samples);
        lump.extend([2; 16]);
        lump
    }

    fn effect(rate: u16, samples: &[u8]) -> Rc<Effect> {
        Rc::new(Effect::parse(&lump(rate, samples)).unwrap())
    }

    fn mixed<const N: usize>(mixer: &mut Mixer) -> [Frame; N] {
        let mut frames = [[0; 2]; N];
        mixer.mix(&mut frames);
        frames
    }

    #[test]
    fn a_lump_gives_its_samples_without_the_padding() {
        let whole = lump(11025, &[0, 128, 255]);
        let effect = Effect::parse(&whole).unwrap();
        assert_eq!((effect.rate, &effect.samples[..]), (11025, &[-128, 0, 127][..]));
        for len in 0..whole.len() {
            assert!(Effect::parse(&whole[..len]).is_none(), "{len}");
        }
        assert!(Effect::parse(&lump(0, &[1])).is_none());
        assert!(Effect::parse(&lump(11025, &[])).is_none());
        assert!(Effect::parse(&[&[4], &whole[1..]].concat()).is_none());
        let mut long = whole.clone();
        long[4..8].fill(0xff);
        assert!(Effect::parse(&long).is_none());
        long[4..8].copy_from_slice(&31u32.to_le_bytes());
        assert!(Effect::parse(&long).is_none());
    }

    #[test]
    fn an_effect_is_played_once_at_its_rate() {
        let mut mixer = Mixer::new();
        // Half of the output's rate, so every other sample is between two.
        assert!(mixer.start(3, effect(24_000, &[128 + 64, 128 + 32]), 127, 127));
        assert!(mixer.is_playing(3) && !mixer.is_playing(2));
        assert_eq!(mixed(&mut mixer), [[8128; 2], [6096; 2], [4064; 2], [2032; 2], [0; 2]]);
        assert!(!mixer.is_playing(3));
    }

    #[test]
    fn an_effect_lasts_as_long_as_its_samples() {
        let mut mixer = Mixer::new();
        mixer.start(0, effect(11025, &[200; 11025]), 127, 127);
        let mut frames = vec![[0; 2]; 47_990];
        mixer.mix(&mut frames);
        assert!(mixer.is_playing(0));
        mixed::<20>(&mut mixer);
        assert!(!mixer.is_playing(0));
    }

    #[test]
    fn the_volume_and_the_place_are_heard() {
        for (volume, place, expected) in [
            (127, 0, [100 * 254, 0]),
            (127, 254, [0, 100 * 254]),
            (127, 127, [12700, 12700]),
            (0, 127, [0, 0]),
            (999, -5, [100 * 254, 0]),
        ] {
            let mut mixer = Mixer::new();
            mixer.start(0, effect(48_000, &[228; 9]), 1, 1);
            mixer.place(0, volume, place);
            assert_eq!(mixed(&mut mixer), [expected]);
        }
    }

    #[test]
    fn channels_add_up_and_are_cut_off() {
        let mut mixer = Mixer::new();
        for channel in 0..CHANNELS {
            assert!(mixer.start(channel, effect(48_000, &[0, 255]), 127, 0));
        }
        assert!(!mixer.start(CHANNELS, effect(48_000, &[0]), 127, 0));
        assert_eq!(mixed(&mut mixer), [[i16::MIN, 0], [i16::MAX, 0]]);
        mixer.start(1, effect(48_000, &[0; 9]), 127, 0);
        mixer.stop(1);
        mixer.stop(CHANNELS);
        assert!(!mixer.is_playing(1) && !mixer.is_playing(CHANNELS));
        let mut music = [[5, -5]];
        mixer.mix(&mut music);
        assert_eq!(music, [[5, -5]]);
    }
}
