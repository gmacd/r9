//! `sum`: checksums of a file.

use core::fmt;

/// The polynomial of the checksum, its highest power in the lowest bit.
const POLYNOMIAL: u32 = 0xedb8_8320;

/// What the bytes of the length are changed by, so that no input is not 0.
const LENGTH_MASK: u32 = 0xcc55_cc55;

/// What each byte does to the checksum.
const TABLE: [u32; 256] = {
    let mut table = [0; 256];
    let mut byte = 0;
    while byte < 256 {
        let mut value = byte as u32;
        let mut bit = 0;
        while bit < 8 {
            value = if value & 1 == 1 { value >> 1 ^ POLYNOMIAL } else { value >> 1 };
            bit += 1;
        }
        table[byte] = value;
        byte += 1;
    }
    table
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Algorithm {
    /// Plan 9's: 32 bits, and the length in bytes.
    Crc,
    /// That of System V's `sum -r`: 16 bits, and the length in blocks of 1024 bytes.
    Rotating,
    /// That of System V's `sum`: 16 bits, and the length in blocks of 512 bytes.
    Adding,
}

/// The sum of what it was given.  It prints as `sum` does, without the name.
pub struct Sum {
    algorithm: Algorithm,
    value: u32,
    len: u64,
}

impl Sum {
    pub fn new(algorithm: Algorithm) -> Sum {
        Sum { algorithm, value: 0, len: 0 }
    }

    pub fn push(&mut self, block: &[u8]) {
        self.len += block.len() as u64;
        let bytes = block.iter().map(|&byte| u32::from(byte));
        self.value = match self.algorithm {
            Algorithm::Crc => crc(self.value, block),
            Algorithm::Rotating => {
                bytes.fold(self.value, |sum, byte| ((sum >> 1) + ((sum & 1) << 15) + byte) & 0xffff)
            }
            Algorithm::Adding => bytes.fold(self.value, u32::wrapping_add),
        };
    }
}

fn crc(value: u32, bytes: &[u8]) -> u32 {
    bytes.iter().fold(value, |value, &byte| value >> 8 ^ TABLE[usize::from(value as u8 ^ byte)])
}

impl fmt::Display for Sum {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let fold = |sum: u32| (sum & 0xffff) + (sum >> 16);
        match self.algorithm {
            Algorithm::Crc => {
                let len = (self.len as u32 ^ LENGTH_MASK).to_be_bytes();
                write!(f, "{:08x} {:6}", crc(self.value, &len), self.len)
            }
            Algorithm::Rotating => write!(f, "{:05}{:6}", self.value, self.len.div_ceil(1024)),
            Algorithm::Adding => {
                write!(f, "{:05}{:6}", fold(fold(self.value)), self.len.div_ceil(512))
            }
        }
    }
}
