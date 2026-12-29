//! Tests from the documents' own examples, and from what QEMU's devices and a Pi 500+'s send.

mod board;
mod debounce;
mod descriptors;
mod fuzz;
mod keys;
mod model;
mod packets;
mod reports;
mod samples;
mod typing;

use std::vec::Vec;

/// The bytes that `hex` spells, in pairs of digits with spaces between them.
fn bytes(hex: &str) -> Vec<u8> {
    hex.split_whitespace().map(|byte| u8::from_str_radix(byte, 16).unwrap()).collect()
}
