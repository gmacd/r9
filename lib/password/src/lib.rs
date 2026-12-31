//! The list of passwords, `/adm/keys`: what a login checks and `passwd` changes.
//!
//! It has a line for each user who has a password:
//!
//! ```text
//! name:argon2id:memory:passes:lanes:salt:hash
//! ```
//!
//! The memory is in kilobytes, and the salt of 16 bytes and the hash of 32 are in hexadecimal.  So the
//! cost can be raised later, and the older lines still count.  A line that isn't so lets nobody in,
//! and neither do two for one name.  No line is the same as a password that nothing matches.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
mod tests;

use alloc::{string::String, vec::Vec};
use core::fmt::Write;

use argon2::{Algorithm, Argon2, Block, Params, Version};

/// The bytes of a salt and of a hash.
pub const SALT_LEN: usize = 16;
pub const HASH_LEN: usize = 32;

/// The fewest and the most bytes of a password.
pub const LEN_MIN: usize = 8;
pub const LEN_MAX: usize = 128;

/// The most that a line may ask for, so that a damaged one can't take the machine: 64 megabytes and
/// 16 passes.
const MEMORY_MAX: u32 = 64 * 1024;
const PASSES_MAX: u32 = 16;
const LANES_MAX: u32 = 4;

const KIND: &str = "argon2id";

pub const ERR_NOMEM: &str = "no memory for the password";
pub const ERR_SHORT: &str = "a password has at least 8 bytes";
pub const ERR_LONG: &str = "a password has at most 128 bytes";
pub const ERR_CONTROL: &str = "a password has no control characters";
pub const ERR_NAME: &str = "bad user name";
pub const ERR_COST: &str = "the cost of the password is out of range";

/// What it takes to try a password.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    pub kilobytes: u32,
    pub passes: u32,
    pub lanes: u32,
}

/// The cost of new passwords.
pub const COST: Cost = Cost { kilobytes: 19 * 1024, passes: 2, lanes: 1 };

/// What a line says of a password.
struct Key {
    cost: Cost,
    salt: [u8; SALT_LEN],
    hash: [u8; HASH_LEN],
}

/// Whether `password` is that of `name` in the list `keys`.  It takes as long for a name that has none
/// as for one with a password of the usual [`COST`].
pub fn check(keys: &str, name: &str, password: &[u8]) -> Result<bool, &'static str> {
    let mut lines = keys.lines().filter(|line| is_of(line, name));
    let key = lines.next().filter(|_| lines.next().is_none()).and_then(Key::parse);
    let is_known = key.is_some();
    let Key { cost, salt, hash } =
        key.unwrap_or(Key { cost: COST, salt: [0; SALT_LEN], hash: [0; HASH_LEN] });
    let found = hash_of(password, &salt, cost)?;
    let differs = found.iter().zip(&hash).fold(0, |differs, (a, b)| differs | (a ^ b));
    Ok(core::hint::black_box(differs) == 0 && is_known)
}

/// The list `keys` with `password` as that of `name`, in place of one that was there.
pub fn set(
    keys: &str,
    name: &str,
    password: &[u8],
    salt: [u8; SALT_LEN],
    cost: Cost,
) -> Result<String, &'static str> {
    let is_right = |char: char| !char.is_control() && !matches!(char, ':' | '#');
    if name.is_empty() || !name.chars().all(is_right) {
        return Err(ERR_NAME);
    }
    match password.len() {
        len if len < LEN_MIN => return Err(ERR_SHORT),
        len if len > LEN_MAX => return Err(ERR_LONG),
        _ if password.iter().any(u8::is_ascii_control) => return Err(ERR_CONTROL),
        _ => {}
    }
    let hash = hash_of(password, &salt, cost)?;
    let mut list = remove(keys, name);
    let Cost { kilobytes, passes, lanes } = cost;
    let _ = write!(list, "{name}:{KIND}:{kilobytes}:{passes}:{lanes}:");
    push_hex(&mut list, &salt);
    list.push(':');
    push_hex(&mut list, &hash);
    list.push('\n');
    Ok(list)
}

/// The list `keys` without a password for `name`.
pub fn remove(keys: &str, name: &str) -> String {
    let mut list = String::new();
    for line in keys.lines().filter(|line| !is_of(line, name)) {
        list.push_str(line);
        list.push('\n');
    }
    list
}

/// A salt of what differs from one time to the next, such as the clock's ticks and the list itself.  It
/// needn't be secret, but no two passwords should have the same.
pub fn salt(parts: &[&[u8]]) -> Result<[u8; SALT_LEN], &'static str> {
    let mut all = Vec::new();
    for part in parts {
        all.extend_from_slice(&part.len().to_le_bytes());
        all.extend_from_slice(part);
    }
    let mut salt = [0; SALT_LEN];
    let hash = hash_of(&all, &[0; SALT_LEN], Cost { kilobytes: 8, passes: 1, lanes: 1 })?;
    salt.copy_from_slice(&hash[..SALT_LEN]);
    Ok(salt)
}

/// Whether the line is that of `name`.
fn is_of(line: &str, name: &str) -> bool {
    line.split(':').next() == Some(name)
}

fn hash_of(
    password: &[u8],
    salt: &[u8; SALT_LEN],
    cost: Cost,
) -> Result<[u8; HASH_LEN], &'static str> {
    let params = Params::new(cost.kilobytes, cost.passes, cost.lanes, Some(HASH_LEN));
    let params = params.map_err(|_| ERR_COST)?;
    let mut blocks = Vec::new();
    blocks.try_reserve_exact(params.block_count()).map_err(|_| ERR_NOMEM)?;
    blocks.resize(params.block_count(), Block::default());
    let mut hash = [0; HASH_LEN];
    Argon2::new(Algorithm::Argon2id, Version::V0x13, params)
        .hash_password_into_with_memory(password, salt, &mut hash, &mut blocks[..])
        .map_err(|_| ERR_COST)?;
    Ok(hash)
}

impl Key {
    fn parse(line: &str) -> Option<Key> {
        let mut fields = line.split(':').skip(1);
        fields.next().filter(|&kind| kind == KIND)?;
        let mut number = |most: u32| {
            let field = fields.next()?;
            let is_plain = field.bytes().all(|byte| byte.is_ascii_digit());
            field.parse().ok().filter(|number| is_plain && (1..=most).contains(number))
        };
        let (kilobytes, passes, lanes) =
            (number(MEMORY_MAX)?, number(PASSES_MAX)?, number(LANES_MAX)?);
        if kilobytes < 8 * lanes {
            return None;
        }
        let key = Key {
            cost: Cost { kilobytes, passes, lanes },
            salt: parse_hex(fields.next()?)?,
            hash: parse_hex(fields.next()?)?,
        };
        fields.next().is_none().then_some(key)
    }
}

fn push_hex(text: &mut String, bytes: &[u8]) {
    for byte in bytes {
        let _ = write!(text, "{byte:02x}");
    }
}

fn parse_hex<const N: usize>(text: &str) -> Option<[u8; N]> {
    let (pairs, rest) = text.as_bytes().as_chunks::<2>();
    if pairs.len() != N || !rest.is_empty() {
        return None;
    }
    let digit = |byte: u8| char::from(byte).to_digit(16);
    let mut bytes = [0; N];
    for (byte, pair) in bytes.iter_mut().zip(pairs) {
        *byte = (digit(pair[0])? << 4 | digit(pair[1])?) as u8;
    }
    Some(bytes)
}
