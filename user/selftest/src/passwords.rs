//! The check of the hash that passwords are kept as, on the machine itself.

use alloc::vec;

use argon2::{Algorithm, Argon2, AssociatedData, Block, ParamsBuilder, Version};
use password::{COST, SALT_LEN};

use super::harness::expect;

/// The result that RFC 9106, section 5.3, gives for Argon2id.
const WANT: [u8; 32] = [
    0x0d, 0x64, 0x0d, 0xf5, 0x8d, 0x78, 0x76, 0x6c, 0x08, 0xc0, 0x37, 0xa3, 0x4a, 0x8b, 0x53, 0xc9,
    0xd0, 0x1e, 0xf0, 0x45, 0x2d, 0x75, 0xb6, 0x5e, 0xb5, 0x25, 0x20, 0xe9, 0x6b, 0x01, 0xe6, 0x59,
];

/// The hash is that of the RFC, and a password of the usual cost can be set and checked.  The time of one is
/// printed.
pub fn check() {
    expect(vector() == Some(WANT), "the hash isn't that of the RFC");
    let keys = password::set("", "ann", b"correct horse", [7; SALT_LEN], COST);
    let keys = keys.unwrap_or_else(|err| libr9::fail("password", err.into()));
    let start = libr9::nsec();
    let is_right = password::check(&keys, "ann", b"correct horse");
    let ms = (libr9::nsec() - start) / 1_000_000;
    expect(is_right == Ok(true), "a password isn't its own");
    libr9::println!("password: one takes {ms} ms");
    libr9::println!("password: ok");
}

/// The hash of the inputs of the RFC.
fn vector() -> Option<[u8; 32]> {
    let data = AssociatedData::new(&[4; 12]).ok()?;
    let params = ParamsBuilder::new().m_cost(32).t_cost(3).p_cost(4).data(data).build().ok()?;
    let argon = Argon2::new_with_secret(&[3; 8], Algorithm::Argon2id, Version::V0x13, params);
    let (mut blocks, mut hash) = (vec![Block::default(); 32], [0; 32]);
    let hashed =
        argon.ok()?.hash_password_into_with_memory(&[1; 32], &[2; 16], &mut hash, &mut blocks[..]);
    hashed.ok().map(|()| hash)
}
