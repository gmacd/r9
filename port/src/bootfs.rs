//! The boot archive: the reader side of the format defined once in
//! `lib/bootfs.rs`, shared with the writer in `xtask`, served under
//! `/boot` by the root device.

include!("../../lib/bootfs.rs");
