#![allow(clippy::upper_case_acronyms)]
#![allow(clippy::too_long_first_doc_paragraph)]
#![cfg_attr(not(any(test)), no_std)]
#![feature(allocator_ext)]
#![feature(step_trait)]
#![feature(sync_unsafe_cell)]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

pub mod allocator;
pub mod arch;
pub mod bitmapalloc;
pub mod bootfs;
pub mod chan;
pub mod cons;
pub mod dat;
pub mod dev;
pub mod devaudio;
pub mod devcons;
pub mod devdup;
pub mod devenv;
pub mod devfb;
pub mod devinput;
pub mod devmnt;
pub mod devpci;
pub mod devpipe;
pub mod devproc;
pub mod devroot;
pub mod devsd;
pub mod devseg;
pub mod devsrv;
pub mod devusb;
pub mod devwd;
pub mod dma;
pub mod elf;
pub mod fd;
pub mod fdt;
pub mod iec60958;
pub mod line;
pub mod mach;
pub mod maths;
pub mod mcslock;
pub mod mem;
pub mod namespace;
pub mod once;
pub mod pagealloc;
pub mod pagecount;
pub mod path;
pub mod pci;
pub mod proc;
pub mod qlock;
pub mod screen;
pub mod sd;
pub mod segment;
pub mod shared;
pub mod sleep;
pub mod syscall;
#[cfg(test)]
mod testalloc;
#[cfg(test)]
mod testspace;
pub mod umem;
pub mod usb;
pub mod virtio;

pub type Result<T> = core::result::Result<T, &'static str>;
