//! The file system as the tree of a file server.

use fileserver::{Attributes, By, Groups, Id, Tree, USER_MAX};
use ninep::Stat;

use crate::{Device, Fs, NOPEN, OWNER_MAX, ROOT};

const _: () = assert!(USER_MAX <= OWNER_MAX);

impl<D: Device> Tree for Fs<D> {
    fn root(&self) -> Id {
        ROOT
    }

    fn parent(&mut self, id: Id) -> Result<Id, &'static str> {
        Fs::parent(self, id)
    }

    fn attributes(&mut self, id: Id) -> Result<Attributes, &'static str> {
        Fs::attributes(self, id)
    }

    fn new_groups(&mut self) -> Result<Option<Groups>, &'static str> {
        Fs::new_groups(self)
    }

    fn walk(&mut self, dir: Id, name: &str) -> Result<Id, &'static str> {
        Fs::walk(self, dir, name)
    }

    fn create(&mut self, dir: Id, name: &str, mode: u32, by: By<'_>) -> Result<Id, &'static str> {
        Fs::create(self, dir, name, mode, by)
    }

    fn remove(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str> {
        Fs::remove(self, id, by)
    }

    fn check_open_room(&mut self) -> Result<(), &'static str> {
        self.find_open_room().map(drop)
    }

    fn open_max(&self) -> usize {
        NOPEN
    }

    fn open(&mut self, id: Id) -> Result<(), &'static str> {
        Fs::open(self, id)
    }

    fn close(&mut self, id: Id) -> Result<(), &'static str> {
        Fs::close(self, id)
    }

    fn read(&mut self, id: Id, offset: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        Fs::read(self, id, offset, buf)
    }

    /// The place is a slot, of which no directory has more than a `u32` counts.
    fn read_dir(
        &mut self,
        dir: Id,
        from: u64,
        buf: &mut [u8],
    ) -> Result<(usize, u64), &'static str> {
        let (len, next) = Fs::read_dir(self, dir, from as u32, buf)?;
        Ok((len, next.into()))
    }

    fn write(&mut self, id: Id, offset: u64, data: &[u8], by: By<'_>) -> Result<(), &'static str> {
        Fs::write(self, id, offset, data, by)
    }

    fn empty(&mut self, id: Id, by: By<'_>) -> Result<(), &'static str> {
        self.set_len(id, 0, by)
    }

    fn set_atime(&mut self, id: Id, time: u32) -> Result<(), &'static str> {
        Fs::set_atime(self, id, time)
    }

    fn stat(&mut self, id: Id, buf: &mut [u8]) -> Result<usize, &'static str> {
        Fs::stat(self, id, buf)
    }

    fn wstat(&mut self, id: Id, wanted: &Stat<'_>, by: By<'_>) -> Result<(), &'static str> {
        Fs::wstat(self, id, wanted, by)
    }
}
