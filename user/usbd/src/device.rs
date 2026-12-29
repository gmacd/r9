//! A device by its endpoint 0.

use alloc::{format, string::String, vec, vec::Vec};

use libr9::{Error, File};
use usb::{Endpoint, Setup};

use crate::USB;

pub struct Device {
    /// The name of its endpoints, without their numbers.
    pub name: String,
    data: File,
    ctl: File,
}

impl Device {
    /// Open the device called `name`, such as `ep3`.
    pub fn open(name: &str) -> Result<Device, Error> {
        let open = |file| File::open(&format!("{USB}/{name}.0/{file}"), libr9::ORDWR);
        Ok(Device { name: name.into(), data: open("data")?, ctl: open("ctl")? })
    }

    /// Whether the device called `name` was unplugged, which is no fault.
    pub fn is_gone(name: &str) -> bool {
        libr9::path_stat(&format!("{USB}/{name}.0")).is_err()
    }

    /// Send a request, and return the answer if it is for data.
    pub fn ask(&self, setup: Setup) -> Result<Vec<u8>, Error> {
        self.data.write(&setup.to_bytes())?;
        if !setup.is_to_host() {
            return Ok(Vec::new());
        }
        let mut answer = vec![0; setup.len.into()];
        let len = self.data.read(&mut answer)?;
        answer.truncate(len);
        Ok(answer)
    }

    /// Write a message to `ctl`.
    pub fn control(&self, message: &str) -> Result<(), Error> {
        self.ctl.write(message.as_bytes())
    }

    /// Write a message to `ctl` of the device called `name`, whoever has it open.
    pub fn tell(name: &str, message: &str) -> Result<(), Error> {
        File::open(&format!("{USB}/{name}.0/ctl"), libr9::OWRITE)?.write(message.as_bytes())
    }

    /// What `ctl` of the device called `name` says.
    pub fn lines(name: &str) -> Result<String, Error> {
        read_text(&format!("{USB}/{name}.0/ctl"))
    }

    /// Make `endpoint`, which sends by interrupts, and open its `data` and `ctl`.
    pub fn open_endpoint(&self, endpoint: &Endpoint) -> Result<(File, File), Error> {
        self.control(&format!("new {} intr r", endpoint.number))?;
        let name = format!("{}.{}", self.name, endpoint.number);
        let ctl = File::open(&format!("{USB}/{name}/ctl"), libr9::OWRITE)?;
        ctl.write(format!("maxpkt {}", endpoint.max_packet_size).as_bytes())?;
        ctl.write(format!("pollival {}", endpoint.interval).as_bytes())?;
        Ok((File::open(&format!("{USB}/{name}/data"), libr9::OREAD)?, ctl))
    }

    pub fn fds(&self) -> [u64; 2] {
        [self.data.fd(), self.ctl.fd()]
    }
}

/// All of a file that has text.
pub fn read_text(path: &str) -> Result<String, Error> {
    let file = File::open(path, libr9::OREAD)?;
    let mut all = Vec::new();
    let mut buf = [0; 512];
    loop {
        match file.read(&mut buf)? {
            0 => return Ok(String::from_utf8_lossy(&all).into_owned()),
            len => all.extend_from_slice(&buf[..len]),
        }
    }
}
