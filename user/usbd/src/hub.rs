//! A root hub: what comes to its ports gets an address and a process.

use alloc::{format, string::String, vec::Vec};

use libr9::{Error, File, Forked};
use usb::{HubDescriptor, PortFeature, PortStatus, Setup, Speed, changes};

use crate::device::{Device, read_text};
use crate::{USB, input};

/// The most bytes of a hub's descriptor: 7, and two maps of its 255 ports.
const DESCRIPTOR_LEN: u16 = 71;

/// How long a device's plug may bounce, in milliseconds (USB 2.0, 7.1.7.3).
const DEBOUNCE_MS: u64 = 100;

/// How often a device that doesn't come up is tried.
const TRIES: usize = 3;

/// The names of the root hubs.
pub fn all() -> Result<Vec<String>, Error> {
    let endpoints = read_text(&format!("{USB}/ctl"))?;
    let is_hub = |line: &&str| line.contains(" control ") && line.contains(" hub 0 ");
    let name = |line: &str| line.split_once(".0 ").map(|(name, _)| name.into());
    Ok(endpoints.lines().filter(is_hub).filter_map(name).collect())
}

/// Start a process for each device at the hub called `name`, now and later.  Returns only with an
/// error, as when the controller has failed.
pub fn watch(name: &str) -> Result<(), Error> {
    let hub = Device::open(name)?;
    let descriptor = hub.ask(Setup::hub_descriptor(DESCRIPTOR_LEN))?;
    let ports = HubDescriptor::parse(&descriptor).map_err(|_| "bad hub descriptor")?.ports;
    let events = File::open(&format!("{USB}/{name}.1/data"), libr9::OREAD)?;
    loop {
        let mut map = [0; 32];
        let len = events.read(&mut map)?;
        for port in changes(&map[..len], ports).filter(|&port| port != 0) {
            if !has_come(&hub, port)? {
                continue;
            }
            match attach(&hub, port) {
                Ok(Some(device)) => start(&hub, &events, &device)?,
                Ok(None) => {}
                Err(err) => libr9::report(&format!("{name} port {port}"), err),
            }
        }
    }
}

/// Clear what has changed at `port`, and return whether a device was plugged in.
fn has_come(hub: &Device, port: u8) -> Result<bool, Error> {
    let status = status(hub, port)?;
    let mut has_changed = false;
    for change in status.changes() {
        has_changed |= change == PortFeature::ConnectionChange;
        hub.ask(Setup::clear_port_feature(port, change))?;
    }
    Ok(has_changed && status.is_connected())
}

fn status(hub: &Device, port: u8) -> Result<PortStatus, Error> {
    let answer = hub.ask(Setup::port_status(port))?;
    PortStatus::parse(&answer).map_err(|_| "bad port status".into())
}

/// Give the device at `port` an address, and return its name, or nothing if it has gone.
fn attach(hub: &Device, port: u8) -> Result<Option<String>, Error> {
    let mut result = Ok(());
    for _ in 0..TRIES {
        libr9::sleep(DEBOUNCE_MS);
        if !status(hub, port)?.is_connected() {
            return Ok(None);
        }
        result = address(hub, port);
        if result.is_ok() {
            let prefix = format!("port {port} device ");
            let lines = hub.lines()?;
            let number = lines.lines().find_map(|line| line.strip_prefix(&prefix[..]));
            return Ok(number.map(|number| format!("ep{number}")));
        }
    }
    result.map(|()| None)
}

fn address(hub: &Device, port: u8) -> Result<(), Error> {
    hub.ask(Setup::set_port_feature(port, PortFeature::Reset))?;
    let speed = match status(hub, port)?.speed().ok_or("not enabled by a reset")? {
        Speed::Low => "low",
        Speed::Full => "full",
        Speed::High => "high",
    };
    hub.control(&format!("newdev {speed} {port}"))
}

/// Start the process that drives `device`.  It has none of the hub's files, so that a
/// later `usbd` can open them once the hub's own process has ended.
fn start(hub: &Device, events: &File, device: &str) -> Result<(), Error> {
    let driver = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;
    if let Forked::Child = libr9::fork(driver)? {
        for fd in hub.fds().into_iter().chain([events.fd()]) {
            let _ = libr9::close(fd);
        }
        match input::drive(device) {
            Err(err) if err != crate::DETACHED => libr9::fail(device, err),
            _ => libr9::exits(""),
        }
    }
    Ok(())
}
