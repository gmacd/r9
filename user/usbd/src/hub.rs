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

/// The error of a port that already has a device.
const IN_USE: &str = "file is in use";

/// How often a device that the controller gives up is tried again.  One that has worked for
/// [`LONG_ENOUGH_NS`] starts anew.
const LOSSES_MAX: usize = 5;
const LONG_ENOUGH_NS: i64 = 60_000_000_000;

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
    // How many losses each port has had, and when the last was.
    let mut losses = [(0, 0); 256];
    loop {
        let mut map = [0; 32];
        let len = events.read(&mut map)?;
        for port in changes(&map[..len], ports).filter(|&port| port != 0) {
            let (lost, last) = &mut losses[usize::from(port)];
            let now = libr9::nsec();
            if now - core::mem::replace(last, now) > LONG_ENOUGH_NS {
                *lost = 0;
            }
            match take_change(&hub, port)? {
                Change::None => continue,
                Change::Plugged => *lost = 0,
                Change::Lost if *lost == LOSSES_MAX => {
                    libr9::eprintln!(
                        "usbd: {name} port {port}: given up, until it is plugged anew"
                    );
                    continue;
                }
                Change::Lost => *lost += 1,
            }
            let result = attach(&hub, port).and_then(|device| match device {
                Some(device) => start(&hub, &events, &device),
                None => Ok(()),
            });
            if let Err(err) = result {
                libr9::report(&format!("{name} port {port}"), err);
            }
        }
    }
}

/// What has happened at a port.
enum Change {
    /// Nothing that needs work.
    None,
    /// A device was plugged in.
    Plugged,
    /// The device is still there, but the controller had to give it up.
    Lost,
}

/// Clear what has changed at `port`, and return what that means.
fn take_change(hub: &Device, port: u8) -> Result<Change, Error> {
    let (mut is_new, mut is_lost) = (false, false);
    for change in status(hub, port)?.changes() {
        is_new |= change == PortFeature::ConnectionChange;
        is_lost |= change == PortFeature::EnableChange;
        hub.ask(Setup::clear_port_feature(port, change))?;
    }
    // Only now, as a change that came before it was cleared is told no more.
    let status = status(hub, port)?;
    Ok(match status.is_connected() {
        true if is_new => Change::Plugged,
        // The port may say that it is enabled all the same.
        true if is_lost => Change::Lost,
        _ => Change::None,
    })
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
        if result.is_err_and(|err| err == IN_USE) {
            // The device that is there works, and another reset would let it go.
            break;
        }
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

/// Start the process that drives `device`, if it is still there.  It has none of the hub's files, so that a
/// later `usbd` can open them once the hub's own process has ended.
fn start(hub: &Device, events: &File, device: &str) -> Result<(), Error> {
    let driver = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;
    if let Forked::Child = libr9::fork(driver)? {
        for fd in hub.fds().into_iter().chain([events.fd()]) {
            let _ = libr9::close(fd);
        }
        match input::drive(device) {
            Err(err) if !Device::is_gone(device) => libr9::fail(device, err),
            _ => libr9::exits(""),
        }
    }
    Ok(())
}
