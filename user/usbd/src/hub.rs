//! A root hub: what comes to its ports gets an address and a process.

use alloc::{format, string::String, vec::Vec};

use libr9::{Error, File, Forked};
use usb::{Debounce, HubDescriptor, PortFeature, PortStatus, Setup, Speed, changes};

use crate::device::{Device, read_text};
use crate::{NO_ANSWER, USB, input};

/// The most bytes of a hub's descriptor: 7, and two maps of its 255 ports.
const DESCRIPTOR_LEN: u16 = 71;

/// How often the port is looked at while a new device's plug may bounce, in milliseconds.
const LOOK_MS: u64 = 10;

/// How often a device that doesn't come up is tried, and the first pause between two tries, in
/// milliseconds.  Each is twice the last.
const TRIES: u32 = 5;
const TRY_PAUSE_MS: u64 = 200;

/// The error of a port that already has a device.
const IN_USE: &str = "file is in use";

/// How often a device that the controller gives up, or that is silent, is tried again.  One that
/// has worked for [`LONG_ENOUGH_NS`] starts anew.
const LOSSES_MAX: usize = 5;
const LONG_ENOUGH_NS: i64 = 60_000_000_000;

const NS_PER_MS: i64 = 1_000_000;

/// The text that a driver gives a device which doesn't answer any more, for the hub's process.
const SILENT: &str = "doesn't answer";

/// The note with which it has the hub's process look for such devices, and how long it waits
/// before it sends another, in milliseconds.  One that comes just before the hub's changes are
/// read is missed.
const REMINDER: &str = "usb device is silent";
const REMIND_MS: u64 = 500;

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
    let own_pid = libr9::own_pid()?;
    let hub = Device::open(name)?;
    let descriptor = hub.ask(Setup::hub_descriptor(DESCRIPTOR_LEN))?;
    let ports = HubDescriptor::parse(&descriptor).map_err(|_| "bad hub descriptor")?.ports;
    let events = File::open(&format!("{USB}/{name}.1/data"), libr9::OREAD)?;
    // How many losses each port has had, and when the last was.
    let mut losses = [(0, 0); 256];
    loop {
        let mut map = [0; 32];
        let len = match events.read(&mut map) {
            Err(err) if err == "interrupted" => 0,
            len => len?,
        };
        let silent = silent_devices(name)?;
        for port in 1..=ports {
            let silent = silent.iter().find(|(at, _)| *at == port).map(|(_, device)| device);
            if silent.is_none() && !changes(&map[..len], ports).any(|changed| changed == port) {
                continue;
            }
            let (lost, last) = &mut losses[usize::from(port)];
            let now = libr9::nsec();
            if now - core::mem::replace(last, now) > LONG_ENOUGH_NS {
                *lost = 0;
            }
            match take_change(&hub, port)? {
                Change::None if silent.is_none() => continue,
                Change::Plugged => *lost = 0,
                Change::None | Change::Lost if *lost == LOSSES_MAX => {
                    libr9::eprintln!(
                        "usbd: {name} port {port}: given up, until it is plugged anew"
                    );
                    if let Some(device) = silent {
                        // This ends its driver.  It may have been unplugged since.
                        let _ = Device::tell(device, "detach");
                    }
                    continue;
                }
                Change::None | Change::Lost => *lost += 1,
            }
            let result = attach(&hub, port).and_then(|device| match device {
                Some(device) => start(&hub, &events, own_pid, &device),
                None => Ok(()),
            });
            if let Err(err) = result {
                libr9::report(&format!("{name} port {port}"), err);
            }
        }
    }
}

/// The devices at the hub called `name`, each after its port.
fn devices(name: &str) -> Result<Vec<(u8, String)>, Error> {
    let device = |line: &str| {
        let (port, number) = line.strip_prefix("port ")?.split_once(" device ")?;
        Some((port.parse().ok()?, format!("ep{number}")))
    };
    Ok(Device::lines(name)?.lines().filter_map(device).collect())
}

/// Those of them whose drivers say that they are silent.
fn silent_devices(name: &str) -> Result<Vec<(u8, String)>, Error> {
    let mut devices = devices(name)?;
    devices.retain(|(_, device)| {
        Device::lines(device).is_ok_and(|lines| lines.lines().nth(1) == Some(SILENT))
    });
    Ok(devices)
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

/// Sleep for `ms` milliseconds, whatever notes come.
fn pause(ms: u64) {
    let end = libr9::nsec() + ms as i64 * NS_PER_MS;
    while let left = end - libr9::nsec()
        && left > 0
    {
        libr9::sleep((left as u64).div_ceil(NS_PER_MS as u64));
    }
}

/// Wait until what was plugged in at `port` doesn't bounce any more.  Returns false if it is not
/// connected, and a later connection is a new change then.
fn settle(hub: &Device, port: u8) -> Result<bool, Error> {
    let now = || (libr9::nsec() / NS_PER_MS) as u64;
    let mut debounce = Debounce::new(now());
    loop {
        pause(LOOK_MS);
        let change = take_change(hub, port)?;
        if !status(hub, port)?.is_connected() {
            return Ok(false);
        }
        if debounce.is_over(now(), matches!(change, Change::Plugged)) {
            return Ok(true);
        }
    }
}

/// Give the device at `port` an address, and return its name, or nothing if it has gone.
///
/// If it was plugged anew after the first try, that is left for the next look at the hub's
/// changes, which begins from the start.
fn attach(hub: &Device, port: u8) -> Result<Option<String>, Error> {
    if !settle(hub, port)? {
        return Ok(None);
    }
    let mut tries = 0;
    loop {
        let result = address(hub, port);
        tries += 1;
        match result {
            Ok(()) => {
                let mut devices = devices(&hub.name)?.into_iter();
                return Ok(devices.find(|(at, _)| *at == port).map(|(_, device)| device));
            }
            // The device that is there works, and another reset would let it go.
            Err(err) if err == IN_USE => return Err(err),
            Err(_) => {}
        }
        if tries < TRIES {
            pause(TRY_PAUSE_MS << (tries - 1));
        }
        let status = status(hub, port)?;
        let is_new = status.changes().any(|change| change == PortFeature::ConnectionChange);
        if is_new || !status.is_connected() {
            return Ok(None);
        }
        if tries == TRIES {
            return result.map(|()| None);
        }
    }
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

/// Start the process that drives `device`, if it is still there.  It has none of the hub's files,
/// so that a later `usbd` can open them once the hub's own process, `hub_pid`, has ended.
fn start(hub: &Device, events: &File, hub_pid: u64, device: &str) -> Result<(), Error> {
    let driver = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;
    if let Forked::Child = libr9::fork(driver)? {
        for fd in hub.fds().into_iter().chain([events.fd()]) {
            let _ = libr9::close(fd);
        }
        let result = input::drive(device).or_else(|err| {
            if err != NO_ANSWER || Device::is_gone(device) {
                return Err(err);
            }
            libr9::eprintln!("usbd: {device}: {err}, so its port has to be reset");
            have_reset(device, hub_pid)
        });
        match result {
            Err(err) if !Device::is_gone(device) => libr9::fail(device, err),
            _ => libr9::exits(""),
        }
    }
    Ok(())
}

/// Have the process `hub_pid` reset the port of `device`, which is silent, and add it anew.
/// Returns when the device is gone, as it is after that, or when the process gives it up.
fn have_reset(device: &str, hub_pid: u64) -> Result<(), Error> {
    Device::tell(device, &format!("info {SILENT}"))?;
    while !Device::is_gone(device) {
        let note = File::open(&format!("#p/{hub_pid}/note"), libr9::OWRITE)?;
        // There may be too many that wait.
        let _ = note.write(REMINDER.as_bytes());
        libr9::sleep(REMIND_MS);
    }
    Ok(())
}

/// Handles the note of a driver whose device is silent.  It only has to end a read.
pub fn on_reminder(note: &str) -> bool {
    note == REMINDER
}
