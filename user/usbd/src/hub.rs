//! A hub: what comes to its ports gets an address and a process.
//!
//! The root hub of a controller and one that is plugged in differ in how they begin, and in who
//! says that the kernel has given a device up.  A root hub tells of that as a change.  Any other
//! hub doesn't know, so the device's own process has the hub's look.

use alloc::{format, string::String, vec::Vec};

use core::sync::atomic::{AtomicBool, Ordering};

use libr9::{Error, File, Forked};
use usb::{
    CLASS_HUB, Configuration, Debounce, HubDescriptor, HubFeature, HubStatus, PortFeature,
    PortStatus, Setup, Speed, changes,
};

use crate::USB;
use crate::device::{Device, read_text};
use crate::input::{self, BAD_DESCRIPTOR};

/// The most bytes of a hub's descriptor: 7, and two maps of its 255 ports.
const DESCRIPTOR_LEN: u16 = 71;

/// How often the port is looked at while a new device's plug may bounce, in milliseconds.
const LOOK_MS: u64 = 10;

/// How long a port may take to be reset, in milliseconds.  A hub does that in 10 to 20 (USB 2.0,
/// 7.1.7.5).
const RESET_MAX_MS: u64 = 500;

/// The protocol of a hub's setting in which each port has a translator (11.23.1).
const MANY_TRANSLATORS: u8 = 2;

/// How often a device may fail in a row before that is reported, and the pause before it is tried
/// again, in nanoseconds.  Each is twice the last.
const FAILURES_MAX: u32 = 5;
const PAUSE_NS: i64 = 200 * NS_PER_MS;

/// The pause from then on, which grows by itself up to the longest.  It goes on for as long as
/// something is connected, as what is built in can't be plugged anew.
const SLOW_PAUSE_NS: i64 = 10_000 * NS_PER_MS;
const SLOW_PAUSE_MAX_NS: i64 = 30_000 * NS_PER_MS;

/// How long a device has to have worked for its next failure to be the first again.
const LONG_ENOUGH_NS: i64 = 60_000 * NS_PER_MS;

/// How long after a try a change of the connection may come from the reset, and counts as a
/// failure.  A later one is a new plug.
const OWN_CHANGE_NS: i64 = 500 * NS_PER_MS;

/// How long ports that too much current has switched off stay off before they are tried again.
const POWER_PAUSE_MS: u64 = 1_000;

/// Why a device is tried again that the kernel let go though it is still plugged in.
const GIVEN_UP: &str = "the controller gave the device up";

/// The error of a port that already has a device.
const IN_USE: &str = "file is in use";

const NS_PER_MS: i64 = 1_000_000;

/// What the text begins with that a driver gives a device whose port has to be reset, for the
/// hub's process.  The error follows, cut to what fits.
const FAILED: &str = "!";
const ERROR_MAX: usize = 60;

/// The note with which it has the hub's process look at its devices, and how long it waits for a
/// reset before it sends another, in milliseconds.
const REMINDER: &str = "usb device has failed";
const REMIND_MS: u64 = 500;

/// The names of the root hubs.
pub fn all() -> Result<Vec<String>, Error> {
    let endpoints = read_text(&format!("{USB}/ctl"))?;
    let is_hub = |line: &&str| line.contains(" control ") && line.contains(" hub 0 ");
    let name = |line: &str| line.split_once(".0 ").map(|(name, _)| name.into());
    Ok(endpoints.lines().filter(is_hub).filter_map(name).collect())
}

/// What is known of a port.
struct Port {
    /// How often what is there has failed in a row.
    failures: u32,
    /// Whether the last try set a device up, and nothing is known to be wrong with it since.
    is_up: bool,
    /// When the last reset was over, and when the next try is due, if there is to be one.
    tried_at: i64,
    retry_at: Option<i64>,
    /// The error that was reported last, since it began to fail.
    told: String,
}

impl Port {
    /// A port that nothing was tried at.
    const NEW: Port = Port {
        failures: 0,
        is_up: false,
        tried_at: -LONG_ENOUGH_NS,
        retry_at: None,
        told: String::new(),
    };

    /// Note at the time `now` that the device has failed with `err`, and when it is tried again.
    /// Returns whether to report it, which is so after some failures and if it is no repeat.
    fn fail(&mut self, now: i64, err: &str) -> bool {
        if now - self.tried_at > LONG_ENOUGH_NS {
            self.failures = 0;
            self.told.clear();
        }
        self.failures += 1;
        self.is_up = false;
        let pause = match self.failures.checked_sub(FAILURES_MAX) {
            None => PAUSE_NS << (self.failures - 1),
            Some(more) => (SLOW_PAUSE_NS * (i64::from(more) + 1)).min(SLOW_PAUSE_MAX_NS),
        };
        self.retry_at = Some(now + pause);
        let is_news = self.failures >= FAILURES_MAX && self.told != err;
        if is_news {
            self.told = err.into();
        }
        is_news
    }
}

/// Send `hub` a request, and once more if that fails, as all that is behind the hub depends on it.
fn ask(hub: &Device, setup: Setup) -> Result<Vec<u8>, Error> {
    hub.ask(setup).or_else(|_| hub.ask(setup))
}

fn describe(hub: &Device) -> Result<HubDescriptor, Error> {
    let descriptor = ask(hub, Setup::hub_descriptor(DESCRIPTOR_LEN))?;
    crate::print_descriptor(&hub.name, "hub", &descriptor);
    HubDescriptor::parse(&descriptor).map_err(|_| BAD_DESCRIPTOR.into())
}

/// Do [`watch`] for the root hub called `name`.
pub fn drive_root(name: &str) -> Result<(), Error> {
    let hub = Device::open(name)?;
    let count = describe(&hub)?.ports;
    let events = File::open(&format!("{USB}/{name}.1/data"), libr9::OREAD)?;
    watch(&hub, &events, count, true)
}

/// Set up a hub that is plugged in, and do [`watch`] for it.  What was at its ports before is
/// gone, as it begins anew.
pub fn drive(hub: &Device) -> Result<(), Error> {
    let start = ask(hub, Setup::configuration_descriptor(0, 9))?;
    let len = Configuration::total_len(&start).map_err(|_| BAD_DESCRIPTOR)?;
    let all = ask(hub, Setup::configuration_descriptor(0, len))?;
    crate::print_descriptor(&hub.name, "configuration", &all);
    let configuration = Configuration::parse(&all).map_err(|_| BAD_DESCRIPTOR)?;
    let settings = || configuration.interfaces().filter(|setting| setting.class == CLASS_HUB);
    let many = settings().find(|setting| setting.protocol == MANY_TRANSLATORS);
    let setting = many.or_else(|| settings().next()).ok_or(BAD_DESCRIPTOR)?;
    let endpoint = setting.interrupt_in().ok_or(BAD_DESCRIPTOR)?;
    ask(hub, Setup::set_configuration(configuration.value))?;
    if many.is_some() {
        ask(hub, Setup::set_interface(setting.number, setting.alternate))?;
    }
    let HubDescriptor { ports, think_time, power_good_ms, .. } = describe(hub)?;
    let translators = if many.is_some() { "many" } else { "one" };
    hub.control(&format!("hub {ports} {think_time} {translators}"))?;
    hub.control("info hub")?;
    let (events, _) = hub.open_endpoint(&endpoint)?;
    switch_on(hub, ports)?;
    pause(power_good_ms.into());
    watch(hub, &events, ports, false)
}

fn switch_on(hub: &Device, count: u8) -> Result<(), Error> {
    (1..=count).try_for_each(|port| {
        ask(hub, Setup::set_port_feature(port, PortFeature::Power)).map(|_| ())
    })
}

/// Start a process for each device at the `count` ports of `hub`, now and later.  Returns only
/// with an error, as when the controller has failed or the hub is gone.
///
/// A device that fails is tried again later, one try at a time, so that no other port waits.  A
/// hub that isn't a root hub has each port looked at once without a change, and may lack a device
/// that the kernel gave up.
fn watch(hub: &Device, events: &File, count: u8, is_root: bool) -> Result<(), Error> {
    let name = &hub.name[..];
    let own_pid = libr9::own_pid()?;
    let mut ports = [const { Port::NEW }; 256];
    if !is_root {
        ports[1..=count.into()].fill_with(|| Port { retry_at: Some(0), ..Port::NEW });
    }
    loop {
        let next = ports.iter().filter_map(|port| port.retry_at).min();
        input::set_alarm(next.map(|at| ((at - libr9::nsec()) / NS_PER_MS).max(1) as u64));
        if IS_REMINDED.swap(false, Ordering::Relaxed) {
            input::set_alarm(Some(1));
        }
        let mut map = [0; 32];
        let len = match events.read(&mut map) {
            Err(err) if err == "interrupted" => 0,
            len => len?,
        };
        input::set_alarm(None);
        if changes(&map[..len], count).any(|changed| changed == 0) {
            take_hub_change(hub, count)?;
        }
        let here = devices(name)?;
        let failed = failed_devices(&here);
        for number in 1..=count {
            let port = &mut ports[usize::from(number)];
            let now = libr9::nsec();
            let is_due = |port: &Port| port.retry_at.is_some_and(|at| at <= now);
            let failed = failed.iter().find(|(at, ..)| *at == number);
            let has_changed = changes(&map[..len], count).any(|changed| changed == number);
            let is_missing = !is_root && port.is_up && here.iter().all(|(at, _)| *at != number);
            if !has_changed && failed.is_none() && !is_missing && !is_due(port) {
                continue;
            }
            let report = |err: Error| {
                libr9::report(&format!("{name} port {number}, which is tried again"), err);
            };
            let later = || Some(libr9::nsec() + POWER_PAUSE_MS as i64 * NS_PER_MS);
            let err = match take_change(hub, number)? {
                Change::Off => {
                    let is_on = is_due(port) && power(hub, number)?;
                    port.retry_at = if is_on { None } else { later() };
                    port.is_up = false;
                    None
                }
                Change::Plugged if now - port.tried_at > OWN_CHANGE_NS => {
                    *port = Port { retry_at: Some(now), ..Port::NEW };
                    None
                }
                Change::Plugged if !port.is_up => {
                    port.retry_at = port.retry_at.or(Some(now));
                    None
                }
                Change::Plugged => Some("the connection changes after a reset"),
                Change::Lost if port.is_up => Some(GIVEN_UP),
                Change::None if is_missing => Some(GIVEN_UP),
                Change::None if port.is_up => failed.map(|(_, _, err)| &err[..]),
                _ => None,
            };
            if let Some((_, device, _)) = failed {
                let _ = Device::tell(device, "detach");
            }
            if let Some(err) = err {
                if port.fail(now, err) {
                    report(err.into());
                } else if port.failures < FAILURES_MAX {
                    libr9::eprintln!("usbd: {name} port {number}: {err}, so it is reset");
                }
            }
            if !is_due(port) {
                continue;
            }
            port.retry_at = None;
            match settle(hub, number)? {
                Change::Gone => continue,
                Change::Off => {
                    port.retry_at = later();
                    continue;
                }
                _ => {}
            }
            let result = attach(hub, number).and_then(|device| match device {
                Some(device) => start(hub, events, own_pid, &device, &port.told),
                None => {
                    IS_REMINDED.store(true, Ordering::Relaxed);
                    Ok(())
                }
            });
            (port.is_up, port.tried_at) = (true, libr9::nsec());
            match result {
                Err(err) if err == IN_USE => libr9::report(&format!("{name} port {number}"), err),
                Err(err) if port.fail(port.tried_at, err.as_str()) => report(err),
                _ => {}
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

/// Those of `devices` whose drivers ask for a reset, each with the error.
fn failed_devices(devices: &[(u8, String)]) -> Vec<(u8, String, String)> {
    let with_error = |(port, device): &(u8, String)| {
        let err = Device::lines(device).ok()?.lines().nth(1)?.strip_prefix(FAILED)?.into();
        Some((*port, device.clone(), err))
    };
    devices.iter().filter_map(with_error).collect()
}

/// Clear what has changed at the hub itself.  Too much current has switched its ports off, and
/// once that is over they are to be switched on again (USB 2.0, 11.12.5), after a pause, as what
/// caused it may still be there.
fn take_hub_change(hub: &Device, count: u8) -> Result<(), Error> {
    let answer = ask(hub, Setup::hub_status())?;
    let status = HubStatus::parse(&answer).map_err(|_| "bad hub status")?;
    if status.local_power_changed {
        ask(hub, Setup::clear_hub_feature(HubFeature::LocalPowerChange))?;
    }
    if status.over_current_changed {
        ask(hub, Setup::clear_hub_feature(HubFeature::OverCurrentChange))?;
        if !status.is_over_current {
            pause(POWER_PAUSE_MS);
            switch_on(hub, count)?;
        }
    }
    Ok(())
}

/// What has happened at a port.
enum Change {
    /// Nothing that needs work.
    None,
    /// Nothing is connected.
    Gone,
    /// A device was plugged in.
    Plugged,
    /// The device is still there, but the controller had to give it up.
    Lost,
    /// The port has no power.
    Off,
}

/// Clear what has changed at `port`, and return what that means.
fn take_change(hub: &Device, port: u8) -> Result<Change, Error> {
    let (mut is_new, mut is_lost) = (false, false);
    for change in status(hub, port)?.changes() {
        is_new |= change == PortFeature::ConnectionChange;
        is_lost |= change == PortFeature::EnableChange;
        ask(hub, Setup::clear_port_feature(port, change))?;
    }
    // Only now, as a change that came before it was cleared is told no more.
    let status = status(hub, port)?;
    if !status.is_powered() {
        return Ok(Change::Off);
    }
    Ok(match status.is_connected() {
        true if is_new => Change::Plugged,
        // The port may say that it is enabled all the same.
        true if is_lost => Change::Lost,
        true => Change::None,
        false => Change::Gone,
    })
}

/// Switch `port` on again, unless there is still too much current, and return whether that was done.
/// Not each hub says at which port that is.
fn power(hub: &Device, port: u8) -> Result<bool, Error> {
    let answer = ask(hub, Setup::hub_status())?;
    let of_hub = HubStatus::parse(&answer).map_err(|_| "bad hub status")?;
    let is_safe = !of_hub.is_over_current && !status(hub, port)?.is_over_current();
    if is_safe {
        ask(hub, Setup::set_port_feature(port, PortFeature::Power))?;
    }
    Ok(is_safe)
}

fn status(hub: &Device, port: u8) -> Result<PortStatus, Error> {
    let answer = ask(hub, Setup::port_status(port))?;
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

/// Wait until what was plugged in at `port` doesn't bounce any more.  Returns the last change, which
/// is that it has gone or the port is off if it is not connected.  A later connection is a new
/// change then.
fn settle(hub: &Device, port: u8) -> Result<Change, Error> {
    let now = || (libr9::nsec() / NS_PER_MS) as u64;
    let mut debounce = Debounce::new(now());
    loop {
        pause(LOOK_MS);
        let change = take_change(hub, port)?;
        let is_gone = matches!(change, Change::Gone | Change::Off);
        if is_gone || debounce.is_over(now(), matches!(change, Change::Plugged)) {
            return Ok(change);
        }
    }
}

/// Reset `port` and give the device there an address, and return its name, or nothing if it
/// has gone.
fn attach(hub: &Device, port: u8) -> Result<Option<String>, Error> {
    address(hub, port)?;
    let mut devices = devices(&hub.name)?.into_iter();
    Ok(devices.find(|(at, _)| *at == port).map(|(_, device)| device))
}

fn address(hub: &Device, port: u8) -> Result<(), Error> {
    hub.ask(Setup::set_port_feature(port, PortFeature::Reset))?;
    // A root hub answers only when that is over.
    let end = libr9::nsec() + RESET_MAX_MS as i64 * NS_PER_MS;
    let mut now = status(hub, port)?;
    while now.is_in_reset() && libr9::nsec() < end {
        pause(LOOK_MS);
        now = status(hub, port)?;
    }
    // Some hubs tell of the port as enabled, too.  Later that would mean that it isn't any more.
    let is_own =
        |change: &_| matches!(change, PortFeature::ResetChange | PortFeature::EnableChange);
    for change in now.changes().filter(is_own) {
        ask(hub, Setup::clear_port_feature(port, change))?;
    }
    let speed = match now.speed().ok_or("not enabled by a reset")? {
        Speed::Low => "low",
        Speed::Full => "full",
        Speed::High => "high",
    };
    hub.control(&format!("newdev {speed} {port}"))
}

/// Start the process that drives `device`, if it is still there.  It has none of the hub's files,
/// so that a later `usbd` can open them once the hub's own process, `hub_pid`, has ended.
/// The error that was reported last is `told`.
fn start(hub: &Device, events: &File, hub_pid: u64, device: &str, told: &str) -> Result<(), Error> {
    let driver = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;
    if let Forked::Child = libr9::fork(driver)? {
        for fd in hub.fds().into_iter().chain([events.fd()]) {
            let _ = libr9::close(fd);
        }
        let result = input::drive(device, told).or_else(|err| match err {
            err if err == input::BAD_DESCRIPTOR && told == input::BAD_DESCRIPTOR => Err(err),
            err => have_reset(device, hub_pid, err),
        });
        match result {
            Err(err) if !Device::is_gone(device) => libr9::fail(device, err),
            _ => {
                let _ = remind(hub_pid);
                libr9::exits("")
            }
        }
    }
    Ok(())
}

/// Have the process `hub_pid` let `device` go, which has failed with `err`, reset its port and add
/// it anew.  Returns when the device is gone.  A note that can't be sent, as too many wait, is made
/// up for by the next.
fn have_reset(device: &str, hub_pid: u64, err: Error) -> Result<(), Error> {
    Device::tell(device, &format!("info {FAILED}{:.ERROR_MAX$}", err.as_str()))?;
    while !Device::is_gone(device) {
        let _ = remind(hub_pid)?;
        libr9::sleep(REMIND_MS);
    }
    Ok(())
}

/// Have the process `hub_pid` look at its devices.  The error of a note that can't be sent comes
/// apart from that of a process that has ended.
fn remind(hub_pid: u64) -> Result<Result<(), Error>, Error> {
    let note = File::open(&format!("#p/{hub_pid}/note"), libr9::OWRITE)?;
    Ok(note.write(REMINDER.as_bytes()))
}

/// Whether a driver has sent [`REMINDER`] since the hub's process last waited.
static IS_REMINDED: AtomicBool = AtomicBool::new(false);

/// Handles that note.  The alarm ends a read that has only just begun.
pub fn on_reminder(note: &str) -> bool {
    let is_reminder = note == REMINDER;
    if is_reminder {
        IS_REMINDED.store(true, Ordering::Relaxed);
        input::set_alarm(Some(1));
    }
    is_reminder
}
