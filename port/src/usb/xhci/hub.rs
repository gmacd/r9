//! The root ports of a controller, as the ports of a hub (USB 2.0, 11.24.2).
//!
//! The driver clears each change in PORTSC as soon as it is told of it, and keeps it here
//! until a program clears it.  A controller tells of no more changes of a port that has one
//! left (4.19.2), and an unplug must be seen whatever the program does.
//!
//! A device is gone once its port isn't enabled, or has had another connection or an error,
//! whoever is told of that first.  Nothing but a reset enables a port, and one is only reset
//! here.

use super::context::Place;
use super::device::{ERR_KEPT, Gone};
use super::driver::{Controller, Host, State};
use super::{
    NO_ANSWER, PORTSC_CHANGES, PORTSC_CONNECTED, PORTSC_CONNECTION_CHANGE, PORTSC_ENABLE_CHANGE,
    PORTSC_ENABLED, PORTSC_LINK, PORTSC_LINK_SUSPENDED, PORTSC_OVERCURRENT,
    PORTSC_OVERCURRENT_CHANGE, PORTSC_POWER, PORTSC_RESET, PORTSC_RESET_CHANGE, port_speed_id,
    portsc_with, portsc_with_power,
};
use crate::Result;
use crate::chan::ERR_INUSE;
use crate::proc::check_interrupted;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use crate::usb::{ERR_BADREQUEST, ERR_PACKET, ERR_PORT, Pipe, Socket};
use alloc::boxed::Box;
use usb::{PortFeature, Speed};

/// How long the reset of a port may take.  The controller drives it for at least 50 ms
/// (USB 2.0, 7.1.7.5), and finds the speed at its end.
pub const RESET_MS: u64 = 1_000;

/// The error string for a port whose reset doesn't end.
pub const ERR_RESET: &str = "the usb port doesn't end its reset";

/// The changes of a port, as the bits of its status (11.24.2.7.2).
const CHANGED_CONNECTION: u16 = 1 << 0;
const CHANGED_ENABLE: u16 = 1 << 1;
const CHANGED_OVERCURRENT: u16 = 1 << 3;
const CHANGED_RESET: u16 = 1 << 4;

/// The changes that a PORTSC shows, in that form.  The others mean nothing at a USB 2 port
/// that is never suspended.
fn changes(portsc: u32) -> u16 {
    [
        (PORTSC_CONNECTION_CHANGE, CHANGED_CONNECTION),
        (PORTSC_ENABLE_CHANGE, CHANGED_ENABLE),
        (PORTSC_OVERCURRENT_CHANGE, CHANGED_OVERCURRENT),
        (PORTSC_RESET_CHANGE, CHANGED_RESET),
    ]
    .into_iter()
    .filter(|(bit, _)| portsc & bit != 0)
    .fold(0, |all, (_, bit)| all | bit)
}

/// The state that a PORTSC shows (11.24.2.7.1).
fn status(portsc: u32) -> u16 {
    let is_enabled = portsc & PORTSC_ENABLED != 0;
    let speed = port_speed_id(portsc);
    [
        (portsc & PORTSC_CONNECTED != 0, 0),
        (is_enabled, 1),
        (is_enabled && portsc & PORTSC_LINK == PORTSC_LINK_SUSPENDED, 2),
        (portsc & PORTSC_OVERCURRENT != 0, 3),
        (portsc & PORTSC_RESET != 0, 4),
        (portsc & PORTSC_POWER != 0, 8),
        (is_enabled && speed == super::context::speed_id(Speed::Low), 9),
        (is_enabled && speed == super::context::speed_id(Speed::High), 10),
    ]
    .into_iter()
    .fold(0, |all, (is_set, bit)| all | u16::from(is_set) << bit)
}

/// What the driver keeps of the ports, under its lock.
pub(super) struct Hub {
    /// The changes of each port that no program has cleared.
    changes: Box<[u8; 256]>,

    /// Whether endpoint 0 and that of the changes are open.
    is_open: [bool; 2],

    /// A device may have to be let go, for the reader of the changes to do.
    pub has_gone_devices: bool,
}

impl Hub {
    pub fn new() -> Self {
        Self { changes: Box::new([0; 256]), is_open: [false; 2], has_gone_devices: false }
    }

    fn has_changes(&self) -> bool {
        self.changes.iter().any(|changes| *changes != 0)
    }

    pub fn open_files(&self) -> usize {
        self.is_open.iter().filter(|is_open| **is_open).count()
    }
}

/// Where the reader of the changes waits, and the turn of the readers.
pub(super) struct HubGate {
    turn: QLock<()>,
    pub changed: Rendez,
}

impl HubGate {
    pub const fn new() -> Self {
        Self { turn: QLock::new(()), changed: Rendez::new() }
    }
}

impl State {
    /// The driver has disabled `port` for an error, which a hub tells of (11.24.2.7.2.2).
    pub(super) fn tell_of_disabled(&mut self, port: u8) {
        self.hub.changes[usize::from(port)] |= CHANGED_ENABLE as u8;
        self.wakes.hub = true;
    }
}

/// The place in [`Hub::is_open`] of a pipe that a root hub has.
fn place_of(pipe: Pipe) -> Result<usize> {
    match (pipe.number(), pipe.sends()) {
        (0, _) => Ok(0),
        (1, true) => Ok(1),
        _ => Err(ERR_BADREQUEST),
    }
}

impl<H: Host> Controller<H> {
    /// Note what has changed at `port`, which speaks USB 2, and clear it in its register.
    /// Returns what the register had.
    pub(super) fn look_at_port(&self, state: &mut State, port: u8) -> u32 {
        let reg = self.portsc(port);
        let portsc = self.host.read32(reg);
        if portsc == NO_ANSWER {
            return portsc;
        }
        if portsc & PORTSC_CHANGES != 0 {
            self.host.write32(reg, portsc_with(portsc, portsc & PORTSC_CHANGES));
        }
        let changes = changes(portsc);
        if changes != 0 {
            state.hub.changes[usize::from(port)] |= changes as u8;
            state.wakes.hub = true;
        }
        let is_lost = changes & (CHANGED_CONNECTION | CHANGED_ENABLE) != 0;
        if is_lost || portsc & PORTSC_ENABLED == 0 {
            state.lose_devices_at(port);
        }
        portsc
    }

    pub(super) fn look_at_ports(&self, state: &mut State) {
        for port in (1..=self.capabilities.ports).filter(|port| self.is_usb2(*port)) {
            self.look_at_port(state, port);
        }
    }

    /// Do `op` with the state and the PORTSC of `port`, if the controller works and has such
    /// a port, and then wake whom that concerns.
    fn with_port<R>(&self, port: u8, op: impl FnOnce(&mut State, u32) -> Result<R>) -> Result<R> {
        if port == 0 || port > self.capabilities.ports || !self.is_usb2(port) {
            return Err(ERR_PORT);
        }
        let result = self.state.with_leaf(|state| {
            state.check()?;
            match self.look_at_port(state, port) {
                NO_ANSWER => Err(ERR_PORT),
                portsc => op(state, portsc),
            }
        });
        self.tell(false);
        result
    }

    pub(super) fn port_status(&self, port: u8) -> Result<[u8; 4]> {
        if (1..=self.capabilities.ports).contains(&port) && !self.is_usb2(port) {
            return Ok([0; 4]);
        }
        self.with_port(port, |state, portsc| {
            let [low, high] = status(portsc).to_le_bytes();
            Ok([low, high, state.hub.changes[usize::from(port)], 0])
        })
    }

    pub(super) fn set_port_feature(&self, port: u8, feature: u16) -> Result<()> {
        if feature == PortFeature::Reset as u16 {
            self.reset_port(port)
        } else if feature == PortFeature::Power as u16 {
            self.with_port(port, |_, portsc| {
                self.host.write32(self.portsc(port), portsc_with_power(portsc, true));
                Ok(())
            })
        } else {
            Err(ERR_BADREQUEST)
        }
    }

    pub(super) fn clear_port_feature(&self, port: u8, feature: u16) -> Result<()> {
        let is = |known: PortFeature| feature == known as u16;
        if is(PortFeature::Enable) {
            return self.with_port(port, |state, portsc| {
                self.disable_port(state, port, portsc);
                Ok(())
            });
        }
        if is(PortFeature::Power) {
            return self.with_port(port, |state, portsc| {
                self.host.write32(self.portsc(port), portsc_with_power(portsc, false));
                state.lose_devices_at(port);
                Ok(())
            });
        }
        let first = PortFeature::ConnectionChange as u16;
        let last = PortFeature::ResetChange as u16;
        if !(first..=last).contains(&feature) {
            return Err(ERR_BADREQUEST);
        }
        self.with_port(port, |state, _| {
            state.hub.changes[usize::from(port)] &= !(1 << (feature - first));
            Ok(())
        })
    }

    /// Disable `port`, whose register reads `portsc`, and with it what is there.
    pub(super) fn disable_port(&self, state: &mut State, port: u8, portsc: u32) {
        if portsc != NO_ANSWER && portsc & PORTSC_ENABLED != 0 {
            self.host.write32(self.portsc(port), portsc_with(portsc, PORTSC_ENABLED));
        }
        state.lose_devices_at(port);
    }

    /// Reset `port`, and wait until that is over.
    ///
    /// A device answers without an address from then until it has one, and only one may do
    /// so at a time.  So any other port that was reset and whose device got none is
    /// disabled first, one of another hub too.  The turn keeps a device from being addressed
    /// meanwhile.
    fn reset_port(&self, port: u8) -> Result<()> {
        self.reset_in_turn(0, || {
            self.turn_off_unaddressed(None);
            self.turn.with(|_| self.reset_root_port(port))
        })
    }

    /// Disable every root port but `but` whose device has no address.
    pub(super) fn disable_unaddressed(&self, state: &mut State, but: Option<u8>) {
        for port in (1..=self.capabilities.ports).filter(|port| Some(*port) != but) {
            if self.is_usb2(port) && !state.has_address_at(port) {
                let portsc = self.host.read32(self.portsc(port));
                self.disable_port(state, port, portsc);
            }
        }
    }

    fn reset_root_port(&self, port: u8) -> Result<()> {
        self.with_port(port, |state, portsc| {
            if portsc & PORTSC_CONNECTED == 0 || portsc & PORTSC_POWER == 0 {
                return Err(ERR_PORT);
            }
            self.disable_unaddressed(state, Some(port));
            state.lose_devices_at(port);
            self.host.write32(self.portsc(port), portsc_with(portsc, PORTSC_RESET));
            Ok(())
        })?;
        let is_over = |state: &State| {
            state.failure.is_some() || self.host.read32(self.portsc(port)) & PORTSC_RESET == 0
        };
        if !self.sleep_until(&self.done, RESET_MS, is_over) {
            return Err(ERR_RESET);
        }
        self.with_port(port, |state, _| {
            state.claim = Some(Socket { hub: 0, port });
            Ok(())
        })
    }

    pub(super) fn open_hub(&self, pipe: Pipe) -> Result<()> {
        let place = place_of(pipe)?;
        self.state.with_leaf(|state| {
            if core::mem::replace(&mut state.hub.is_open[place], true) {
                return Err(ERR_INUSE);
            }
            if place == 1 && state.failure.is_none() {
                for port in (1..=self.capabilities.ports).filter(|port| self.is_usb2(*port)) {
                    let portsc = self.look_at_port(state, port);
                    if portsc != NO_ANSWER && portsc & PORTSC_CONNECTED != 0 {
                        state.hub.changes[usize::from(port)] |= CHANGED_CONNECTION as u8;
                    }
                }
            }
            Ok(())
        })?;
        self.tell(false);
        Ok(())
    }

    pub(super) fn close_hub(&self, pipe: Pipe) {
        if let Ok(place) = place_of(pipe) {
            self.state.with_leaf(|state| state.hub.is_open[place] = false);
        }
    }

    pub(super) fn hub_is_open(&self, pipe: Pipe) -> bool {
        place_of(pipe).is_ok_and(|place| self.state.with_leaf(|state| state.hub.is_open[place]))
    }

    /// Sleep until a port has a change that no program has cleared, and put the map of those
    /// that do in `buf`: a bit for the hub itself, which never has one, and one for each
    /// port (11.12.4).  The process also lets go the devices that are gone meanwhile.
    ///
    /// Once the controller has failed this does too, though there are changes left: nobody
    /// could clear them.
    pub(super) fn read_changes(&self, buf: &mut [u8]) -> Result<usize> {
        let len = usize::from(self.capabilities.ports) / 8 + 1;
        let map = buf.get_mut(..len).ok_or(ERR_PACKET)?;
        self.hub_gate.turn.with_interruptible(|_| {
            loop {
                self.let_go(Gone::New);
                check_interrupted()?;
                let is_found = self.state.with_leaf(|state| {
                    state.check()?;
                    map.fill(0);
                    for (port, _) in
                        state.hub.changes.iter().enumerate().filter(|(_, changes)| **changes != 0)
                    {
                        map[port / 8] |= 1 << (port % 8);
                    }
                    Ok(state.hub.has_changes())
                })?;
                if is_found {
                    return Ok(len);
                }
                self.hub_gate.changed.sleep(|| {
                    self.state.with_leaf(|state| {
                        state.hub.has_changes()
                            || state.hub.has_gone_devices
                            || state.failure.is_some()
                    })
                })?;
            }
        })
    }

    /// Let go what was at `place` before, so that a device there can have a slot.  A
    /// controller may refuse a second one for the same port.
    pub(super) fn clear_port(&self, place: Place) -> Result<()> {
        self.let_go(Gone::New);
        let is_kept = self.state.with_leaf(|state| state.has_gone_at(place));
        if is_kept && self.let_go(Gone::All) > 0 {
            let is_kept = self.state.with_leaf(|state| state.has_gone_at(place));
            return if is_kept { Err(ERR_KEPT) } else { Ok(()) };
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use usb::PortStatus;

    fn as_hub(portsc: u32) -> PortStatus {
        let [low, high] = status(portsc).to_le_bytes();
        PortStatus::parse(&[low, high, changes(portsc) as u8, 0]).unwrap()
    }

    #[test]
    fn a_port_looks_like_a_hubs() {
        let port = as_hub(0x0002_06e1);
        assert!(port.is_connected() && port.is_powered() && !port.is_enabled());
        assert_eq!((port.speed(), port.changes().count()), (None, 1));
        for (id, speed) in [(1, Speed::Full), (2, Speed::Low), (3, Speed::High)] {
            assert_eq!(as_hub(0x203 | id << 10).speed(), Some(speed));
        }
        assert!(as_hub(0x263).is_suspended() && !as_hub(0x261).is_suspended());
        assert!(as_hub(0x8).is_over_current() && as_hub(0x10).is_in_reset());
        let all = [
            PortFeature::ConnectionChange,
            PortFeature::EnableChange,
            PortFeature::OverCurrentChange,
            PortFeature::ResetChange,
        ];
        assert!(as_hub(PORTSC_CHANGES).changes().eq(all));
    }
}
