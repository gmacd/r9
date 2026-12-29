//! What a hub says of itself and of its ports.

use crate::descriptor::{Descriptor, kind};
use crate::{Error, Result, word};

/// The bytes before the list of ports whose devices can't be removed.
const FIXED_LEN: usize = 7;

/// How a hub switches the power of its ports.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PowerSwitching {
    Together,
    EachPort,
    None,
}

/// What a hub is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HubDescriptor {
    /// The number of ports, at least 1.  They count from 1.
    pub ports: u8,
    pub power_switching: PowerSwitching,
    /// Whether it is one device with what is plugged into it for good.
    pub is_compound: bool,
    /// The gap that its translator needs between transactions, in bit times of full speed.
    pub think_time: u8,
    /// How long a port takes from being switched on to having good power.
    pub power_good_ms: u16,
    /// The most that the hub itself takes from the bus.
    pub current_ma: u8,
    fixed: [u8; 32],
}

impl HubDescriptor {
    /// Read a hub's descriptor.  The mask at its end, which has no use, may be missing.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let bytes = Descriptor::expect(bytes, kind::HUB, FIXED_LEN)?.bytes;
        let ports = bytes[2];
        if ports == 0 {
            return Err(Error::BadValue);
        }
        let list = bytes[FIXED_LEN..].get(..usize::from(ports) / 8 + 1).ok_or(Error::BadLength)?;
        let mut fixed = [0; 32];
        fixed[..list.len()].copy_from_slice(list);
        let characteristics = word(bytes, 3)?;
        Ok(Self {
            ports,
            power_switching: match characteristics & 3 {
                0 => PowerSwitching::Together,
                1 => PowerSwitching::EachPort,
                _ => PowerSwitching::None,
            },
            is_compound: characteristics & 1 << 2 != 0,
            think_time: 8 * ((characteristics >> 5 & 3) as u8 + 1),
            power_good_ms: 2 * u16::from(bytes[5]),
            current_ma: bytes[6],
            fixed,
        })
    }

    /// Whether what is in `port` can be taken out.
    pub fn is_removable(&self, port: u8) -> bool {
        self.fixed[usize::from(port / 8)] & 1 << (port % 8) == 0
    }
}

/// The state of a hub, and what of it has changed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HubStatus {
    pub is_local_power_lost: bool,
    pub is_over_current: bool,
    pub local_power_changed: bool,
    pub over_current_changed: bool,
}

impl HubStatus {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        let (state, change) = (word(bytes, 0)?, word(bytes, 2)?);
        Ok(Self {
            is_local_power_lost: state & 1 != 0,
            is_over_current: state & 2 != 0,
            local_power_changed: change & 1 != 0,
            over_current_changed: change & 2 != 0,
        })
    }
}

/// What a host sets or clears of a port.  Those that end in `Change` it clears, to say
/// that it has seen the change.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PortFeature {
    /// Only to clear: a reset is what enables a port.
    Enable = 1,
    Suspend = 2,
    /// Only to set.
    Reset = 4,
    Power = 8,
    ConnectionChange = 16,
    EnableChange = 17,
    SuspendChange = 18,
    OverCurrentChange = 19,
    ResetChange = 20,
}

/// The changes of a port in the order of their bits.
const PORT_CHANGES: [PortFeature; 5] = [
    PortFeature::ConnectionChange,
    PortFeature::EnableChange,
    PortFeature::SuspendChange,
    PortFeature::OverCurrentChange,
    PortFeature::ResetChange,
];

/// How fast a USB 2 device is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Speed {
    Low,
    Full,
    High,
}

/// The state of a port, and what of it has changed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PortStatus {
    state: u16,
    change: u16,
}

impl PortStatus {
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        Ok(Self { state: word(bytes, 0)?, change: word(bytes, 2)? })
    }

    fn has(self, bit: u32) -> bool {
        self.state & 1 << bit != 0
    }

    pub fn is_connected(self) -> bool {
        self.has(0)
    }

    pub fn is_enabled(self) -> bool {
        self.has(1)
    }

    pub fn is_suspended(self) -> bool {
        self.has(2)
    }

    pub fn is_over_current(self) -> bool {
        self.has(3)
    }

    pub fn is_in_reset(self) -> bool {
        self.has(4)
    }

    /// Some hubs never set the bit for it, but a port with a connection has power.
    pub fn is_powered(self) -> bool {
        self.has(8) || self.is_connected()
    }

    /// The speed of the device, known once the port is enabled.
    pub fn speed(self) -> Option<Speed> {
        if !self.is_enabled() {
            None
        } else if self.has(9) {
            Some(Speed::Low)
        } else if self.has(10) {
            Some(Speed::High)
        } else {
            Some(Speed::Full)
        }
    }

    /// What has changed, each as the feature to clear.
    pub fn changes(self) -> impl Iterator<Item = PortFeature> {
        (0..).zip(PORT_CHANGES).filter(move |(bit, _)| self.change & 1 << bit != 0).map(|(_, c)| c)
    }
}

/// What a hub of so many `ports` says has changed, from its status change endpoint: 0 is
/// the hub, and any other number a port.
pub fn changes(bytes: &[u8], ports: u8) -> impl Iterator<Item = u8> {
    (0..=ports).filter(move |&number| {
        bytes.get(usize::from(number / 8)).is_some_and(|byte| byte & 1 << (number % 8) != 0)
    })
}
