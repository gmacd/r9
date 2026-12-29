//! What the driver does with devices behind hubs.  The model checks the routes, the translators
//! and that hubs are known as such.

use std::vec::Vec;

use super::devices::{
    FULL, HIGH, LOW, Machine, again, as_other, ask, at_root, at_switch, count_up, every, get, keys,
    open, read, use_device,
};
use super::model::{Gadget, Report, Slot, SlotState, Stage};
use super::*;
use crate::chan::ERR_INUSE;
use crate::dev::ERR_BADARG;
use crate::proc::kill_for_test;
use crate::usb::xhci::device::Gone;
use crate::usb::{
    Bus as _, Data, ERR_BADREQUEST, ERR_DETACHED, ERR_NO_ANSWER, ERR_PORT, ERR_STALLED, ERR_TIERS,
    HubInfo, Pipe, Socket,
};
use usb::{PortFeature, PortStatus, Setup, Speed};

const NOTHING: Data<'_> = Data::ToDevice(&[]);

fn info(ports: u8) -> HubInfo {
    HubInfo { ports, think_time: 24, has_many_translators: false }
}

fn send(driver: &Driver, number: u32, setup: Setup) -> crate::Result<()> {
    driver.control(number, setup, NOTHING).map(|_| ())
}

/// The status of a port, whose reset is waited for and whose changes are cleared.
fn look(driver: &Driver, socket: Socket) -> crate::Result<PortStatus> {
    let Socket { hub, port } = socket;
    let status = || {
        let answer = if hub == 0 {
            driver.port_status(port)?.to_vec()
        } else {
            ask(driver, hub, Setup::port_status(port))?
        };
        Ok::<_, &str>(PortStatus::parse(&answer).unwrap())
    };
    let mut now = status()?;
    while now.is_in_reset() {
        now = status()?;
    }
    for change in now.changes() {
        if hub == 0 {
            driver.clear_port_feature(port, change as u16)?;
        } else {
            send(driver, hub, Setup::clear_port_feature(port, change))?;
        }
    }
    Ok(now)
}

fn reset(driver: &Driver, socket: Socket) -> crate::Result<()> {
    let Socket { hub, port } = socket;
    if hub == 0 {
        driver.set_port_feature(port, PortFeature::Reset as u16)
    } else {
        send(driver, hub, Setup::set_port_feature(port, PortFeature::Reset))
    }
}

/// Add the device at `socket`, as a program does.
fn attach(driver: &Driver, socket: Socket) -> crate::Result<u32> {
    look(driver, socket)?;
    reset(driver, socket)?;
    driver.attach(socket, look(driver, socket)?.speed().ok_or(ERR_PORT)?)
}

/// Set the hub `number` up, with a translator for each port if that `has_many`.
fn set_up(driver: &Driver, number: u32, ports: u8, has_many: bool) -> crate::Result<()> {
    send(driver, number, Setup::set_configuration(1))?;
    if has_many {
        send(driver, number, Setup::set_interface(0, 1))?;
    }
    driver.set_hub(number, HubInfo { has_many_translators: has_many, ..info(ports) })?;
    (1..=ports).try_for_each(|port| {
        send(driver, number, Setup::set_port_feature(port, PortFeature::Power))
    })
}

/// Plug a hub with 4 ports in at a root port and route, and set it up at `socket`.
fn add_hub(machine: &Machine, route: u32, speed: u32, socket: Socket, has_many: bool) -> u32 {
    let hub = Gadget::new_hub(speed, 4);
    if route == 0 {
        machine.device.plug(socket.port.into(), hub);
    } else {
        machine.device.plug_at(1, route, hub);
    }
    let number = machine.run(|driver| attach(driver, socket)).unwrap();
    machine.run(|driver| set_up(driver, number, 4, has_many)).unwrap();
    number
}

/// A machine with a hub at port 1.
fn with_hub(speed: u32) -> (Machine, u32) {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    let hub = add_hub(&machine, 0, speed, at_root(1), false);
    (machine, hub)
}

fn device(speed: u32) -> Gadget {
    Gadget::new(speed, if speed == HIGH { 64 } else { 8 })
}

fn add(machine: &Machine, route: u32, speed: u32, socket: Socket) -> u32 {
    machine.device.plug_at(1, route, device(speed));
    machine.run(|driver| attach(driver, socket)).unwrap()
}

/// Devices of every speed behind hubs of every speed, with one translator or many, and with
/// contexts of both sizes, move data both ways.
#[test]
fn a_device_behind_a_hub_works() {
    for context in [0, 1 << 2] {
        for (hub_speed, has_many) in [(FULL, false), (HIGH, false), (HIGH, true)] {
            for speed in
                [LOW, FULL, HIGH].into_iter().filter(|speed| (*speed, hub_speed) != (HIGH, FULL))
            {
                let machine = Machine::new(|inner| {
                    inner.portsc[0] = 0x2a0;
                    inner.cparams1 = inner.cparams1 & !4 | context;
                });
                let hub = add_hub(&machine, 0, hub_speed, at_root(1), has_many);
                let number = add(&machine, 3, speed, Socket { hub, port: 3 });
                assert_eq!(machine.get(number, 200), Ok(count_up(200)));
                assert_eq!(machine.put(number, &count_up(100)), Ok(100));
                machine.open(number, keys(), 8).unwrap();
                machine.device.with_gadget_at(1, 3, |gadget| {
                    gadget.reports.push_back(Report::Packet(b"key".to_vec()));
                });
                assert_eq!(machine.read(number, keys()), Ok(b"key".to_vec()));
                let found = machine.driver.find(number).unwrap();
                assert_eq!(found.socket, Socket { hub, port: 3 });
                machine.finish();
            }
        }
    }
}

/// Five hubs behind one another, the first of them fast, with a mouse behind the last and one
/// beside each.  A sixth hub is refused.  All goes with the first hub.
#[test]
fn hubs_are_five_deep() {
    for fast in 0..=5 {
        let machine = Machine::new(|inner| {
            (inner.portsc[0], inner.params1) = (0x2a0, inner.params1 & !0xff | 16);
        });
        let (mut socket, mut route) = (at_root(1), 0);
        let mut mice = Vec::new();
        for n in 0..5 {
            let speed = if n < fast { HIGH } else { FULL };
            let hub = add_hub(&machine, route, speed, socket, n % 2 == 1 && n < fast);
            mice.push(add(&machine, route | 4 << (4 * n), LOW, Socket { hub, port: 4 }));
            (socket, route) = (Socket { hub, port: 2 }, route | 2 << (4 * n));
        }
        machine.device.plug_at(1, route, Gadget::new_hub(FULL, 4));
        let sixth = machine.run(|driver| attach(driver, socket)).unwrap();
        let result = machine.run(|driver| driver.set_hub(sixth, info(4)));
        assert_eq!(result, Err(ERR_TIERS));
        for mouse in &mice {
            assert_eq!(machine.get(*mouse, 9), Ok(count_up(9)));
        }
        assert_eq!(machine.driver.usage().devices, 11);
        machine.device.unplug(1, true);
        machine.run(|driver| look(driver, at_root(1))).unwrap();
        assert_eq!(machine.run(|driver| driver.let_go(Gone::New)), 0);
        assert_eq!(machine.driver.usage().devices, 0);
        machine.finish();
    }
}

/// A port of a hub has no more than 15 in a route.
#[test]
fn a_hub_may_have_many_ports() {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    machine.device.plug(1, Gadget::new_hub(HIGH, 15));
    let hub = machine.run(|driver| attach(driver, at_root(1))).unwrap();
    machine.run(|driver| set_up(driver, hub, 15, true)).unwrap();
    let numbers = [1, 8, 15].map(|port| add(&machine, port.into(), LOW, Socket { hub, port }));
    for number in numbers {
        assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    }
    let result = machine.run(|driver| driver.attach(Socket { hub, port: 16 }, Speed::Low));
    assert_eq!(result, Err(ERR_PORT));
    machine.finish();
}

/// Only one device on the whole bus answers without an address, which the model checks: a reset
/// anywhere turns off a port that was reset before it and got none.
#[test]
fn a_reset_turns_off_who_has_no_address_at_any_hub() {
    let (machine, hub) = with_hub(HIGH);
    let second = add_hub(&machine, 4, FULL, Socket { hub, port: 4 }, false);
    machine.device.plug(2, device(FULL));
    machine.device.plug_at(1, 1, device(FULL));
    machine.device.plug_at(1, 2, device(FULL));
    machine.device.plug_at(1, 0x14, device(FULL));
    let sockets = [
        at_root(2),
        Socket { hub, port: 1 },
        Socket { hub, port: 2 },
        Socket { hub: second, port: 1 },
    ];
    for first in sockets {
        for next in sockets.into_iter().filter(|next| *next != first) {
            for socket in [first, next] {
                machine.run(|driver| look(driver, socket)).unwrap();
                machine.run(|driver| reset(driver, socket)).unwrap();
                machine.run(|driver| look(driver, socket)).unwrap();
            }
            let late = machine.run(|driver| driver.attach(first, Speed::Full));
            assert_eq!(late, Err(ERR_PORT), "{first:?} {next:?}");
            let number = machine.run(|driver| attach(driver, next)).unwrap();
            assert_eq!(machine.get(number, 9), Ok(count_up(9)));
            let again = machine.run(|driver| driver.attach(next, Speed::Full));
            assert_eq!(again, Err(ERR_INUSE));
            assert_eq!(machine.get(number, 9), Ok(count_up(9)));
            machine.run(|driver| driver.detach(number)).unwrap();
        }
    }
    assert_eq!(machine.driver.usage().devices, 2);
    machine.finish();
}

/// What a program may not do with a hub.
#[test]
fn hubs_are_used_in_their_order() {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    machine.device.plug(1, Gadget::new_hub(HIGH, 4));
    let hub = machine.run(|driver| attach(driver, at_root(1))).unwrap();
    let socket = Socket { hub, port: 1 };
    assert_eq!(machine.run(|driver| reset(driver, socket)), Err(ERR_BADREQUEST));
    let early = machine.run(|driver| driver.attach(socket, Speed::Full));
    assert_eq!(early, Err(ERR_BADREQUEST));
    assert_eq!(machine.run(|driver| driver.set_hub(hub, info(0))), Err(ERR_BADARG));
    machine.run(|driver| set_up(driver, hub, 4, false)).unwrap();
    for port in [0, 5, 255] {
        let result = machine.run(|driver| reset(driver, Socket { hub, port }));
        assert_eq!(result, Err(ERR_PORT), "{port}");
    }
    let unready = machine.run(|driver| driver.attach(socket, Speed::Full));
    assert_eq!(unready, Err(ERR_PORT));
    let wide = Setup { index: 0x101, ..Setup::set_port_feature(1, PortFeature::Reset) };
    assert_eq!(machine.run(|driver| send(driver, hub, wide)), Err(ERR_BADREQUEST));
    let number = add(&machine, 1, LOW, socket);
    assert_eq!(machine.run(|driver| driver.set_hub(hub, info(4))), Err(ERR_INUSE));
    assert_eq!(machine.run(|driver| driver.set_hub(number, info(4))), Err(ERR_BADARG));
    let nobody = Socket { hub: 9999, port: 1 };
    assert_eq!(machine.run(|driver| driver.attach(nobody, Speed::Low)), Err(ERR_DETACHED));
    machine.finish();
}

/// Whatever a program has a hub do that turns a port off, or reads that says so, ends the device
/// there and no other.
#[test]
fn a_device_goes_with_its_port() {
    let feature = |feature| Setup::clear_port_feature(1, feature);
    for (nth, setup) in [
        feature(PortFeature::Enable),
        feature(PortFeature::Power),
        Setup::set_port_feature(1, PortFeature::Reset),
        Setup::port_status(1),
        Setup::port_status(1),
    ]
    .into_iter()
    .enumerate()
    {
        let (machine, hub) = with_hub(HIGH);
        let first = add(&machine, 1, LOW, Socket { hub, port: 1 });
        let second = add(&machine, 2, LOW, Socket { hub, port: 2 });
        if nth >= 3 {
            machine.run(|driver| ask(driver, hub, setup)).unwrap();
            assert!(machine.driver.find(first).is_some(), "it was lost for nothing");
            machine.device.unplug_at(1, 1, true);
            if nth == 4 {
                machine.device.plug_at(1, 1, device(LOW));
            }
            machine.run(|driver| ask(driver, hub, setup)).unwrap();
        } else {
            machine.run(|driver| send(driver, hub, setup)).unwrap();
        }
        assert_eq!(machine.driver.find(first), None, "{setup:?}");
        assert_eq!(machine.driver.usage().devices, 2, "it wasn't let go");
        assert_eq!(machine.get(second, 9), Ok(count_up(9)));
        let start = send;
        machine.run(|driver| start(driver, hub, Setup::set_configuration(1))).unwrap();
        assert_eq!(machine.driver.find(second), None);
        machine.finish();
    }
}

/// A slow device behind a fast hub fails, and the one beside it works, as the translator is told
/// to forget the transfer.  A refusal keeps no translator busy.
#[test]
fn a_translator_forgets_what_failed() {
    for has_many in [false, true] {
        let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
        let hub = add_hub(&machine, 0, HIGH, at_root(1), has_many);
        let second = add_hub(&machine, 4, FULL, Socket { hub, port: 4 }, false);
        let first = add(&machine, 0x14, LOW, Socket { hub: second, port: 1 });
        let other = add(&machine, 0x24, FULL, Socket { hub: second, port: 2 });
        let cleared = || machine.device.with_gadget(1, |gadget| gadget.hub_mut().cleared);
        let mut before = cleared();
        for (fails, is_silent) in
            [(Some((Stage::Data, 4)), false), (Some((Stage::Setup, 36)), false), (None, true)]
        {
            machine.device.with_gadget_at(1, 0x14, |gadget| {
                (gadget.fails, gadget.is_silent) = (fails, is_silent);
            });
            assert_eq!(machine.get(first, 9), Err(ERR_NO_ANSWER));
            assert_eq!(machine.get(other, 9), Ok(count_up(9)));
            assert_eq!(cleared(), before + 1);
            before += 1;
        }
        machine.device.with_gadget_at(1, 0x14, |gadget| {
            (gadget.fails, gadget.is_silent) = (Some((Stage::Data, 6)), false);
        });
        assert_eq!(machine.get(first, 9), Err(ERR_STALLED));
        assert_eq!(cleared(), before);

        machine.device.with_gadget_at(1, 0x24, |gadget| gadget.is_silent = true);
        machine.device.with_gadget_at(1, 0x14, |gadget| gadget.fails = None);
        let result = machine.run(|driver| attach(driver, Socket { hub: second, port: 2 }));
        assert_eq!(result, Err(ERR_NO_ANSWER));
        assert_eq!(machine.get(first, 9), Ok(count_up(9)));
        machine.finish();
    }
}

/// All that a program does with a hub at port 1 that has a keyboard at its port 2, up to the
/// first error.
fn session(driver: &Driver) -> crate::Result<()> {
    let hub = attach(driver, at_root(1))?;
    let result = use_hub(driver, hub);
    if driver.endpoint(hub, keys()).is_some_and(|end| end.is_open) {
        driver.close(hub, keys());
    }
    result
}

fn use_hub(driver: &Driver, hub: u32) -> crate::Result<()> {
    set_up(driver, hub, 4, true)?;
    open(driver, hub, keys(), 1)?;
    driver.set_limit(hub, keys(), 50)?;
    assert_eq!(read(driver, hub, keys())?[0] & !0x1e, 0);
    let number = attach(driver, Socket { hub, port: 2 })?;
    let result = use_device(driver, number);
    for index in 1..=31 {
        let pipe = Pipe::of_index(index).unwrap();
        if driver.endpoint(number, pipe).is_some_and(|end| end.is_open) {
            driver.close(number, pipe);
        }
    }
    result
}

/// A fast hub with a keyboard at its port 2.
fn hub_with_keyboard() -> Gadget {
    let mut hub = Gadget::new_hub(HIGH, 4);
    hub.hub_mut().ports[1].gadget = Some(Box::new(super::devices::keyboard()));
    hub
}

fn with_session() -> Machine {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    machine.device.plug(1, hub_with_keyboard());
    machine
}

#[test]
fn a_session_works() {
    let machine = with_session();
    assert_eq!(machine.run(session), Ok(()));
    machine.finish();
}

/// The hub, or the keyboard behind it, is unplugged at each access in turn.  Nothing is left of
/// either, and both work when they are back.  For a keyboard whose transfers just stay, a program
/// would have to read the hub's changes, which this one doesn't.
#[test]
fn a_hub_may_go_at_any_time() {
    for (route, tells) in [(0, true), (0, false), (2, true)] {
        for at in (1..).step_by(every(397)) {
            let machine = with_session();
            let at = machine.device.inner().accesses + at;
            machine.device.inner().bus.unplugs_at = Some((at, 1, route, tells));
            let result = machine.run(session);
            let is_over = machine.device.inner().bus.unplugs_at.take().is_some();
            machine.device.unplug(1, tells);
            machine.device.plug(1, hub_with_keyboard());
            assert_eq!(machine.run(session), Ok(()), "{route} {tells} {at}: {result:?}");
            machine.finish();
            if is_over {
                assert_eq!(result, Ok(()));
                break;
            }
        }
    }
}

/// Each command fails, whether or not it did what it is for.
#[test]
fn a_command_may_fail_with_a_hub() {
    for kind in (9..=16).step_by(every(3)) {
        for code in [19, 4, 17].into_iter().step_by(every(3)) {
            for is_done in [false, true] {
                for nth in 0..if cfg!(miri) { 1 } else { 9 } {
                    let machine = with_session();
                    let refusals = core::iter::repeat_n((kind, 1, true), nth);
                    let refusals = refusals.chain([(kind, code, is_done)]).collect();
                    machine.device.inner().bus.refusals = refusals;
                    let _ = machine.run(session);
                    machine.device.inner().bus.refusals.clear();
                    machine.device.unplug(1, true);
                    machine.device.plug(1, hub_with_keyboard());
                    let result = machine.run(session);
                    assert_eq!(result, Ok(()), "{kind} {code} {is_done} {nth}");
                    let remains = machine.run(|driver| driver.settle());
                    assert_eq!(remains.kept_devices, 0);
                }
            }
        }
    }
}

/// Each command of a session hangs in turn, and is aborted.
#[test]
fn a_command_may_hang_with_a_hub() {
    for nth in (1..).step_by(every(13)) {
        let machine = with_session();
        let at = machine.device.inner().commands + nth;
        machine.device.inner().hangs_on = Some(at);
        machine.device.inner().bus.has_refused = true;
        let result = machine.run(session);
        let is_over = machine.device.inner().aborts == 0;
        machine.device.inner().hangs_on = None;
        machine.device.unplug(1, true);
        machine.device.plug(1, hub_with_keyboard());
        assert_eq!(machine.run(session), Ok(()), "{nth}: {result:?}");
        assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 0);
        if is_over {
            assert!(nth > 25, "{nth}");
            break;
        }
    }
}

/// The controller dies at each access in turn, with a hub and what is behind it.  If that is
/// found only as the devices are let go, those left go the next time.
#[test]
fn a_controller_may_die_with_a_hub() {
    for stays_on in [false, true] {
        for at in (1..).step_by(7 * every(199)) {
            let machine = with_session();
            machine.device.inner().stays_on = stays_on;
            let at = machine.device.inner().accesses + at;
            machine.device.inner().dies_at = Some((at, Death::MemoryError));
            let driver = Arc::clone(&machine.driver);
            let _ = machine.run_with(move |_| driver.look_late(), session);
            if !machine.device.inner().is_dead() {
                break;
            }
            let kept = machine.run(|driver| driver.settle()).kept_devices;
            if machine.driver.failure().is_some() && stays_on {
                let has_memory = |slot: &&Slot| slot.state >= SlotState::Default;
                let held = machine.device.inner().bus.slots.iter().filter(has_memory).count();
                assert!(kept >= held, "{at}: memory in use was given back");
                machine.run(|driver| driver.confirm_cut_off());
            }
            machine.run(|driver| driver.settle());
            if machine.driver.failure().is_some() {
                let usage = machine.driver.usage();
                assert_eq!((usage.devices, usage.open_endpoints), (0, 0), "{at}");
            }
        }
    }
}

/// The process is killed each time it sleeps.  What it began is finished or given back.
#[test]
fn a_process_may_die_with_a_hub() {
    for at in (0..).step_by(every(17)) {
        let machine = with_session();
        at_switch(at, || kill_for_test(A));
        let result = machine.run(session);
        let is_over = AT_SWITCH.take().is_some();
        again();
        machine.finish();
        if is_over {
            assert_eq!(result, Ok(()));
            break;
        }
    }
}

/// The driver gives up a device behind a hub, and turns its port off.  A hub that doesn't do
/// that, or doesn't answer, is given up too, and the reader of the root hub is told.
#[test]
fn a_hub_that_keeps_a_port_on_is_given_up() {
    for (keeps_on, is_silent) in [(false, false), (true, false), (false, true)] {
        let (machine, hub) = with_hub(HIGH);
        let second = add_hub(&machine, 4, HIGH, Socket { hub, port: 4 }, false);
        let number = add(&machine, 0x14, LOW, Socket { hub: second, port: 1 });
        machine.open(number, keys(), 8).unwrap();
        machine.device.with_gadget_at(1, 4, |gadget| {
            gadget.is_silent = is_silent;
            gadget.hub_mut().keeps_ports_on = keeps_on;
        });
        machine.device.inner().bus.refusals = std::vec![(15, 17, false)];
        machine.run(|driver| driver.close(number, keys()));
        assert_eq!(machine.driver.find(number), None);
        assert_eq!(machine.driver.find(second).is_none(), keeps_on || is_silent);
        assert!(machine.driver.find(hub).is_some());
        let status = |route, port: usize| {
            machine
                .device
                .with_gadget_at(1, route, |gadget| gadget.hub_mut().ports[port - 1].status & 2 != 0)
        };
        assert_eq!(status(0, 4), !(keeps_on || is_silent));
        assert_eq!(status(4, 1), keeps_on || is_silent);

        machine.device.with_gadget(1, |gadget| gadget.hub_mut().keeps_ports_on = true);
        if machine.driver.find(second).is_some() {
            machine.run(|driver| driver.detach(second)).unwrap();
        } else {
            let result = machine.run(|driver| {
                reset(driver, Socket { hub, port: 4 })?;
                reset(driver, at_root(1))
            });
            assert_eq!(result, Ok(()));
        }
        assert_eq!(machine.driver.find(hub), None);
        machine.finish();
    }
}

/// A silent hub at the root is given up for a device behind it, and the reader of the root hub
/// is told so.
#[test]
fn the_reader_of_the_root_hub_is_told_of_a_hub_given_up() {
    let (machine, hub) = with_hub(HIGH);
    let number = add(&machine, 1, LOW, Socket { hub, port: 1 });
    machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    machine.driver.set_limit(hub, Pipe::CONTROL, 100).unwrap();
    machine.run(|driver| driver.detach(number)).unwrap();
    assert_eq!(machine.driver.usage().devices, 0);
    let status = PortStatus::parse(&machine.driver.port_status(1).unwrap()).unwrap();
    assert!(status.is_connected() && status.changes().any(|c| c == PortFeature::EnableChange));
    machine.finish();
}

/// A process reads the keyboard behind a hub while another unplugs, detaches or resets the hub.
/// The read ends at once, and nothing is left of either.
#[test]
fn a_hub_that_goes_ends_the_reads_behind_it() {
    for way in 0..4 {
        let (machine, hub) = with_hub(HIGH);
        let number = add(&machine, 1, LOW, Socket { hub, port: 1 });
        machine.open(number, keys(), 8).unwrap();
        let b = kproc("b", |_| {}, 0);
        let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
        let start = NOW_MS.get();
        let more = move |now: u64| {
            if now != start + 200 {
                return;
            }
            let other = |op: &dyn Fn() -> crate::Result<()>| {
                assert_eq!(as_other(b, || during(&device, &driver, |_| {}, op)), Ok(()));
            };
            match way {
                0 => _ = device.unplug(1, true),
                1 => other(&|| driver.detach(hub)),
                2 => other(&|| driver.set_port_feature(1, PortFeature::Reset as u16)),
                _ => other(&|| driver.detach(number)),
            }
        };
        let result = machine.run_with(more, |driver| read(driver, number, keys()));
        assert_eq!((result, NOW_MS.get() < start + 300), (Err(ERR_DETACHED), true), "{way}");
        machine.run(|driver| driver.let_go(Gone::New));
        assert_eq!(machine.driver.usage().devices, usize::from(way == 3));
        machine.finish();
    }
}

/// A process waits for a device that doesn't answer while another lets the device go, or the
/// hub that it is at.  The hub stays until the device is let go, and the translator is free for
/// the device beside it.
#[test]
fn a_device_or_hub_may_go_during_a_request() {
    for goes_with_hub in [false, true] {
        let (machine, hub) = with_hub(HIGH);
        let second = add_hub(&machine, 4, FULL, Socket { hub, port: 4 }, false);
        let number = add(&machine, 0x14, LOW, Socket { hub: second, port: 1 });
        let beside = add(&machine, 1, LOW, Socket { hub, port: 1 });
        machine.device.with_gadget_at(1, 0x14, |gadget| gadget.is_silent = true);
        let b = kproc("b", |_| {}, 0);
        let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
        let start = NOW_MS.get();
        let more = move |now: u64| {
            if now == start + 200 {
                let gone = if goes_with_hub { second } else { number };
                let detach = || during(&device, &driver, |_| {}, || driver.detach(gone));
                assert_eq!(as_other(b, detach), Ok(()));
                assert_eq!(driver.usage().devices, 4, "one was let go too early");
            }
        };
        let result = machine.run_with(more, |driver| ask(driver, number, get(8)));
        assert_eq!((result, NOW_MS.get() < start + 250), (Err(ERR_DETACHED), true));
        assert_eq!(machine.driver.usage().devices, if goes_with_hub { 2 } else { 3 });
        assert_eq!(machine.get(beside, 9), Ok(count_up(9)));
        machine.finish();
    }
}

/// A hub that has an endpoint made anew stays a hub for the controller, which the model checks.
#[test]
fn a_hub_stays_one() {
    let (machine, hub) = with_hub(HIGH);
    for _ in 0..2 {
        machine.open(hub, keys(), 1).unwrap();
        machine.run(|driver| driver.close(hub, keys()));
    }
    let number = add(&machine, 1, LOW, Socket { hub, port: 1 });
    assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    machine.finish();
}

/// While a device behind one hub is being added, another process does something else at each
/// moment that the first sleeps: it adds a device at the root, or behind the other hub, or lets
/// a hub go.  The model sees that no two devices have no address.
#[test]
fn two_processes_add_devices() {
    for way in 0..4 {
        for after in (0..).step_by(every(5)) {
            let (machine, hub) = with_hub(HIGH);
            machine.device.plug(2, Gadget::new_hub(HIGH, 4));
            let second = machine.run(|driver| attach(driver, at_root(2))).unwrap();
            machine.run(|driver| set_up(driver, second, 4, false)).unwrap();
            machine.device.plug_at(1, 1, device(LOW));
            machine.device.plug_at(2, 1, device(FULL));
            machine.device.plug_at(2, 2, device(FULL));
            let b = kproc("b", |_| {}, 0);
            let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
            let has_run = Rc::new(Cell::new(false));
            let its_run = Rc::clone(&has_run);
            at_switch(after, move || {
                if driver.fresh.is_held() || driver.turn.is_held() || is_gate_held(&driver) {
                    return;
                }
                its_run.set(true);
                let op = || match way {
                    0 => attach(&driver, Socket { hub: second, port: 1 }).map(|_| ()),
                    1 => attach(&driver, Socket { hub, port: 1 }).map(|_| ()),
                    2 => driver.detach(hub),
                    _ => driver.detach(second),
                };
                let result = as_other(b, || during(&device, &driver, |_| {}, op));
                assert!(result.is_ok() || way == 1, "{way}: {result:?}");
                set_running(A);
            });
            let result = machine.run(|driver| attach(driver, Socket { hub, port: 1 }));
            let is_over = AT_SWITCH.take().is_some();
            if let Ok(number) = result
                && machine.driver.find(number).is_some()
            {
                assert_eq!(machine.get(number, 9), Ok(count_up(9)));
            }
            assert!(result.is_ok() || has_run.get(), "{result:?}");
            machine.finish();
            if is_over {
                break;
            }
        }
    }
}

fn is_gate_held(driver: &Driver) -> bool {
    driver.gates.iter().any(|gate| gate.is_held())
}

/// A process is killed while it waits for a hub that another uses.  What it asked for is done all
/// the same, as a note must not fail it either.
#[test]
fn a_note_fails_no_request_to_a_hub() {
    let (machine, hub) = with_hub(HIGH);
    let socket = Socket { hub, port: 1 };
    let old = add(&machine, 1, LOW, socket);
    let n = (0..).find(|n| machine.driver.device(*n).is_some_and(|d| d.number == hub)).unwrap();
    for resets in [false, true] {
        machine.driver.gates[n].hold_for_test();
        let driver = Arc::clone(&machine.driver);
        let end = NOW_MS.get() + 20;
        let more = move |now| {
            if now == end {
                driver.gates[n].release_for_test();
            }
        };
        kill_for_test(A);
        let result = machine.run_with(more, |driver| {
            if resets { reset(driver, socket) } else { look(driver, socket).map(|_| ()) }
        });
        again();
        assert_eq!(result, Ok(()));
        assert_eq!(machine.driver.find(old).is_some(), !resets);
    }
    let number = machine.run(|driver| attach(driver, socket)).unwrap();
    assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    machine.finish();
}

/// The port that was reset last is left alone until its device has an address, whoever wants to
/// reset one at another hub.
#[test]
fn a_reset_waits_for_the_device_before_it() {
    let (machine, hub) = with_hub(HIGH);
    let second = add_hub(&machine, 4, FULL, Socket { hub, port: 4 }, false);
    machine.device.plug(2, device(FULL));
    machine.device.plug_at(1, 1, device(LOW));
    machine.device.plug_at(1, 0x14, device(FULL));
    let b = kproc("b", |_| {}, 0);
    let sockets = [at_root(2), Socket { hub, port: 1 }, Socket { hub: second, port: 1 }];
    for first in sockets {
        for next in sockets.into_iter().filter(|next| *next != first) {
            for is_late in [false, true] {
                machine
                    .run(|driver| look(driver, first).and_then(|_| reset(driver, first)))
                    .unwrap();
                let speed = machine.run(|driver| look(driver, first)).unwrap().speed().unwrap();
                let start = NOW_MS.get();
                let added = Rc::new(Cell::new(None));
                let (its_added, device) = (Rc::clone(&added), Arc::clone(&machine.device));
                let driver = Arc::clone(&machine.driver);
                let more = move |now: u64| {
                    if now == start + 200 && !is_late {
                        let add =
                            || during(&device, &driver, |_| {}, || driver.attach(first, speed));
                        its_added.set(Some(as_other(b, add)));
                    }
                };
                let result = machine.run_with(more, |driver| attach(driver, next));
                let took = NOW_MS.get() - start;
                let number = result.unwrap();
                if is_late {
                    assert!((1000..1200).contains(&took), "{first:?} {next:?}: {took}");
                    let late = machine.run(|driver| driver.attach(first, speed));
                    assert_eq!(late, Err(ERR_PORT));
                } else {
                    assert!((200..400).contains(&took), "{first:?} {next:?}: {took}");
                    let added = added.get().unwrap().unwrap();
                    assert_eq!(machine.get(added, 9), Ok(count_up(9)));
                    machine.run(|driver| driver.detach(added)).unwrap();
                }
                assert_eq!(machine.get(number, 9), Ok(count_up(9)));
                machine.run(|driver| driver.detach(number)).unwrap();
            }
        }
    }
    machine.finish();
}

/// A reset waits no longer for a device whose port was turned off, which has gone, or whose
/// program goes on to the next port of its hub.
#[test]
fn a_reset_waits_for_nobody_who_is_gone() {
    for way in 0..6 {
        let (machine, hub) = with_hub(HIGH);
        machine.device.plug(2, device(FULL));
        machine.device.plug_at(1, 1, device(LOW));
        machine.device.plug_at(1, 2, device(LOW));
        let behind = |port| Socket { hub, port };
        let (first, next) = match way {
            0 | 1 => (at_root(2), behind(1)),
            2..=4 => (behind(1), at_root(2)),
            _ => (behind(1), behind(2)),
        };
        machine.run(|driver| look(driver, next)).unwrap();
        machine.run(|driver| look(driver, first).and_then(|_| reset(driver, first))).unwrap();
        machine.run(|driver| look(driver, first)).unwrap();
        let off = Setup::clear_port_feature(1, PortFeature::Enable);
        match way {
            0 => _ = machine.device.unplug(2, true),
            1 => machine.driver.clear_port_feature(2, PortFeature::Enable as u16).unwrap(),
            2 => machine.run(|driver| send(driver, hub, off)).unwrap(),
            3 => {
                machine.device.unplug_at(1, 1, true);
                machine.run(|driver| look(driver, first)).unwrap();
            }
            4 => machine.run(|driver| driver.detach(hub)).unwrap(),
            _ => {}
        }
        let start = NOW_MS.get();
        machine.run(|driver| reset(driver, next)).unwrap();
        assert!(NOW_MS.get() - start < 100, "{way}: {}", NOW_MS.get() - start);
        machine.run(|driver| look(driver, next)).unwrap();
        machine.finish();
    }
}

/// Without a hub a reset waits for nobody.
#[test]
fn a_root_port_waits_for_no_other() {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    for port in [1, 2] {
        machine.device.plug(port, device(FULL));
        machine.run(|driver| look(driver, at_root(port as u8))).unwrap();
    }
    for port in [1, 2, 1] {
        let start = NOW_MS.get();
        machine.run(|driver| reset(driver, at_root(port))).unwrap();
        assert_eq!(NOW_MS.get() - start, 50, "{port}");
    }
    assert_eq!(machine.device.inner().bus.root_resets, 3);
    machine.finish();
}

/// Hubs that don't answer keep others from resetting a port for a short time only, however many
/// are behind one another.
#[test]
fn a_silent_hub_holds_up_others_for_a_short_time() {
    for depth in 1..=5usize {
        for silent in (1..=depth).map(|first| first..=depth).chain((1..depth).map(|n| n..=n)) {
            let machine = Machine::new(|inner| {
                (inner.portsc[0], inner.params1) = (0x2a0, inner.params1 & !0xff | 16);
            });
            let (mut socket, mut route) = (at_root(1), 0);
            for n in 0..depth {
                let speed = if n == 0 { HIGH } else { FULL };
                let hub = add_hub(&machine, route, speed, socket, false);
                (socket, route) = (Socket { hub, port: 2 }, route | 2 << (4 * n));
            }
            machine.device.plug_at(1, route, device(LOW));
            machine.run(|driver| look(driver, socket)).unwrap();
            for n in silent.clone() {
                let route = route & ((1 << (4 * (n - 1))) - 1);
                machine.device.with_gadget_at(1, route, |gadget| gadget.is_silent = true);
            }
            let held = Rc::new(Cell::new(0));
            let (its_held, driver) = (Rc::clone(&held), Arc::clone(&machine.driver));
            let more = move |_| {
                if driver.fresh.is_held() {
                    its_held.set(its_held.get() + TICK_MS);
                }
            };
            let _ = machine.run_with(more, |driver| reset(driver, socket));
            assert!(held.get() <= 700 * silent.count() as u64, "{depth}: {}", held.get());
            machine.finish();
        }
    }
}

/// A hub says during a reset that nothing is connected.  The device can be added all the same.
#[test]
fn a_port_in_reset_may_hide_its_device() {
    let (machine, hub) = with_hub(HIGH);
    machine.device.with_gadget(1, |gadget| gadget.hub_mut().hides_in_reset = true);
    let number = add(&machine, 1, LOW, Socket { hub, port: 1 });
    assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    machine.finish();
}

/// A hub says that it can't reset a port, and has.  The port is turned off, and the hub stays.
#[test]
fn a_port_is_off_after_a_reset_that_failed() {
    let (machine, hub) = with_hub(HIGH);
    machine.device.plug_at(1, 1, device(LOW));
    machine.run(|driver| look(driver, Socket { hub, port: 1 })).unwrap();
    machine.device.with_gadget(1, |gadget| gadget.hub_mut().denies_resets = true);
    let result = machine.run(|driver| reset(driver, Socket { hub, port: 1 }));
    assert_eq!(result, Err(ERR_STALLED));
    let status = machine.device.with_gadget(1, |gadget| gadget.hub_mut().ports[0].status);
    assert_eq!(status & (1 << 1 | 1 << 4), 0);
    assert!(machine.driver.find(hub).is_some());
    machine.finish();
}

/// A fast device can't be behind a slow hub, whatever the program says, and its port is turned
/// off, also when there is no room for it.
#[test]
fn a_device_that_is_not_added_has_its_port_turned_off() {
    let (machine, hub) = with_hub(FULL);
    let socket = Socket { hub, port: 1 };
    machine.device.plug_at(1, 1, device(FULL));
    machine.run(|driver| look(driver, socket).and_then(|_| reset(driver, socket))).unwrap();
    machine.run(|driver| look(driver, socket)).unwrap();
    assert_eq!(machine.run(|driver| driver.attach(socket, Speed::High)), Err(ERR_PORT));
    let status = machine.device.with_gadget(1, |gadget| gadget.hub_mut().ports[0].status);
    assert_eq!(status & (1 << 1 | 1 << 4), 0);
    let number = machine.run(|driver| attach(driver, socket)).unwrap();
    assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    machine.finish();
}

/// A device is let go while its hub is busy, and meanwhile its port was reset for the next one,
/// which is left alone.
#[test]
fn a_late_turn_off_spares_the_next_device() {
    let (machine, hub) = with_hub(HIGH);
    let socket = Socket { hub, port: 1 };
    let old = add(&machine, 1, LOW, socket);
    let n = (0..).find(|n| machine.driver.device(*n).is_some_and(|d| d.number == hub)).unwrap();
    machine.driver.gates[n].hold_for_test();
    let driver = Arc::clone(&machine.driver);
    let end = NOW_MS.get() + 20;
    let more = move |now| {
        if now == end {
            driver.state.with_leaf(|state| state.lose_devices_behind(hub, Some(1)));
            driver.gates[n].release_for_test();
        }
    };
    machine.run_with(more, |driver| driver.detach(old)).unwrap();
    let status = machine.device.with_gadget(1, |gadget| gadget.hub_mut().ports[0].status);
    assert_ne!(status & 1 << 1, 0, "the port was turned off");
    machine.run(|driver| attach(driver, socket)).unwrap();
    machine.finish();
}

/// The controller doesn't let a device behind a hub go.  Its hub goes all the same, and so does
/// the device in the end.
#[test]
fn a_device_that_is_kept_does_not_keep_its_hub() {
    let (machine, hub) = with_hub(HIGH);
    add(&machine, 1, LOW, Socket { hub, port: 1 });
    machine.device.inner().bus.refusals = std::vec![(10, 19, false)];
    machine.device.unplug(1, true);
    machine.device.plug(1, Gadget::new_hub(HIGH, 4));
    let hub = machine.run(|driver| attach(driver, at_root(1))).unwrap();
    machine.run(|driver| set_up(driver, hub, 4, false)).unwrap();
    assert_eq!(machine.driver.usage().devices, 2);
    let number = add(&machine, 1, LOW, Socket { hub, port: 1 });
    assert_eq!(machine.get(number, 9), Ok(count_up(9)));
    machine.finish();
}

/// The controller doesn't take a device for a hub.  Nothing can be added behind it, and it can be
/// tried again.
#[test]
fn a_hub_that_the_controller_refuses_is_none() {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    machine.device.plug(1, Gadget::new_hub(HIGH, 4));
    let hub = machine.run(|driver| attach(driver, at_root(1))).unwrap();
    machine.device.inner().bus.refusals = std::vec![(12, 17, false)];
    assert!(machine.run(|driver| set_up(driver, hub, 4, false)).is_err());
    let result = machine.run(|driver| reset(driver, Socket { hub, port: 1 }));
    assert_eq!(result, Err(ERR_BADREQUEST));
    machine.run(|driver| set_up(driver, hub, 4, false)).unwrap();
    add(&machine, 1, FULL, Socket { hub, port: 1 });
    machine.finish();
}
