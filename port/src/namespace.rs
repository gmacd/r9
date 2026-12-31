//! The name-space group: the mount table that turns a path into a Chan.
//! A group is shared as an `Arc<Nspace>` the way the descriptor group is:
//! a fork without `RFNAMEG` shares it, with `RFNAMEG` copies the table but
//! shares the Chans in it, and with `RFCNAMEG` starts from [`boot`].  A
//! mount point is a file or directory something is mounted on, and an
//! ordered union of up to [`NUNION`] members, each a Chan with the flags it
//! was bound with.
//!
//! The members are private to the table: [`lookup`] gives out a new Chan
//! for the file it reaches, named with the path it walked, so two opens of
//! a mount point share neither an offset nor a name.
//!
//! The table is under one [`IrqLock`] per group, held only to read or
//! change it: a lookup copies a union's `Arc`s out under the lock and walks
//! with the lock released, because a device walk may sleep.  No `Arc<Chan>`
//! is dropped under the lock, because a close or a release may sleep too: a
//! displaced member is carried out of the hold and dropped after.
//!
//! Each member has a number that says when it was bound, and the names it was bound by, so that [`Nspace::binds`] can say how the name space is made again.

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::chan::{Chan, Members, NAME_LEN, Place};
use crate::dev::{
    self, ERR_BADARG, ERR_BADPATH, ERR_INTERRUPTED, ERR_NOENT, ERR_NOMEM, ERR_NOTDIR, KeptError,
    PATH_MAX,
};
use crate::lock::IrqLock;
use crate::syscall::{MAFTER, MBEFORE, MCREATE, MREPL, OEXCL, OTRUNC};

/// The number of mount points a group holds.
pub const NMOUNT: usize = 32;

/// The most members one union holds.
pub const NUNION: usize = 16;

/// The error string for an unmount of what is not mounted.
pub const ERR_NOTMOUNTED: &str = "not mounted";

/// The error string for making a file where no member of the union mounted
/// there was bound with [`MCREATE`].
pub const ERR_NOCREATE: &str = "mounted directory forbids creation";

/// The error string for removing a file something is mounted on.
pub const ERR_MOUNTPOINT: &str = "is a mount point";

/// One member of a union: the Chan bound, the flags of its bind, and when that was, as a number
/// that later binds have a higher one of.
struct Member {
    chan: Arc<Chan>,
    flags: u64,
    serial: u64,
    names: Names,
}

/// The names that a bind was made with.
#[derive(Clone)]
struct Names {
    /// That of the file bound on.
    old: Arc<PathName>,
    /// That of the union bound, which all members have that came with it.
    union: Option<Arc<PathName>>,
}

impl Names {
    /// The names of a bind of `new` onto `old`, or an error when there is no memory.
    fn of(new: &Chan, old: &Chan) -> crate::Result<Names> {
        let union = new.members().map(|_| PathName::of(new)).transpose()?;
        Ok(Names { old: PathName::of(old)?, union })
    }
}

/// The number that the next member gets.
static NEXT_SERIAL: AtomicU64 = AtomicU64::new(0);

/// The members of a union in order, the empty slots last.
type Union = [Option<Member>; NUNION];

/// The name by which a file was reached.
struct PathName {
    bytes: [u8; NAME_LEN],
    len: usize,
}

impl PathName {
    /// The name of `chan`, or an error when there is no memory.
    fn of(chan: &Chan) -> crate::Result<Arc<PathName>> {
        let name = chan.name();
        let mut bytes = [0; NAME_LEN];
        bytes[..name.len()].copy_from_slice(name);
        Arc::try_new(PathName { bytes, len: name.len() }).map_err(|_| ERR_NOMEM)
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// How a member of a union is put where it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Order {
    /// It takes the place of all that was there.
    Replace,
    Before,
    After,
}

/// One bind of those that make a name space again.
pub struct Bind {
    chan: Arc<Chan>,
    names: Names,
    pub order: Order,
    /// Whether files can be created there.
    pub is_creator: bool,
    serial: u64,
}

impl Bind {
    /// What is bound, or the first of its members to be bound if it is a union.
    pub fn chan(&self) -> &Chan {
        &self.chan
    }

    /// The name of what is bound, if it is a union.
    pub fn union(&self) -> Option<&[u8]> {
        self.names.union.as_deref().map(PathName::as_bytes)
    }

    /// The name of what it is bound on.
    pub fn old(&self) -> &[u8] {
        self.names.old.as_bytes()
    }
}

/// One mount point: the file mounted on, and the union mounted there.
struct Mount {
    place: Place,
    members: Union,
}

impl Mount {
    /// Whether this is the mount point of the file `chan` names.
    fn is_on(&self, chan: &Chan) -> bool {
        self.place.is(chan.place())
    }

    /// Whether nothing is mounted here but, at most, the place itself, once.
    fn is_bare(&self) -> bool {
        let mut members = self.members.iter().flatten();
        members.next().is_none_or(|member| self.is_on(&member.chan)) && members.next().is_none()
    }

    /// The binds that make the union again, in no order.  Members are only added at an end, so
    /// each one was before or after all that came earlier.  The place itself needs no bind when it
    /// was there first and no file can be created in it, as the next one brings it along.  A union
    /// that was bound whole is one bind, if it still [is whole](Mount::is_whole) in `table`.
    fn binds<'a>(&'a self, table: &'a [Option<Mount>]) -> impl Iterator<Item = Bind> + 'a {
        let first = self.members.iter().flatten().map(|member| member.serial).min();
        let is_implied = move |member: &Member| {
            Some(member.serial) == first
                && member.flags & MCREATE == 0
                && self.is_on(&member.chan)
                && !self.is_bare()
        };
        self.members.iter().flatten().enumerate().filter_map(move |(at, member)| {
            let union = member.names.union.as_ref().filter(|union| self.is_whole(union, table));
            let is_creator = match union {
                Some(union) => {
                    if self.came_with(union).any(|other| other.serial < member.serial) {
                        return None;
                    }
                    self.came_with(union).any(|member| member.flags & MCREATE != 0)
                }
                None if is_implied(member) => return None,
                None => member.flags & MCREATE != 0,
            };
            let mut before = self.members[..at].iter().flatten();
            let order = if Some(member.serial) == first {
                Order::Replace
            } else if before.any(|other| other.serial < member.serial) {
                Order::After
            } else {
                Order::Before
            };
            Some(Bind {
                chan: Arc::clone(&member.chan),
                names: Names { old: Arc::clone(&member.names.old), union: union.cloned() },
                order,
                is_creator,
                serial: member.serial,
            })
        })
    }

    /// The members that came with the bind of a union that `union` is the name of, in order.
    fn came_with<'a>(&'a self, union: &'a Arc<PathName>) -> impl Iterator<Item = &'a Member> {
        let is_same = |member: &&Member| {
            member.names.union.as_ref().is_some_and(|other| Arc::ptr_eq(other, union))
        };
        self.members.iter().flatten().filter(is_same)
    }

    /// Whether the members that came with the bind of a union are those that its own mount point
    /// in `table` had then and still has, so that the same bind gives them again.
    fn is_whole(&self, union: &Arc<PathName>, table: &[Option<Mount>]) -> bool {
        let Some(serial) = self.came_with(union).map(|member| member.serial).min() else {
            return false;
        };
        table.iter().flatten().any(|mount| {
            let mut members = mount.members.iter().flatten();
            let mut then = mount.members.iter().flatten().filter(|member| member.serial < serial);
            let mut now = self.came_with(union);
            members.any(|member| member.names.old.as_bytes() == union.as_bytes())
                && now.by_ref().all(|member| {
                    then.next().is_some_and(|then| then.chan.place().is(member.chan.place()))
                })
                && then.next().is_none()
        })
    }
}

/// A name-space group: the mount table behind one lock, shared by
/// reference count as the descriptor group is.
pub struct Nspace {
    mounts: IrqLock<[Option<Mount>; NMOUNT]>,
}

impl Nspace {
    /// A group with no mounts.
    pub const fn new() -> Nspace {
        Nspace { mounts: IrqLock::new("ns", [const { None }; NMOUNT]) }
    }

    /// A group with no mounts to share, or an error when there is no memory.
    /// It is made in the heap, since it is large for a stack.
    #[inline(never)]
    fn shared() -> crate::Result<Arc<Nspace>> {
        let mut new = Arc::try_new_uninit().map_err(|_| ERR_NOMEM)?;
        Arc::get_mut(&mut new).expect("no other has it").write(Nspace::new());
        // SAFETY: the whole group has just been written.
        Ok(unsafe { new.assume_init() })
    }

    /// A copy of the group: a table of its own holding the same Chans.  The
    /// two groups' locks are held nested, and nothing drops under them,
    /// since the new table starts empty.  Fails when there is no memory.
    pub fn copy(&self) -> crate::Result<Arc<Nspace>> {
        let copy = Nspace::shared()?;
        self.mounts.with(|src| {
            copy.mounts.with(|dst| {
                for (from, to) in src.iter().zip(dst.iter_mut()) {
                    *to = from.as_ref().map(|mount| Mount {
                        place: mount.place,
                        members: mount.members.each_ref().map(|slot| {
                            slot.as_ref().map(|member| Member {
                                chan: Arc::clone(&member.chan),
                                flags: member.flags,
                                serial: member.serial,
                                names: member.names.clone(),
                            })
                        }),
                    });
                }
            })
        });
        Ok(copy)
    }

    /// Bind `new` onto the file `old` names.  [`MBEFORE`] and [`MAFTER`]
    /// put it before or after what is mounted there, the first of either
    /// making a union of `old` itself and `new`; without them, which is
    /// [`MREPL`](crate::syscall::MREPL), `new` replaces the whole union.
    /// [`MCREATE`] is kept with the member, and lets [`create`] make files
    /// there.  Both must be files or both directories, and a union needs
    /// directories.
    /// When `new` is a union, its members all go in, in order, and
    /// [`MCREATE`] stays with the first, as in Plan 9.
    /// Fails, with the table as it was, on any other flag, on `MBEFORE`
    /// with `MAFTER`, and when there is no free mount point or too few free
    /// members.  What a replace displaces is dropped after the hold.
    pub fn bind(&self, new: &Arc<Chan>, old: &Arc<Chan>, flags: u64) -> crate::Result<()> {
        if new.qid().is_dir() != old.qid().is_dir() {
            return Err("bind: file and directory mismatch");
        }
        let order = check_flags(old, flags)?;
        let names = Names::of(new, old)?;
        let mut bound = members_of(new, flags, &names);
        let added = bound.iter().flatten().count();
        self.mounts.with(|table| {
            let at = table
                .iter()
                .position(|slot| slot.as_ref().is_some_and(|mount| mount.is_on(old)))
                .or_else(|| table.iter().position(|slot| slot.is_none()))
                .ok_or(ERR_NOMEM)?;
            let held = table[at].as_ref().map_or(1, |mount| mount.members.iter().flatten().count());
            if order != 0 && held + added > NUNION {
                return Err(ERR_NOMEM);
            }
            let serial = NEXT_SERIAL.fetch_add(added as u64 + 1, Ordering::Relaxed);
            for (at, member) in bound.iter_mut().flatten().enumerate() {
                let place = if order == MBEFORE { added - at } else { at + 1 };
                member.serial = serial + place as u64;
            }
            let mount = table[at].get_or_insert_with(|| {
                let mut members = [const { None }; NUNION];
                if order != 0 {
                    members[0] = Some(Member {
                        chan: Arc::clone(old),
                        flags: 0,
                        serial,
                        names: Names { union: None, ..names.clone() },
                    });
                }
                Mount { place: old.place(), members }
            });
            if order == 0 {
                core::mem::swap(&mut bound, &mut mount.members);
                return Ok(());
            }
            let start = if order == MBEFORE {
                mount.members.rotate_right(added);
                0
            } else {
                held
            };
            mount.members[start..start + added].swap_with_slice(&mut bound[..added]);
            Ok(())
        })?;
        drop(bound);
        Ok(())
    }

    /// The binds that make the name space again when they are done in this order, which is that
    /// of the binds that made it.  The table can change as soon as this returns.  What it gives is
    /// dropped with no lock held, as closing a file may sleep.
    pub fn binds(&self) -> crate::Result<Vec<Bind>> {
        let mut binds = Vec::new();
        loop {
            let count = self.mounts.with(|table| {
                let count = table.iter().flatten().map(|mount| mount.binds(table).count()).sum();
                if count <= binds.capacity() {
                    binds.extend(table.iter().flatten().flat_map(|mount| mount.binds(table)));
                }
                count
            });
            if binds.len() == count {
                break;
            }
            binds.try_reserve_exact(count).map_err(|_| ERR_NOMEM)?;
        }
        binds.sort_unstable_by_key(|bind| bind.serial);
        Ok(binds)
    }

    /// Remove what is mounted on the file `old` names: the whole union, or
    /// with `new` the first member that is the file `new` names, and no more
    /// than that one, even when `new` is a union that was bound whole.  A union
    /// left with nothing but the place itself is removed too.  Fails, with
    /// the table as it was, when nothing is mounted on `old` or `new` is not
    /// there.  What is removed is dropped after the hold.
    pub fn unmount(&self, new: Option<&Chan>, old: &Chan) -> crate::Result<()> {
        let (mut member, mut whole) = (None, None);
        self.mounts.with(|table| {
            let slot = table
                .iter_mut()
                .find(|slot| slot.as_ref().is_some_and(|mount| mount.is_on(old)))
                .ok_or(ERR_NOTMOUNTED)?;
            if let (Some(new), Some(mount)) = (new, slot.as_mut()) {
                let at = mount
                    .members
                    .iter()
                    .flatten()
                    .position(|member| member.chan.place().is(new.place()))
                    .ok_or(ERR_NOTMOUNTED)?;
                member = mount.members[at].take();
                mount.members[at..].rotate_left(1);
            }
            if new.is_none() || slot.as_ref().is_some_and(Mount::is_bare) {
                core::mem::swap(slot, &mut whole);
            }
            Ok(())
        })?;
        drop((member, whole));
        Ok(())
    }

    /// The first member of the union mounted on the file `chan` names that was
    /// bound with [`MCREATE`], [`ERR_NOCREATE`] when none was, or `Ok(None)`
    /// when nothing is mounted there.
    fn creator_on(&self, chan: &Chan) -> crate::Result<Option<Arc<Chan>>> {
        self.mounts.with(|table| {
            let Some(mount) = table.iter().flatten().find(|mount| mount.is_on(chan)) else {
                return Ok(None);
            };
            let mut members = mount.members.iter().flatten();
            let creator = members.find(|member| member.flags & MCREATE != 0).ok_or(ERR_NOCREATE)?;
            Ok(Some(Arc::clone(&creator.chan)))
        })
    }

    /// The Chans of the union mounted on the file `chan` names, in order, or
    /// `None` when nothing is mounted there.
    fn union_on(&self, chan: &Chan) -> Option<Members> {
        self.mounts.with(|table| {
            table.iter().flatten().find(|mount| mount.is_on(chan)).map(|mount| {
                mount
                    .members
                    .each_ref()
                    .map(|slot| slot.as_ref().map(|member| Arc::clone(&member.chan)))
            })
        })
    }
}

/// Which of [`MBEFORE`] and [`MAFTER`], if either, a bind onto the file `old`
/// names with `flags` asks for, or an error for flags it cannot have, as
/// [`Nspace::bind`] says.
pub fn check_flags(old: &Chan, flags: u64) -> crate::Result<u64> {
    let order = flags & (MBEFORE | MAFTER);
    let is_known = flags & !(MBEFORE | MAFTER | MCREATE) == 0 && order != MBEFORE | MAFTER;
    if is_known && (order == 0 || old.qid().is_dir()) { Ok(order) } else { Err(ERR_BADARG) }
}

/// The members a bind of `new` with `flags` adds: `new` itself, or each
/// member of the union it is.
fn members_of(new: &Arc<Chan>, flags: u64, names: &Names) -> Union {
    let Some(members) = new.members() else {
        let mut one = [const { None }; NUNION];
        one[0] = Some(Member { chan: Arc::clone(new), flags, serial: 0, names: names.clone() });
        return one;
    };
    let mut flags = flags;
    members.each_ref().map(|slot| {
        let member =
            Member { chan: Arc::clone(slot.as_ref()?), flags, serial: 0, names: names.clone() };
        flags &= !MCREATE;
        Some(member)
    })
}

impl Default for Nspace {
    fn default() -> Nspace {
        Nspace::new()
    }
}

/// The boot name space every user process starts with: `/` is the root
/// device, `#c` is bound onto `/dev` with `#w`, `#$`, `#f`, `#i`, `#A`, `#S` and `#u` after it,
/// `#d` onto `/fd` and `#p` onto `/proc`, and `#e` onto `/env` and `#s` onto `/srv`,
/// where files can be created.  Fails when there is no memory.
pub fn boot() -> crate::Result<Arc<Nspace>> {
    let ns = Nspace::shared()?;
    let root = crate::devroot::root()?;
    for (dev, name, path, flags) in [
        (dev::CONSOLE, b"#c", &b"/dev"[..], MREPL),
        (dev::WATCHDOG, b"#w", b"/dev", MAFTER),
        (dev::PCI, b"#$", b"/dev", MAFTER),
        (dev::FB, b"#f", b"/dev", MAFTER),
        (dev::INPUT, b"#i", b"/dev", MAFTER),
        (dev::AUDIO, b"#A", b"/dev", MAFTER),
        (dev::SD, b"#S", b"/dev", MAFTER),
        (dev::USB, b"#u", b"/dev", MAFTER),
        (dev::ENV, b"#e", b"/env", MREPL | MCREATE),
        (dev::DUP, b"#d", b"/fd", MREPL),
        (dev::SRV, b"#s", b"/srv", MREPL | MCREATE),
        (dev::PROC, b"#p", b"/proc", MREPL),
    ] {
        ns.bind(&dev::attach(dev, b"", name)?, &dev::walk(&root, &path[1..], path)?, flags)?;
    }
    Ok(ns)
}

/// A new Chan for the file `path` names in the name space `ns`, named with
/// the path.  The path must be one [`clean`](crate::path::clean) gives.
/// The walk starts at the root device, or, for a name that starts with `#`,
/// a device letter and an attach spec, at the root of that device.  Each
/// element is looked for in the union mounted on the directory reached so
/// far, in order, or in the directory itself when nothing is mounted there;
/// when no member holds it, the first member's error comes back.
/// `cross_last` says whether a mount on the last file is crossed too, to
/// the head of its union: the mount point of a bind asks for the file
/// itself.  A Chan that crosses to a union holds its members, as
/// [`Chan::of_union`] says.  A `#` name crosses no mount at all, and nothing
/// is walked from a file that is not a directory.
pub fn lookup(ns: &Nspace, path: &[u8], cross_last: bool) -> crate::Result<Arc<Chan>> {
    if path.is_empty() || path.len() > PATH_MAX {
        return Err(ERR_BADPATH);
    }
    let mut end = elem_end(path, 0);
    let (mut chan, mounts) = match &path[..end] {
        [] => (crate::devroot::root()?, Some(ns)),
        name @ [b'#', letter, spec @ ..] => {
            let dev =
                dev::DEVICES.iter().position(|dev| dev.letter == *letter).ok_or(ERR_BADPATH)?;
            (dev::attach(dev, spec, name)?, None)
        }
        _ => return Err(ERR_BADPATH),
    };
    while end + 1 < path.len() {
        if !chan.qid().is_dir() {
            return Err(ERR_NOTDIR);
        }
        let start = end + 1;
        end = elem_end(path, start);
        chan = step(mounts, &chan, &path[start..end], &path[..end])?;
    }
    if cross_last && let Some(union) = mounts.and_then(|ns| ns.union_on(&chan)) {
        chan = Chan::of_union(union, chan.name())?;
    }
    Ok(chan)
}

/// Open the file `path` names in the name space `ns` with `mode`, truncated
/// when it exists and otherwise made with the permissions `perm`, and return
/// its open Chan.  The path is one [`lookup`] takes.  A new file is made in the
/// directory that holds it, or, when something is mounted there, in the first
/// member bound with [`MCREATE`].  When the device does not make it and the
/// file is there after all, because another process made it since, that one is
/// opened.  The other way round there is no second try: a file that another
/// process removes after the walk found it fails the call, unless it is one that is replaced.  A walk that ran out
/// of memory or was interrupted says nothing about the file, so it fails the call
/// too, and so does a create that is interrupted or has no memory, or an interrupted second walk.
/// With [`OEXCL`] in `mode` the file is only made: one that is there is [`dev::ERR_EXISTS`], and one
/// that is made meanwhile is what the device says of it.
///
/// A file that [`dev::is_for_device`] isn't opened but made, if it would be in the same place.
pub fn create(ns: &Nspace, path: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
    let is_new = mode & OEXCL != 0;
    let (dir, name) = match lookup(ns, path, true) {
        Ok(_) if is_new => return Err(dev::ERR_EXISTS),
        Ok(chan) => match place_to_replace(ns, path, &chan)? {
            Some(place) => place,
            None => return dev::open(chan, mode | OTRUNC),
        },
        Err(err @ (ERR_NOMEM | ERR_INTERRUPTED)) => return Err(err),
        Err(missing) => place_to_create(ns, path, missing)?,
    };
    dev::create(&dir, name, mode, perm).or_else(|err| {
        if is_new || matches!(err, ERR_INTERRUPTED | ERR_NOMEM) {
            return Err(err);
        }
        let kept = KeptError::new(err);
        let made_since = lookup(ns, path, true)
            .map_err(|err| if err == ERR_INTERRUPTED { err } else { kept.give() })?;
        dev::open(made_since, mode | OTRUNC)
    })
}

/// The directory in which a create of `path` makes a file, and its name there, or `missing` when the
/// path is of a device's root.
fn place_to_create<'a>(
    ns: &Nspace,
    path: &'a [u8],
    missing: &'static str,
) -> crate::Result<(Arc<Chan>, &'a [u8])> {
    let slash = path.iter().rposition(|&b| b == b'/').ok_or(missing)?;
    let dir = lookup(ns, &path[..slash.max(1)], false)?;
    if !dir.qid().is_dir() {
        return Err(ERR_NOTDIR);
    }
    let member = if path.starts_with(b"/") { ns.creator_on(&dir)? } else { None };
    let dir = match member {
        Some(member) => member.again(dir.name())?,
        None => dir,
    };
    Ok((dir, &path[slash + 1..]))
}

/// Where a create of `path` makes a file in the place of `chan`, which it names, if the device is to do
/// that.  It isn't when the new file would be in another directory of a union, so that the old one
/// would still have the name, nor when something is mounted on the name, which could not be
/// unmounted any more.  When somebody has removed `chan` meanwhile, the place is free.
fn place_to_replace<'a>(
    ns: &Nspace,
    path: &'a [u8],
    chan: &Chan,
) -> crate::Result<Option<(Arc<Chan>, &'a [u8])>> {
    if !dev::is_for_device(chan) {
        return Ok(None);
    }
    let place = match place_to_create(ns, path, ERR_NOENT) {
        Err(err @ (ERR_NOMEM | ERR_INTERRUPTED)) => return Err(err),
        Err(_) => return Ok(None),
        Ok(place) => place,
    };
    let is_mounted_on = match lookup(ns, path, false) {
        Err(err @ (ERR_NOMEM | ERR_INTERRUPTED)) => return Err(err),
        Err(err) => err != ERR_NOENT,
        Ok(file) => ns.union_on(&file).is_some(),
    };
    Ok((place.0.dev() == chan.dev() && !is_mounted_on).then_some(place))
}

/// Remove the file `path` names in the name space `ns`, looked up as
/// [`lookup`] does but with no mount on the file itself crossed.  A file
/// something is mounted on is refused with [`ERR_MOUNTPOINT`]: without its
/// place the mount could never be undone.  A bind that comes after that check
/// is not held off by it.
pub fn remove(ns: &Nspace, path: &[u8]) -> crate::Result<()> {
    let chan = lookup(ns, path, false)?;
    if ns.union_on(&chan).is_some() {
        return Err(ERR_MOUNTPOINT);
    }
    dev::remove(chan)
}

/// Where the element of `path` that starts at `start` ends.
fn elem_end(path: &[u8], start: usize) -> usize {
    path[start..].iter().position(|&b| b == b'/').map_or(path.len(), |len| start + len)
}

/// A new Chan, reached by `name`, for `elem` in the directory `dir`, crossing
/// what `mounts` holds on it, as [`lookup`] says.  A member that finds the file
/// and has no memory for its Chan fails the step, and so does one whose answer was
/// not waited for, so that no later member's file is taken for it.
fn step(mounts: Option<&Nspace>, dir: &Chan, elem: &[u8], name: &[u8]) -> crate::Result<Arc<Chan>> {
    let Some(union) = mounts.and_then(|ns| ns.union_on(dir)) else {
        return dev::walk(dir, elem, name);
    };
    let mut first_err = None;
    for member in union.iter().flatten() {
        match dev::walk(member, elem, name) {
            Ok(chan) => return Ok(chan),
            Err(err @ (ERR_NOMEM | ERR_INTERRUPTED)) => return Err(err),
            Err(err) => {
                first_err.get_or_insert_with(|| KeptError::new(err));
            }
        }
    }
    Err(first_err.map_or(ERR_NOENT, KeptError::give))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chan::tests::{closes, masked_closes, opens};
    use crate::chan::{QTDIR, Qid};
    use crate::syscall::{OEXCL, ORCLOSE, OREAD, OWRITE};

    /// A directory Chan of the root device at the qid path `path`, the
    /// qids the table tests fabricate: the bind never walks them, so the
    /// device need only tell the places apart.
    fn dir_at(path: u64) -> Arc<Chan> {
        Chan::new(dev::ROOT, Qid { path, version: 0, ty: QTDIR }, b"dir").expect("there is memory")
    }

    /// A directory Chan of the counting device at the qid path `path`,
    /// for the tests that bind onto a directory: the device refuses every
    /// walk, so a member made of it is the one that refuses.  The Chan is
    /// open, though a bind takes one that is not, because the device counts
    /// the closes, so these tests take the process-table lock.
    fn counted_dir(path: u64) -> Arc<Chan> {
        Chan::new_open(dev::COUNTING, Qid { path, version: 0, ty: QTDIR }, b"counted", 0)
            .expect("there is memory")
    }

    /// The qid paths of the members mounted on `chan`, in order.
    fn member_paths(ns: &Nspace, chan: &Chan) -> alloc::vec::Vec<u64> {
        ns.union_on(chan)
            .expect("something is mounted")
            .into_iter()
            .flatten()
            .map(|member| member.qid().path)
            .collect()
    }

    /// A replace makes `new` the whole of the place, and [`MBEFORE`] and
    /// [`MAFTER`] keep the members in the order the binds left them: the
    /// first before sits at the head and each later before pushes the
    /// rest along, while an after joins the tail.
    #[test]
    fn the_table_keeps_the_order_binds_leave() {
        let ns = Nspace::new();
        let place = dir_at(100);
        let a = dir_at(101);
        let b = dir_at(102);
        let c = dir_at(103);
        let d = dir_at(104);

        ns.bind(&a, &place, MREPL).expect("the place takes the bind");
        assert_eq!(member_paths(&ns, &place), [101]);

        ns.bind(&b, &place, MBEFORE).expect("the place takes the bind");
        ns.bind(&c, &place, MBEFORE).expect("the place takes the bind");
        assert_eq!(member_paths(&ns, &place), [103, 102, 101]);

        ns.bind(&d, &place, MAFTER).expect("the place takes the bind");
        assert_eq!(member_paths(&ns, &place), [103, 102, 101, 104]);
    }

    /// The first [`MBEFORE`] on a place with nothing mounted makes a
    /// union of the place itself and `new`, `new` first, and the first
    /// [`MAFTER`] puts the place first and `new` after it, so the old
    /// contents stay visible either way.
    #[test]
    fn a_first_before_or_after_unions_the_place_with_new() {
        let before = Nspace::new();
        let place = dir_at(100);
        before.bind(&dir_at(101), &place, MBEFORE).expect("the place takes the bind");
        assert_eq!(member_paths(&before, &place), [101, 100]);

        let after = Nspace::new();
        let place = dir_at(100);
        after.bind(&dir_at(101), &place, MAFTER).expect("the place takes the bind");
        assert_eq!(member_paths(&after, &place), [100, 101]);
    }

    /// The table holds [`NMOUNT`] mounts and no more: a bind onto a place
    /// already mounted joins it, and a bind onto a place with no mount
    /// point left fails and leaves every mount as it was.
    #[test]
    fn the_table_fills_and_the_bind_fails() {
        let ns = Nspace::new();
        let places = 100..100 + NMOUNT as u64;
        for path in places.clone() {
            ns.bind(&dir_at(path + 100), &dir_at(path), MREPL).expect("the table takes the bind");
        }
        for flags in [MREPL, MBEFORE, MAFTER] {
            assert_eq!(ns.bind(&dir_at(300), &dir_at(300), flags), Err(ERR_NOMEM));
        }
        assert!(ns.union_on(&dir_at(300)).is_none());
        for path in places {
            assert_eq!(member_paths(&ns, &dir_at(path)), [path + 100]);
        }
        ns.bind(&dir_at(301), &dir_at(100), MREPL).expect("the known place takes the bind");
        assert_eq!(member_paths(&ns, &dir_at(100)), [301]);
    }

    /// A union holds [`NUNION`] members and no more: the bind that would
    /// make it one more fails, whether the member comes before or after,
    /// and leaves the union as it was.
    #[test]
    fn the_union_fills_and_the_bind_fails() {
        let ns = Nspace::new();
        let place = dir_at(100);
        ns.bind(&dir_at(101), &place, MREPL).expect("the place takes the bind");
        for path in 102..101 + NUNION as u64 {
            ns.bind(&dir_at(path), &place, MAFTER).expect("the union takes the member");
        }
        let full = member_paths(&ns, &place);
        assert_eq!(full, (101..101 + NUNION as u64).collect::<alloc::vec::Vec<_>>());
        assert_eq!(ns.bind(&dir_at(200), &place, MBEFORE), Err(ERR_NOMEM));
        assert_eq!(ns.bind(&dir_at(201), &place, MAFTER), Err(ERR_NOMEM));
        assert_eq!(member_paths(&ns, &place), full);
    }

    /// Before and after at once is refused, and mounts nothing.
    #[test]
    fn before_and_after_do_not_mix() {
        let ns = Nspace::new();
        let place = dir_at(100);
        for flags in [MBEFORE | MAFTER, MBEFORE | MAFTER | MCREATE] {
            assert_eq!(ns.bind(&dir_at(101), &place, flags), Err(ERR_BADARG));
        }
        assert!(ns.union_on(&place).is_none());
    }

    /// Each member keeps the flags of its own bind, in the group and in a
    /// copy of it: a later bind does not change an earlier member's.
    #[test]
    fn a_member_keeps_its_own_flags() {
        let flags_of = |ns: &Nspace| -> alloc::vec::Vec<u64> {
            ns.mounts.with(|table| {
                let mount = table[0].as_ref().expect("the first bind is here");
                mount.members.iter().flatten().map(|member| member.flags).collect()
            })
        };
        let ns = Nspace::new();
        let place = dir_at(100);
        ns.bind(&dir_at(101), &place, MAFTER | MCREATE).expect("the place takes the bind");
        ns.bind(&dir_at(102), &place, MBEFORE).expect("the union takes the member");
        assert_eq!(member_paths(&ns, &place), [102, 100, 101]);
        assert_eq!(flags_of(&ns), [MBEFORE, 0, MAFTER | MCREATE]);
        assert_eq!(flags_of(&ns.copy().expect("there is memory")), [MBEFORE, 0, MAFTER | MCREATE]);
    }

    /// A place is its device, qid path and qid type: a new version of it is
    /// the same place, to a bind and to a walk, and another device's file
    /// or a file of the other type is not.
    #[test]
    fn a_place_is_its_device_path_and_type() {
        let _lock = crate::proc::lock_for_test();
        let ns = Nspace::new();
        let newer = Chan::new(dev::ROOT, Qid { path: 100, version: 7, ty: QTDIR }, b"dir")
            .expect("there is memory");
        ns.bind(&dir_at(101), &dir_at(100), MREPL).expect("the place takes the bind");
        assert_eq!(member_paths(&ns, &newer), [101]);
        ns.bind(&dir_at(102), &newer, MAFTER).expect("the union takes the member");
        assert_eq!(member_paths(&ns, &dir_at(100)), [101, 102]);

        let file = Chan::new(dev::ROOT, Qid { path: 100, version: 0, ty: 0 }, b"file")
            .expect("there is memory");
        assert!(ns.union_on(&file).is_none());
        assert!(ns.union_on(&counted_dir(100)).is_none());
    }

    /// A file binds only onto a file and a directory only onto a
    /// directory: the mismatch comes back with its own string.
    /// [`MBEFORE`] and [`MAFTER`] need directories, and a flag that is
    /// none of the four fails the call, while [`MCREATE`] is stored with
    /// the member and changes nothing.
    #[test]
    fn a_file_and_a_directory_do_not_mix() {
        let ns = Nspace::new();
        let dir = dir_at(100);
        let file = Chan::new(dev::ROOT, Qid { path: 101, version: 0, ty: 0 }, b"file")
            .expect("there is memory");
        let file2 = Chan::new(dev::ROOT, Qid { path: 102, version: 0, ty: 0 }, b"file2")
            .expect("there is memory");

        assert_eq!(ns.bind(&file, &dir, MREPL), Err("bind: file and directory mismatch"));
        assert_eq!(ns.bind(&dir, &file, MREPL), Err("bind: file and directory mismatch"));
        assert_eq!(ns.bind(&file2, &file, MBEFORE), Err(ERR_BADARG));
        assert_eq!(ns.bind(&file2, &file, MAFTER), Err(ERR_BADARG));
        assert_eq!(ns.bind(&dir_at(103), &dir, 8), Err(ERR_BADARG));

        ns.bind(&dir_at(104), &dir, MCREATE).expect("MCREATE is stored");
        assert_eq!(member_paths(&ns, &dir), [104]);
    }

    /// A copy shares the Chans the table holds but not the table: the
    /// copy's binds change the copy alone and the original's change the
    /// original alone, while the two see the same Chans while they share
    /// a mount.
    #[test]
    fn a_copy_shares_the_chans_not_the_table() {
        let ns = Nspace::new();
        let place = dir_at(100);
        let a = dir_at(101);
        ns.bind(&a, &place, MREPL).expect("the place takes the bind");

        let copy = ns.copy().expect("there is memory");
        let head =
            copy.union_on(&place).expect("the copy holds the mount").into_iter().flatten().next();
        assert!(head.is_some_and(|head| Arc::ptr_eq(&head, &a)));

        copy.bind(&dir_at(102), &place, MREPL).expect("the copy takes the bind");
        assert_eq!(member_paths(&copy, &place), [102]);
        assert_eq!(member_paths(&ns, &place), [101]);

        ns.bind(&dir_at(103), &place, MREPL).expect("the place takes the bind");
        assert_eq!(member_paths(&ns, &place), [103]);
        assert_eq!(member_paths(&copy, &place), [102]);
    }

    /// The members a replace displaces close once, when the table's was the
    /// last reference, and with interrupts enabled: the drop runs after the
    /// hold of the table's lock, which masks them.  The process-table lock
    /// keeps the counts apart from the other tests that use the device.
    #[test]
    fn a_displaced_member_closes_after_the_hold() {
        let _lock = crate::proc::lock_for_test();
        let (before, masked) = (closes(), masked_closes());
        let ns = Nspace::new();
        let place = dir_at(100);
        ns.bind(&counted_dir(101), &place, MREPL).expect("the place takes the bind");
        ns.bind(&counted_dir(102), &place, MAFTER).expect("the union takes the member");
        assert_eq!(closes(), before);

        ns.bind(&counted_dir(103), &place, MREPL).expect("the place takes the bind");
        assert_eq!(closes(), before + 2);
        drop(ns);
        assert_eq!(closes(), before + 3);
        assert_eq!(masked_closes(), masked);
    }

    /// The boot group's walk crosses the mount on `/dev`: the `dev`
    /// element keeps the root's qid and the device the root gives it,
    /// and the `cons` element is walked by the console, the Chan the walk
    /// makes named with the path it walked.
    #[test]
    fn the_walk_crosses_a_mount() {
        let ns = boot().expect("there is memory");

        let dev_dir = lookup(&ns, b"/dev", false).expect("dev walks");
        assert_eq!(dev_dir.dev(), dev::ROOT);
        assert_eq!(dev_dir.qid(), crate::devroot::dev_qid());
        assert!(dev_dir.qid().is_dir());
        assert_eq!(dev_dir.name(), b"/dev");

        let cons_file = lookup(&ns, b"/dev/cons", true).expect("cons walks");
        assert_eq!(cons_file.dev(), dev::CONSOLE);
        assert_eq!(cons_file.qid().path, crate::cons::CONS_PATH);
        assert!(!cons_file.qid().is_dir());
        assert_eq!(cons_file.name(), b"/dev/cons");

        assert!(lookup(&ns, b"/dev/nope", true).is_err());
    }

    /// `cross_last` takes the walk to the head of the union mounted on the
    /// last file, and without it the walk ends at the file itself.  Either
    /// way the Chan is a new one named with the path walked, `/` when
    /// nothing was walked, and not the member the table holds.
    #[test]
    fn the_last_chan_crosses_only_when_asked() {
        let _guard = with_process();
        let ns = Nspace::new();
        let place = Chan::new(dev::ROOT, Qid { path: 3, version: 0, ty: QTDIR }, b"/bin")
            .expect("there is memory");
        let head = dir_at(102);
        ns.bind(&dir_at(101), &place, MREPL).expect("the place takes the bind");
        ns.bind(&head, &place, MBEFORE).expect("the union takes the member");

        let plain = lookup(&ns, b"/bin", false).expect("bin walks");
        assert_eq!((plain.dev(), plain.qid()), (dev::ROOT, place.qid()));
        assert_eq!(plain.name(), b"/bin");

        let first = lookup(&ns, b"/bin", true).expect("bin walks");
        let second = lookup(&ns, b"/bin", true).expect("bin walks");
        assert_eq!((first.dev(), first.qid()), (dev::ROOT, head.qid()));
        assert_eq!(first.name(), b"/bin");
        assert!(!Arc::ptr_eq(&first, &head) && !Arc::ptr_eq(&first, &second));
        first.seek(|_| Ok(9)).expect("the Chan seeks");
        assert_eq!((second.offset(), head.offset()), (0, 0));

        let root =
            Chan::new(dev::ROOT, crate::devroot::root_qid(), b"old").expect("there is memory");
        ns.bind(&head, &root, MREPL).expect("the root takes the bind");
        let crossed = lookup(&ns, b"/", true).expect("the root walks");
        assert_eq!((crossed.qid(), crossed.name()), (head.qid(), &b"/"[..]));
    }

    /// The walk asks the candidates in order and the first whose device
    /// walks the element wins, even when a member before it refuses: a
    /// member the counting device makes holds no children, and the
    /// console's root walks `cons` past it.
    #[test]
    fn the_union_walks_past_a_member_that_refuses() {
        let _lock = crate::proc::lock_for_test();
        let ns = Nspace::new();
        let place = Chan::new(dev::ROOT, Qid { path: 3, version: 0, ty: QTDIR }, b"/bin")
            .expect("there is memory");
        let console =
            Chan::new(dev::CONSOLE, crate::cons::root_qid(), b"/dev").expect("there is memory");
        ns.bind(&console, &place, MREPL).expect("the place takes the bind");
        ns.bind(&counted_dir(101), &place, MBEFORE).expect("the union takes the member");

        let cons = lookup(&ns, b"/bin/cons", true).expect("the union walks");
        assert_eq!(cons.dev(), dev::CONSOLE);
        assert_eq!(cons.qid().path, crate::cons::CONS_PATH);
        assert_eq!(cons.name(), b"/bin/cons");
    }

    /// A `#` name attaches to the device its letter names and walks the
    /// rest there: `#c` is the console's root, named with the two bytes,
    /// and `#c/cons` the file the root holds.  `#|` refuses — the pipe
    /// device has no root — and an unknown letter, a lone `#` and a
    /// relative path are bad paths.
    #[test]
    fn a_hash_name_attaches_to_its_device() {
        let ns = boot().expect("there is memory");

        let root = lookup(&ns, b"#c", true).expect("the console attaches");
        assert_eq!(root.dev(), dev::CONSOLE);
        assert_eq!(root.qid(), crate::cons::root_qid());
        assert_eq!(root.name(), b"#c");

        let cons = lookup(&ns, b"#c/cons", true).expect("the file walks");
        assert_eq!(cons.dev(), dev::CONSOLE);
        assert_eq!(cons.qid().path, crate::cons::CONS_PATH);
        assert_eq!(cons.name(), b"#c/cons");

        for path in [&b"#ccons"[..], b"#cspec/cons"] {
            assert_eq!(lookup(&ns, path, true).err(), Some(dev::ERR_BADSPEC));
        }
        assert_eq!(lookup(&ns, b"#|", true).err(), Some(dev::ERR_UNSUPPORTED));
        assert_eq!(lookup(&ns, b"#z", true).err(), Some(ERR_BADPATH));
        assert_eq!(lookup(&ns, b"#", true).err(), Some(ERR_BADPATH));
        assert_eq!(lookup(&ns, b"dev/cons", true).err(), Some(ERR_BADPATH));
        assert_eq!(lookup(&ns, b"", true).err(), Some(ERR_BADPATH));
    }

    /// A `#` name crosses no mount, on the way or at its end, while a path
    /// that reaches the same file from `/` does.
    #[test]
    fn a_hash_name_crosses_no_mount() {
        let ns = boot().expect("there is memory");
        let hash = lookup(&ns, b"#c", false).expect("the console attaches");
        let cons = lookup(&ns, b"#c/cons", false).expect("the file walks");
        ns.bind(&dir_at(crate::devroot::root_qid().path), &hash, MREPL).expect("the bind takes");
        let null = lookup(&ns, b"#c/null", false).expect("the file walks");
        ns.bind(&null, &cons, MREPL).expect("the bind takes");

        let after = lookup(&ns, b"#c", true).expect("the console attaches");
        assert_eq!((after.dev(), after.qid()), (hash.dev(), hash.qid()));
        let after = lookup(&ns, b"#c/cons", true).expect("the file walks");
        assert_eq!((after.dev(), after.qid()), (cons.dev(), cons.qid()));

        let crossed = lookup(&ns, b"/dev/cons", true).expect("the file walks");
        assert_eq!((crossed.qid(), crossed.name()), (null.qid(), &b"/dev/cons"[..]));
    }

    /// The walk takes clean paths: an empty element names no file, and a
    /// path over the limit is refused.
    #[test]
    fn the_walk_refuses_what_is_not_clean() {
        let ns = boot().expect("there is memory");
        assert_eq!(lookup(&ns, b"/dev//cons", true).err(), Some(ERR_NOENT));
        assert_eq!(lookup(&ns, &[b'/'; PATH_MAX + 1], true).err(), Some(ERR_BADPATH));
    }

    /// An unmount with a member takes that member alone and keeps the order of
    /// the rest, one without takes them all, and one of what is not there
    /// fails and leaves the union as it was.
    #[test]
    fn unmount_takes_one_member_or_all() {
        let ns = Nspace::new();
        let place = dir_at(100);
        assert_eq!(ns.unmount(None, &place), Err(ERR_NOTMOUNTED));
        assert_eq!(ns.unmount(Some(&dir_at(101)), &place), Err(ERR_NOTMOUNTED));

        for path in [101, 102, 103] {
            ns.bind(&dir_at(path), &place, if path == 101 { MREPL } else { MAFTER })
                .expect("the bind takes");
        }
        assert_eq!(ns.unmount(Some(&dir_at(104)), &place), Err(ERR_NOTMOUNTED));
        assert_eq!(member_paths(&ns, &place), [101, 102, 103]);
        assert_eq!(ns.unmount(Some(&dir_at(102)), &place), Ok(()));
        assert_eq!(member_paths(&ns, &place), [101, 103]);
        ns.bind(&dir_at(105), &place, MAFTER).expect("the bind takes");
        assert_eq!(member_paths(&ns, &place), [101, 103, 105]);

        assert_eq!(ns.unmount(None, &place), Ok(()));
        assert!(ns.union_on(&place).is_none());
        assert_eq!(ns.unmount(None, &place), Err(ERR_NOTMOUNTED));
    }

    /// The mount goes with its last member, and with the last but the place
    /// itself, so the table's slot is free again; one other member keeps it.
    #[test]
    fn a_bare_place_is_no_longer_mounted() {
        let place = dir_at(100);
        for flags in [MREPL, MBEFORE, MAFTER] {
            let ns = Nspace::new();
            ns.bind(&dir_at(101), &place, flags).expect("the bind takes");
            assert_eq!(ns.unmount(Some(&dir_at(101)), &place), Ok(()));
            assert!(ns.union_on(&place).is_none());
            assert!(ns.mounts.with(|table| table.iter().all(|slot| slot.is_none())));
        }
        let ns = Nspace::new();
        ns.bind(&dir_at(101), &place, MAFTER).expect("the bind takes");
        assert_eq!(ns.unmount(Some(&place), &place), Ok(()));
        assert_eq!(member_paths(&ns, &place), [101]);
    }

    /// What an unmount removes closes once and with interrupts enabled, after
    /// the hold of the table's lock, which masks them.
    #[test]
    fn an_unmounted_member_closes_after_the_hold() {
        let _lock = crate::proc::lock_for_test();
        let ns = Nspace::new();
        let place = dir_at(100);
        ns.bind(&counted_dir(101), &place, MREPL).expect("the bind takes");
        ns.bind(&counted_dir(102), &place, MAFTER).expect("the bind takes");
        ns.bind(&counted_dir(103), &place, MAFTER).expect("the bind takes");
        let probe = counted_dir(102);
        let (before, masked) = (closes(), masked_closes());

        ns.unmount(Some(&probe), &place).expect("the member goes");
        assert_eq!(closes(), before + 1);
        ns.unmount(None, &place).expect("the rest go");
        assert_eq!((closes(), masked_closes()), (before + 3, masked));
    }

    /// A bind of a union binds all of its members in order, wherever they go,
    /// and create stays with the first.  The members are the very Chans the
    /// union had when it was looked up.
    #[test]
    fn a_bind_of_a_union_takes_every_member() {
        let ns = Nspace::new();
        let bin = lookup(&ns, b"/bin", false).expect("bin walks");
        let (one, two) = (dir_at(101), dir_at(102));
        ns.bind(&one, &bin, MREPL).expect("the bind takes");
        ns.bind(&two, &bin, MAFTER).expect("the bind takes");
        let union = lookup(&ns, b"/bin", true).expect("bin walks");
        ns.unmount(None, &bin).expect("the union goes");

        for (flags, want) in [
            (MREPL | MCREATE, &[101, 102][..]),
            (MBEFORE | MCREATE, &[101, 102, 200]),
            (MAFTER | MCREATE, &[200, 101, 102]),
        ] {
            let ns = Nspace::new();
            let place = dir_at(200);
            ns.bind(&union, &place, flags).expect("the bind takes");
            assert_eq!(member_paths(&ns, &place), want);
            let bound = ns.union_on(&place).expect("something is mounted");
            for chan in [&one, &two] {
                assert!(bound.iter().flatten().any(|member| Arc::ptr_eq(member, chan)));
            }
            let creators = ns.mounts.with(|table| {
                let mount = table[0].as_ref().expect("the bind is here");
                mount.members.each_ref().map(|slot| {
                    slot.as_ref().and_then(|m| (m.flags & MCREATE != 0).then(|| m.chan.qid().path))
                })
            });
            assert_eq!(creators.into_iter().flatten().collect::<alloc::vec::Vec<_>>(), [101]);
        }
    }

    /// A union that does not fit whole is not bound at all, onto a place with
    /// nothing mounted, which would count itself, or onto a union.
    #[test]
    fn a_union_that_does_not_fit_is_refused_whole() {
        let ns = Nspace::new();
        let bin = lookup(&ns, b"/bin", false).expect("bin walks");
        ns.bind(&dir_at(101), &bin, MREPL).expect("the bind takes");
        for path in 102..101 + NUNION as u64 {
            ns.bind(&dir_at(path), &bin, MAFTER).expect("the bind takes");
        }
        let full = lookup(&ns, b"/bin", true).expect("bin walks");
        let (bare, held) = (dir_at(200), dir_at(300));
        ns.bind(&dir_at(301), &held, MREPL).expect("the bind takes");
        for flags in [MBEFORE, MAFTER] {
            assert_eq!(ns.bind(&full, &bare, flags), Err(ERR_NOMEM));
            assert!(ns.union_on(&bare).is_none());
            assert_eq!(ns.bind(&full, &held, flags), Err(ERR_NOMEM));
            assert_eq!(member_paths(&ns, &held), [301]);
        }
        ns.bind(&full, &bare, MREPL).expect("a replace has room");
        assert_eq!(member_paths(&ns, &bare).len(), NUNION);
    }

    /// Nothing is walked from a file, bound or not, though the console's walk
    /// does not look at the directory it is given.
    #[test]
    fn a_file_is_not_walked_through() {
        let ns = boot().expect("there is memory");
        for path in [&b"/dev/cons/null"[..], b"#c/cons/null", b"/dev/null/x/y"] {
            assert_eq!(lookup(&ns, path, true).err(), Some(ERR_NOTDIR));
        }
        let cons = lookup(&ns, b"/dev/cons", false).expect("cons walks");
        let zero = lookup(&ns, b"/dev/zero", true).expect("zero walks");
        ns.bind(&zero, &cons, MREPL).expect("the bind takes");
        assert_eq!(lookup(&ns, b"/dev/cons/null", true).err(), Some(ERR_NOTDIR));
    }

    /// Make a user process current, for the tests that use its environment.
    fn with_process() -> std::sync::MutexGuard<'static, ()> {
        let guard = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        let aspace = crate::arch::aspace_make().expect("a space");
        let segments = crate::segment::Segments::new();
        let pid = crate::proc::uproc("creator", aspace, segments, 0, 0, None);
        crate::mach::mach().current.store(pid, core::sync::atomic::Ordering::Relaxed);
        guard
    }

    /// Whether `path` names a file in `ns`.
    fn found(ns: &Nspace, path: &[u8]) -> bool {
        lookup(ns, path, true).is_ok()
    }

    /// A create makes the file in a plain directory and in the boot name
    /// space's `/env`, open and named by its path, and opens one that exists.
    /// It fails where there is no directory, where a file is in its place, and
    /// where the device makes nothing.
    #[test]
    fn create_makes_a_file_in_its_directory() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        for path in [&b"/env/a"[..], b"#e/b"] {
            let made = create(&ns, path, OWRITE, 0).expect("it is made");
            assert_eq!((made.name(), made.mode()), (path, Some(OWRITE)));
            let again = create(&ns, path, OWRITE, 0).expect("it opens");
            assert_eq!(again.place().qid.path, made.qid().path);
        }
        assert!(found(&ns, b"#e/a") && found(&ns, b"/env/b"));
        assert_eq!(create(&ns, b"/env/a/x", OWRITE, 0).err(), Some(ERR_NOTDIR));
        assert_eq!(create(&ns, b"/no/x", OWRITE, 0).err(), Some(ERR_NOENT));
        assert_eq!(create(&ns, b"/x", OWRITE, 0).err(), Some(dev::ERR_PERM));
        assert_eq!(create(&ns, b"/", OWRITE, 0).err(), Some(dev::ERR_PERM));
        for path in [&b"#e"[..], b"/env"] {
            assert_eq!(create(&ns, path, OWRITE, 0).err(), Some(ERR_BADARG));
        }
        assert_eq!(create(&ns, b"#z", OWRITE, 0).err(), Some(ERR_BADPATH));
    }

    /// A create in a union makes the file in the first member bound with
    /// [`MCREATE`], whatever is before or after it, and fails when no member
    /// was, leaving nothing.  A `#` name asks no mount.
    #[test]
    fn create_in_a_union_needs_a_member_that_allows_it() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        let bin = lookup(&ns, b"/bin", false).expect("bin walks");
        let (env, cons) =
            (lookup(&ns, b"#e", true).expect("env"), lookup(&ns, b"#c", true).expect("cons"));
        type Binds<'a> = &'a [(&'a Arc<Chan>, u64)];
        let cases: [(Binds, _); 5] = [
            (&[(&env, MREPL)], Some(ERR_NOCREATE)),
            (&[(&env, MAFTER), (&cons, MBEFORE)], Some(ERR_NOCREATE)),
            (&[(&env, MREPL | MCREATE)], None),
            (&[(&cons, MREPL), (&env, MAFTER | MCREATE)], None),
            (&[(&cons, MREPL | MCREATE), (&env, MAFTER | MCREATE)], Some(dev::ERR_PERM)),
        ];
        for (binds, err) in cases {
            for (new, flags) in binds {
                ns.bind(new, &bin, *flags).expect("the bind takes");
            }
            let made = create(&ns, b"/bin/x", OWRITE | ORCLOSE, 0);
            assert_eq!(made.as_ref().err(), err.as_ref());
            assert_eq!(found(&ns, b"#e/x"), err.is_none());
            if let Ok(made) = made {
                assert_eq!((made.dev(), made.name()), (dev::ENV, &b"/bin/x"[..]));
            }
            ns.unmount(None, &bin).expect("the union goes");
        }
        ns.bind(&env, &env, MREPL).expect("the bind takes");
        assert!(create(&ns, b"#e/y", OWRITE, 0).is_ok());
    }

    /// A create opens the file when another process makes it after the walk
    /// did not find it, wherever the other cuts in but where it would wait for
    /// the group.
    #[test]
    fn create_opens_what_was_made_meanwhile() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        for after in 0.. {
            let other_ns = Arc::clone(&ns);
            let other = move || {
                if !crate::proc::current_env().is_busy() {
                    create(&other_ns, b"/env/x", OWRITE, 0).expect("the other makes it");
                }
            };
            let op = || create(&ns, b"/env/x", OWRITE | ORCLOSE, 0);
            let (made, cut) = crate::arch::preempt_after(after, other, op);
            assert!(made.is_ok(), "cut {after}: {:?}", made.err());
            drop(made);
            if !cut {
                break;
            }
            assert!(!found(&ns, b"/env/x"));
        }
    }

    /// With [`OEXCL`] a file that is there isn't opened, wherever another process makes it.
    #[test]
    fn an_exclusive_create_only_makes() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        let is_made = core::cell::Cell::new(0);
        for after in 0.. {
            let other_ns = Arc::clone(&ns);
            let other = move || {
                if !crate::proc::current_env().is_busy() {
                    create(&other_ns, b"/env/x", OWRITE | OEXCL, 0).map(drop).is_ok()
                } else {
                    false
                }
            };
            let was_other = alloc::rc::Rc::new(core::cell::Cell::new(false));
            let told = alloc::rc::Rc::clone(&was_other);
            let op = || create(&ns, b"/env/x", OWRITE | OEXCL, 0).map(drop);
            let (made, cut) = crate::arch::preempt_after(after, move || told.set(other()), op);
            assert_ne!(made.is_ok(), was_other.get(), "cut {after}: {made:?}");
            is_made.set(is_made.get() + usize::from(made.is_ok()));
            assert_eq!(create(&ns, b"/env/x", OWRITE | OEXCL, 0).err(), Some(dev::ERR_EXISTS));
            remove(&ns, b"/env/x").expect("it is there");
            if !cut {
                break;
            }
        }
        assert!(is_made.get() > 0);
    }

    /// Run `op` with memory for no allocation, then for one, and so on until it
    /// succeeds, and return how many it needed.  Before that it must fail for
    /// lack of memory, with `unchanged` true after.
    fn at_every_failure<R>(
        op: impl Fn() -> crate::Result<R>,
        unchanged: impl Fn() -> bool,
    ) -> usize {
        for allocations in 0..64 {
            match crate::testalloc::with_allocations(allocations, &op) {
                Ok(_) => return allocations,
                Err(err) => assert_eq!(err, ERR_NOMEM),
            }
            assert!(unchanged(), "a failure after {allocations} allocations changed something");
        }
        panic!("the operation always fails");
    }

    /// A lookup, an open of a union, a create, a copy of the group, its binds and a
    /// boot group fail when any of their allocations does, and leave nothing made,
    /// open or changed.
    #[test]
    fn running_out_of_memory_changes_nothing() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        create(&ns, b"/env/v", OWRITE, 0).expect("it is made");
        let bin = lookup(&ns, b"/bin", false).expect("bin walks");
        for (path, flags) in [(101, MREPL), (102, MAFTER)] {
            let qid = Qid { path, version: 0, ty: QTDIR };
            let member = Chan::new(dev::COUNTING, qid, b"member").expect("there is memory");
            ns.bind(&member, &bin, flags).expect("the bind takes");
        }

        assert_eq!(at_every_failure(|| lookup(&ns, b"/env/v", true), || true), 3);
        assert_eq!(at_every_failure(|| lookup(&ns, b"/bin", true), || true), 4);
        assert_eq!(at_every_failure(boot, || true), 38);
        assert_eq!(at_every_failure(|| ns.copy(), || true), 1);
        assert_eq!(at_every_failure(|| ns.binds(), || true), 1);

        let unopened = || lookup(&ns, b"/bin", true).expect("bin walks");
        for allocations in 0..2 {
            let (union, before) = (unopened(), (opens(), closes()));
            let opened =
                crate::testalloc::with_allocations(allocations, || dev::open(union, OREAD));
            assert_eq!(opened.err(), Some(ERR_NOMEM));
            assert_eq!(opens() - before.0, allocations + 1);
            assert_eq!(closes() - before.1, allocations + 1);
        }
        let opened = crate::testalloc::with_allocations(2, {
            let union = unopened();
            || dev::open(union, OREAD)
        });
        assert!(opened.is_ok());

        let needed = at_every_failure(
            || create(&ns, b"/env/new", OWRITE, 0),
            || !found(&ns, b"/env/new") && found(&ns, b"/env/v"),
        );
        assert!(needed > 4, "the create allocated only {needed} times");
        assert!(found(&ns, b"/env/new"));
    }

    /// A create whose walk runs out of memory fails for that, though there is
    /// memory again for what would follow, and leaves the file as it was.
    #[test]
    fn create_does_not_take_a_lack_of_memory_for_a_missing_file() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        let file = create(&ns, b"/env/v", OWRITE, 0).expect("it is made");
        dev::write(&file, 0, b"value").expect("it writes");
        for failing in 0..3 {
            let made =
                crate::testalloc::without_allocation(failing, || create(&ns, b"/env/v", OWRITE, 0));
            assert_eq!(made.err(), Some(ERR_NOMEM), "with allocation {failing} failing");
            let file = lookup(&ns, b"/env/v", true).expect("it is there");
            let file = dev::open(file, OREAD).expect("it opens");
            assert_eq!(dev::read(&file, 0, &mut [0u8; 8]), Ok(5));
        }
    }

    /// The mount points of `ns` that the paths name, each with its members and whether files can be
    /// created there.  A member is its device, instance and qid path.
    fn unions(ns: &Nspace, paths: &[&[u8]]) -> Vec<Vec<(usize, u64, u64, bool)>> {
        let union_at = |path: &&[u8]| {
            let place = lookup(ns, path, false).expect("it is there");
            ns.mounts.with(|table| {
                let mount = table.iter().flatten().find(|mount| mount.is_on(&place));
                let members = mount.iter().flat_map(|mount| mount.members.iter().flatten());
                let of = |member: &Member| {
                    let place = member.chan.place();
                    (place.dev, place.instance, place.qid.path, member.flags & MCREATE != 0)
                };
                members.map(of).collect()
            })
        };
        paths.iter().map(union_at).collect()
    }

    /// Do the binds of `ns` in a new name space, by nothing but their names.
    fn made_again(ns: &Nspace) -> Nspace {
        let again = Nspace::new();
        for bind in ns.binds().expect("there is memory") {
            let new = bind.union().unwrap_or(bind.chan().name());
            let new = lookup(&again, new, true).expect("it is there");
            let old = lookup(&again, bind.old(), false).expect("it is there");
            let order = match bind.order {
                Order::Replace => MREPL,
                Order::Before => MBEFORE,
                Order::After => MAFTER,
            };
            let flags = order | if bind.is_creator { MCREATE } else { 0 };
            again.bind(&new, &old, flags).expect("there is room");
        }
        again
    }

    /// Binds of unions, also onto places that they have in them, are made again by their names.
    #[test]
    fn the_names_make_the_name_space_again() {
        let _guard = with_process();
        let old: [&[u8]; 3] = [b"/bin", b"/mnt", b"/tmp"];
        let new: [&[u8]; 6] = [b"#e", b"#s", b"#c", b"/bin", b"/mnt", b"/tmp"];
        let mut random = 1u64;
        let mut below = |n: usize| {
            random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (random >> 33) as usize % n
        };
        let mut unions = 0;
        for _ in 0..300 {
            let ns = boot().expect("there is memory");
            for _ in 0..below(9) {
                let place = lookup(&ns, old[below(3)], false).expect("it is there");
                let file = lookup(&ns, new[below(6)], true).expect("it is there");
                let _ =
                    ns.bind(&file, &place, [MBEFORE, MAFTER][below(2)] | [0, MCREATE][below(2)]);
            }
            unions += ns
                .binds()
                .expect("there is memory")
                .iter()
                .filter(|bind| bind.union().is_some())
                .count();
            assert_eq!(self::unions(&made_again(&ns), &old), self::unions(&ns, &old));
        }
        assert!(unions > 100);
    }

    /// A union that has lost what a copy of it was made of is no longer a way to make the copy,
    /// and a bind goes by its own name, not by that of an earlier one.
    #[test]
    fn a_bind_has_its_own_names() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        let bind = |new: &[u8], old: &[u8], flags| {
            let new = lookup(&ns, new, true).expect("it is there");
            ns.bind(&new, &lookup(&ns, old, false).expect("it is there"), flags).expect("it binds");
        };
        bind(b"#e", b"/mnt", MAFTER);
        bind(b"/mnt", b"/tmp", MREPL);
        let names = || {
            let binds = ns.binds().expect("there is memory");
            let last = &binds[binds.len() - 2..];
            last.iter()
                .map(|bind| (bind.union().map(<[u8]>::to_vec), bind.old().to_vec()))
                .collect::<Vec<_>>()
        };
        let bound = |union: Option<&[u8]>, old: &[u8]| (union.map(<[u8]>::to_vec), old.to_vec());
        assert_eq!(names(), [bound(None, b"/mnt"), bound(Some(b"/mnt"), b"/tmp")]);
        ns.unmount(None, &lookup(&ns, b"/mnt", false).expect("it is there")).expect("it goes");
        assert_eq!(names(), [bound(None, b"/tmp"), bound(None, b"/tmp")]);
        assert_eq!(unions(&made_again(&ns), &[b"/tmp"]), unions(&ns, &[b"/tmp"]));

        bind(b"#s", b"/bin", MREPL);
        let place = lookup(&ns, b"/bin", false).expect("it is there");
        let renamed = place.again(b"/other").expect("there is memory");
        ns.bind(&lookup(&ns, b"#e", true).expect("it is there"), &renamed, MREPL)
            .expect("it binds");
        assert_eq!(names()[1], bound(None, b"/other"));
    }

    /// A union and its copy that have each lost another member have as many members, but the copy is
    /// not made by a bind of the union.
    #[test]
    fn a_copy_of_other_members_is_not_whole() {
        let _guard = with_process();
        let ns = boot().expect("there is memory");
        let find = |name: &[u8], crosses| lookup(&ns, name, crosses).expect("it is there");
        let (bin, tmp) = (find(b"/bin", false), find(b"/tmp", false));
        for new in [b"#e", b"#s"] {
            ns.bind(&find(new, true), &tmp, MAFTER).expect("it binds");
        }
        ns.bind(&find(b"/tmp", true), &bin, MREPL).expect("it binds");
        let is_one =
            || ns.binds().expect("there is memory").iter().any(|bind| bind.union().is_some());
        assert!(is_one());
        ns.unmount(Some(&find(b"#e", true)), &tmp).expect("it goes");
        ns.unmount(Some(&find(b"#s", true)), &bin).expect("it goes");
        assert!(!is_one());
    }

    /// The binds that a name space gives make the same one, whatever binds and unmounts made it.
    #[test]
    fn the_binds_make_the_name_space_again() {
        let _guard = with_process();
        let old: [&[u8]; 4] = [b"/bin", b"/env", b"/mnt", b"/tmp"];
        let new: [&[u8]; 7] = [b"#e", b"#s", b"#c", b"/bin", b"/env", b"/mnt", b"/tmp"];
        let mut random = 1u64;
        let mut below = |n: usize| {
            random = random.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (random >> 33) as usize % n
        };
        let mut most = 0;
        for _ in 0..300 {
            let ns = boot().expect("there is memory");
            for _ in 0..below(16) {
                let place = lookup(&ns, old[below(4)], false).expect("it is there");
                let file = lookup(&ns, new[below(7)], true).expect("it is there");
                if below(5) == 0 {
                    let one = (below(2) == 0).then_some(&*file);
                    let _ = ns.unmount(one, &place);
                } else {
                    let flags = [MREPL, MBEFORE, MAFTER][below(3)] | [0, MCREATE][below(2)];
                    let _ = ns.bind(&file, &place, flags);
                }
            }
            let copy = ns.copy().expect("there is memory");
            let again = Nspace::new();
            for bind in copy.binds().expect("there is memory") {
                let place = lookup(&again, bind.old(), false).expect("it is there");
                let order = match bind.order {
                    Order::Replace => MREPL,
                    Order::Before => MBEFORE,
                    Order::After => MAFTER,
                };
                let flags = order | if bind.is_creator { MCREATE } else { 0 };
                let union =
                    bind.union().map(|name| lookup(&again, name, true).expect("it is there"));
                again
                    .bind(union.as_ref().unwrap_or(&bind.chan), &place, flags)
                    .expect("there is room");
            }
            let want = unions(&ns, &old);
            most = most.max(want.iter().map(Vec::len).max().unwrap_or(0));
            assert_eq!(unions(&again, &old), want);
        }
        assert!(most > 4);
    }
}
