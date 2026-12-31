//! What each user can have of the fids and open files, and that it is given back.

mod common;

use common::client::*;
use common::disk::{BLOCKS, Disk};
use diskfs::{Fs, NOPEN};
use fileserver::{ERR_MANYUSERS, NFID, NUSER};
use ninep::msg::{NOFID, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T};
use ninep::{DMDIR, Stat};

type Disks = Client<Fs<Disk>>;

const FILES: u32 = 300;

fn ask(client: &mut Disks, request: T<'_>) -> Result<(), String> {
    match R::decode(&client.ask(request)).unwrap().1 {
        R::Error { name } => Err(name.into()),
        _ => Ok(()),
    }
}

fn attach(uname: &str, fid: u32) -> T<'_> {
    T::Attach { fid, afid: NOFID, uname, aname: "" }
}

fn start_again(client: &mut Disks) {
    client.ok(T::Version { msize: 8192, version: "9P2000" });
}

/// Make each of the files `f0` and on that isn't there, by the owner's `root`.
fn make_files(client: &mut Disks, root: u32) {
    for index in 0..FILES {
        let name = format!("f{index}");
        if ask(client, walk(root, 900, &[&name])).is_err() {
            client.ok(walk(root, 900, &[]));
            client.ok(T::Create { fid: 900, name: &name, perm: 0o666, mode: OWRITE });
            client.ok(T::Wstat { fid: 900, stat: Stat { mode: 0o666, ..Stat::unchanged() } });
        }
        client.ok(T::Clunk { fid: 900 });
    }
}

/// A disk whose root is `owner`'s and open to all, with the checks on and no fid.
fn disk_of(owner: &str) -> (Disk, Disks) {
    let disk = Disk::formatted(BLOCKS);
    let mut client = Client::new(disk.mount());
    let stat = Stat { uid: owner, gid: owner, mode: DMDIR | 0o777, ..Stat::unchanged() };
    client.ok(T::Wstat { fid: 0, stat });
    make_files(&mut client, 0);
    client.ok(T::Clunk { fid: 0 });
    client.server.set_checks(true);
    (disk, client)
}

/// How many files the user with the root `root` can open, all of one name or each of another.
fn count_opens(client: &mut Disks, root: u32, is_one: bool) -> usize {
    let first = 10_000 * root;
    let is_open = |fid: &u32| {
        let name = format!("f{}", if is_one { 0 } else { fid - first });
        client.ok(walk(root, *fid, &[&name]));
        let result = ask(client, T::Open { fid: *fid, mode: OREAD });
        if result.is_err() {
            client.ok(T::Clunk { fid: *fid });
        }
        result.is_ok()
    };
    (first..first + FILES).take_while(is_open).count()
}

fn count_fids(client: &mut Disks, root: u32) -> usize {
    (10_000 * root..).take_while(|&fid| ask(client, walk(root, fid, &[])).is_ok()).count()
}

/// A file that is open twice counts twice.  `none` is a user as any other, and `adm` always gets in.
#[test]
fn adm_opens_files_when_the_others_have_theirs() {
    let (_, mut client) = disk_of("own");
    for (fid, name) in (1..).zip(["ann", "none", "bob", "adm"]) {
        client.ok(attach(name, fid));
    }
    assert_eq!(count_opens(&mut client, 1, true), NOPEN / 2);
    assert_eq!(count_opens(&mut client, 2, false), NOPEN / 4);
    assert_eq!(count_opens(&mut client, 3, false), 0);
    assert!(count_opens(&mut client, 4, false) >= NOPEN / 4);
}

/// Nothing is kept for `none`, even when the root is theirs.
#[test]
fn a_root_of_nobodys_keeps_no_places() {
    let (_, mut client) = disk_of("none");
    client.ok(attach("none", 1));
    client.ok(attach("own", 2));
    assert_eq!(count_opens(&mut client, 1, false), NOPEN / 2);
    assert_eq!(count_opens(&mut client, 2, false), NOPEN / 4);
}

/// Who takes the place of a user without fids starts with none, and a refused attach leaves none.
#[test]
fn a_place_among_the_users_is_given_on() {
    let (_, mut client) = disk_of("own");
    let names: Vec<String> = (0..NUSER).map(|index| format!("u{index}")).collect();
    for (fid, name) in (0..).zip(&names) {
        client.ok(attach(name, fid));
    }
    assert_eq!(ask(&mut client, attach("ann", 1000)), Err(ERR_MANYUSERS.into()));
    client.ok(T::Clunk { fid: 7 });
    client.ok(attach("ann", 7));
    assert_eq!(count_fids(&mut client, 7), NFID / 2 - 1);
}

/// Whatever was asked, of a disk that can't be read now and then, each has their whole share after it.
#[test]
fn the_count_is_right_after_anything() {
    let (disk, mut client) = disk_of("own");
    let names: Vec<String> = (0..90).map(|index| format!("u{index}")).collect();
    for seed in 1..=8 {
        let mut state = u64::wrapping_mul(seed, 0x9e37_79b9_7f4a_7c15);
        let mut pick = |below: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 20) as u32 % below
        };
        for step in 0..6000 {
            let (fid, newfid) = (pick(400), pick(400));
            let (old, new) = (format!("f{}", pick(FILES + 10)), format!("n{}", pick(40)));
            let mode =
                [OREAD, OWRITE, ORDWR][pick(3) as usize] | [0, OTRUNC, ORCLOSE][pick(3) as usize];
            let other = &names[pick(90) as usize];
            let who = ["ann", "bob", "own", "adm", "none", other][pick(6) as usize];
            if pick(20) == 0 {
                disk.0.borrow_mut().reads_left = pick(12) as usize;
            }
            client.ask(match pick(16) {
                0..=2 => attach(who, fid),
                3 => walk(fid, newfid, &[]),
                4 | 5 => walk(fid, newfid, &[&old]),
                6 => walk(fid, fid, &[&old]),
                7 => walk(fid, newfid, &["..", &old, "no"]),
                8..=10 => T::Open { fid, mode },
                11 => T::Create { fid, name: &new, perm: 0o666, mode },
                12 => T::Create { fid, name: &new, perm: DMDIR | 0o777, mode: OREAD },
                13 | 14 => T::Clunk { fid },
                _ => T::Remove { fid },
            });
            disk.mend();
            if step % 1500 == 1499 {
                client.server.set_checks(pick(2) == 0);
            }
        }
        client.server.set_checks(true);
        if seed % 2 == 0 {
            (0..400).for_each(|fid| _ = client.ask(T::Clunk { fid }));
            assert_eq!(client.server.fid_count(), 0);
        } else {
            client.server.clunk_all().unwrap();
        }
        client.ok(attach("ann", 1));
        client.ok(attach("bob", 2));
        assert_eq!(count_fids(&mut client, 1), NFID / 2 - 1, "seed {seed}");
        assert_eq!(count_fids(&mut client, 2), NFID / 4 - 1, "seed {seed}");
        client.server.clunk_all().unwrap();
        client.ok(attach("own", 0));
        make_files(&mut client, 0);
        client.ok(attach("ann", 1));
        assert_eq!(count_opens(&mut client, 1, false), NOPEN / 2, "seed {seed}");
        start_again(&mut client);
    }
}
