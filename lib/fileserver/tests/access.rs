//! Who may do what: each user asks for the same thing, and only some are granted it.

mod common;

use common::client::*;
use common::disk::{BLOCKS, Disk};
use diskfs::{ERR_EXISTS, ERR_NOENT, ERR_NOTDIR, ERR_NOTEMPTY, ERR_ROOT, Fs, NOPEN};
use fileserver::{
    ERR_APPEND, ERR_BADUSER, ERR_EXCL, ERR_FIXED, ERR_ISDIR, ERR_MANYOPEN, ERR_OPEN, ERR_PERM,
    ERR_TOOMANY, Groups, NFID,
};
use ninep::msg::{NOFID, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T};
use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, Qid, Stat};

const GROUPS: &str = "\
#dev:dev:eve:eve
ann:ann::
bob:bob::
dev:dev:cat:bob,ann
all:all::bob,dan
top:top:cat:cat,ann
eve:eve:eve:
";

const OEXEC: u8 = 3;
const KEEP: Stat<'static> = Stat::unchanged();

/// The users, of whom each has the root as the fid of their place here.
const USERS: [&str; 7] = ["none", "ann", "bob", "cat", "dan", "eve", "zed"];
const NONE: u32 = 0;
const ANN: u32 = 1;
const BOB: u32 = 2;
const CAT: u32 = 3;
const DAN: u32 = 4;
const EVE: u32 = 5;
const ZED: u32 = 6;

/// A fid that a test makes for one request, and lets go of.
const TRY: u32 = 50;

/// The fid of the one who sets things up, whom the checks do not hold.
const SETUP: u32 = 60;

type Disks = Client<Fs<Disk>>;

/// Do `f` with the checks off.
fn unchecked(client: &mut Disks, f: impl FnOnce(&mut Disks)) {
    client.server.set_checks(false);
    f(client);
    client.server.set_checks(true);
}

/// Make the file or directory `path` with the owner, group and mode.
fn put(client: &mut Disks, path: &[&str], uid: &str, gid: &str, mode: u32) {
    unchecked(client, |client| {
        let (name, above) = path.split_last().unwrap();
        client.walk(NONE, SETUP, above);
        client.ok(T::Create { fid: SETUP, name, perm: mode & DMDIR | 0o777, mode: OREAD });
        client.ok(T::Wstat { fid: SETUP, stat: Stat { uid, gid, mode, ..KEEP } });
        client.ok(T::Clunk { fid: SETUP });
    });
}

/// Change the file `path` with nobody asked.
fn set(client: &mut Disks, path: &[&str], stat: Stat<'_>) {
    unchecked(client, |client| {
        client.walk(NONE, SETUP, path);
        client.ok(T::Wstat { fid: SETUP, stat });
        client.ok(T::Clunk { fid: SETUP });
    });
}

/// Everybody attached to a disk whose root is `ann`'s, 755, with the group `dev`.
fn new_client() -> Disks {
    let mut client = Client::new(Disk::formatted(BLOCKS).mount());
    for (fid, uname) in (0..).zip(USERS).skip(1) {
        client.ok(T::Attach { fid, afid: NOFID, uname, aname: "" });
    }
    let stat = Stat { uid: "ann", gid: "dev", mode: DMDIR | 0o755, ..KEEP };
    client.ok(T::Wstat { fid: NONE, stat });
    client.server.set_checks(true);
    client.ok(T::Attach { fid: SETUP, afid: NOFID, uname: "ann", aname: "" });
    client.ok(T::Clunk { fid: SETUP });
    client.server.set_groups(Groups::new(GROUPS).unwrap());
    client
}

/// The error of the reply to `request`, or `Ok`.
fn ask(client: &mut Disks, request: T<'_>) -> Result<(), String> {
    match R::decode(&client.ask(request)).unwrap().1 {
        R::Error { name } => Err(name.into()),
        _ => Ok(()),
    }
}

/// The reply to `request`, made for the new fid [`TRY`] of `user` at `path`, which is gone after.
fn try_at(
    client: &mut Disks,
    user: u32,
    path: &[&str],
    request: impl FnOnce(u32) -> T<'static>,
) -> Result<(), String> {
    client.walk(user, TRY, path);
    let result = ask(client, request(TRY));
    let _ = client.ask(T::Clunk { fid: TRY });
    result
}

fn open(mode: u8) -> impl Fn(u32) -> T<'static> {
    move |fid| T::Open { fid, mode }
}

fn wstat(stat: Stat<'static>) -> impl Fn(u32) -> T<'static> {
    move |fid| T::Wstat { fid, stat }
}

fn denied<U>() -> Result<U, String> {
    Err(ERR_PERM.into())
}

/// How many of the names of `path` the user gets past, from the root.
fn steps(client: &mut Disks, user: u32, path: &[&str]) -> Result<usize, String> {
    let reply = client.ask(walk(user, TRY, path));
    let result = match R::decode(&reply).unwrap().1 {
        R::Walk { qids } => Ok(qids.as_slice().len()),
        R::Error { name } => Err(name.into()),
        reply => panic!("{reply:?}"),
    };
    let _ = client.ask(T::Clunk { fid: TRY });
    result
}

/// The uid, gid, muid, mode, mtime, length and version of the file `path`.
fn look(client: &mut Disks, path: &[&str]) -> (String, String, String, u32, u32, u64, u32) {
    let mut seen = None;
    unchecked(client, |client| {
        client.walk(NONE, SETUP, path);
        let reply = client.ask(T::Stat { fid: SETUP });
        let R::Stat { stat: s } = R::decode(&reply).unwrap().1 else { panic!() };
        let [uid, gid, muid] = [s.uid, s.gid, s.muid].map(String::from);
        seen = Some((uid, gid, muid, s.mode, s.mtime, s.length, s.qid.version));
        client.ok(T::Clunk { fid: SETUP });
    });
    seen.unwrap()
}

/// Which of the users `granted` lists get an open with `mode` of a file, one by one.
fn who_opens(client: &mut Disks, path: &[&str], mode: u8) -> Vec<u32> {
    let mut granted = Vec::new();
    for user in NONE..=ZED {
        match try_at(client, user, path, open(mode)) {
            Ok(()) => granted.push(user),
            Err(err) => assert_eq!(err, ERR_PERM),
        }
    }
    granted
}

#[test]
fn any_set_of_bits_that_fits_grants() {
    let mut client = new_client();
    let all = vec![NONE, ANN, BOB, CAT, DAN, EVE, ZED];
    let cases = [
        ("ann", "dev", 0, vec![]),
        ("ann", "dev", 0o700, vec![ANN]),
        ("ann", "dev", 0o070, vec![ANN, BOB]),
        ("ann", "dev", 0o007, all.clone()),
        ("ann", "dev", 0o770, vec![ANN, BOB]),
        ("ann", "dev", 0o707, all.clone()),
        ("ann", "dev", 0o077, all),
        ("none", "dev", 0o700, vec![]),
        ("none", "dev", 0o770, vec![ANN, BOB]),
        ("eve", "dev", 0o070, vec![ANN, BOB, EVE]),
        ("ann", "none", 0o070, vec![ANN]),
        ("ann", "top", 0o070, vec![ANN, CAT]),
        ("ann", "all", 0o070, vec![ANN, BOB, DAN]),
        ("ann", "zed", 0o070, vec![ANN, ZED]),
    ];
    for (at, (uid, gid, mode, granted)) in cases.into_iter().enumerate() {
        let file = format!("f{at}");
        let dir = format!("d{at}");
        put(&mut client, &[&file], uid, gid, mode);
        put(&mut client, &[&dir], uid, gid, DMDIR | mode);
        put(&mut client, &[&dir, "in"], uid, gid, 0);
        for open in [OREAD, OWRITE, ORDWR, OEXEC] {
            assert_eq!(who_opens(&mut client, &[&file], open), granted, "{uid} {gid} {mode:o}");
        }
        assert_eq!(who_opens(&mut client, &[&dir], OREAD), granted, "{uid} {gid} {mode:o}");
        for user in NONE..=ZED {
            let is_granted = granted.contains(&user);
            let walked = steps(&mut client, user, &[&dir, "in"]);
            assert_eq!(walked, Ok(1 + is_granted as usize));
            let create = |fid| T::Create { fid, name: "new", perm: 0, mode: OREAD | ORCLOSE };
            let made = try_at(&mut client, user, &[&dir], create);
            assert_eq!(made, if is_granted { Ok(()) } else { denied() });
        }
    }
}

#[test]
fn the_user_is_that_of_the_attach() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "ann", 0o600);
    client.walk(ANN, 10, &["f"]);
    client.walk(BOB, 11, &["f"]);
    let attach = |fid, uname| T::Attach { fid, afid: NOFID, uname, aname: "" };
    client.ok(attach(12, "bob"));
    client.ok(T::Open { fid: 10, mode: OREAD });
    client.refused(T::Open { fid: 11, mode: OREAD }, ERR_PERM);
    client.ok(attach(13, "dev"));
    put(&mut client, &["g"], "eve", "dev", 0o060);
    assert_eq!(try_at(&mut client, 13, &["g"], open(ORDWR)), Ok(()));
    assert_eq!(try_at(&mut client, 13, &["g"], wstat(Stat { mode: 0, ..KEEP })), denied());
    client.refused(attach(14, ""), ERR_BADUSER);
    client.refused(attach(14, &"u".repeat(28)), ERR_BADUSER);
}

#[test]
fn new_groups_hold_from_the_next_request_on() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "dev", 0o660);
    client.walk(BOB, 10, &["f"]);
    client.walk(BOB, 11, &["f"]);
    client.ok(T::Open { fid: 10, mode: ORDWR });
    client.server.set_groups(Groups::new("dev:dev:cat:ann\ndev:dev::bob\n").unwrap());
    client.write(10, 0, b"x");
    client.refused(T::Open { fid: 11, mode: ORDWR }, ERR_PERM);
    set(&mut client, &["f"], Stat { mode: 0, uid: "eve", ..KEEP });
    client.write(10, 1, b"y");
    assert_eq!(client.read(10, 0, 10), b"xy");
}

#[test]
fn a_walk_needs_execute_in_each_directory_it_looks_in() {
    let mut client = new_client();
    put(&mut client, &["a"], "ann", "ann", DMDIR | 0o711);
    put(&mut client, &["a", "b"], "ann", "ann", DMDIR | 0o700);
    put(&mut client, &["a", "b", "c"], "ann", "ann", 0o777);
    put(&mut client, &["f"], "ann", "ann", 0o777);
    assert_eq!(steps(&mut client, BOB, &[]), Ok(0));
    assert_eq!(steps(&mut client, BOB, &["a", "b", "c"]), Ok(2));
    assert_eq!(steps(&mut client, BOB, &["a", "b", "no"]), Ok(2));
    assert_eq!(steps(&mut client, BOB, &["f", "x"]), Ok(1));
    assert_eq!(try_at(&mut client, BOB, &["a"], open(OREAD)), denied());
    client.walk(BOB, 10, &["a", "b"]);
    for name in ["c", "no", "..", ".", ""] {
        client.refused(walk(10, 11, &[name]), ERR_PERM);
    }
    client.walk(10, 11, &[]);
    client.ok(T::Clunk { fid: 11 });
    client.walk(ANN, 11, &["a", "b"]);
    for name in ["no", ".", ""] {
        client.refused(walk(11, 12, &[name]), ERR_NOENT);
    }
    client.walk(ANN, 12, &["f"]);
    client.refused(walk(12, 13, &["x"]), ERR_NOTDIR);

    set(&mut client, &["a", "b"], Stat { mode: DMDIR | 0o711, ..KEEP });
    set(&mut client, &["a"], Stat { mode: DMDIR | 0o700, ..KEEP });
    client.walk(10, 10, &[".."]);
    client.refused(walk(10, 10, &[".."]), ERR_PERM);
    client.refused(walk(10, 10, &["b"]), ERR_PERM);

    set(&mut client, &[], Stat { mode: DMDIR | 0o700, ..KEEP });
    client.refused(walk(BOB, 13, &["f"]), ERR_PERM);
    assert_eq!(client.walk(BOB, 13, &[".."]).len(), 1);
    assert_eq!(steps(&mut client, BOB, &["..", "f"]), Ok(1));
}

#[test]
fn an_open_needs_the_bits_of_its_mode() {
    let mut client = new_client();
    let bits = |mode: u32| [mode << 6, mode];
    let modes = [
        (OREAD, 4),
        (OWRITE, 2),
        (ORDWR, 6),
        (OEXEC, 1),
        (OREAD | OTRUNC, 6),
        (OWRITE | OTRUNC, 2),
        (OEXEC | OTRUNC, 3),
    ];
    for has in 0..8 {
        let name = format!("f{has}");
        put(&mut client, &[&name], "ann", "ann", 0);
        for (user, mode) in [ANN, DAN].into_iter().zip(bits(has)) {
            set(&mut client, &[&name], Stat { mode, ..KEEP });
            for (open_mode, needs) in modes {
                let want = if needs & !has == 0 { Ok(()) } else { denied() };
                assert_eq!(try_at(&mut client, user, &[&name], open(open_mode)), want);
            }
        }
    }
    put(&mut client, &["mixed"], "ann", "dev", 0o042);
    assert_eq!(try_at(&mut client, BOB, &["mixed"], open(ORDWR)), Ok(()));
    assert_eq!(try_at(&mut client, DAN, &["mixed"], open(ORDWR)), denied());
    for mode in [OWRITE, OEXEC, OREAD | OTRUNC, OREAD | ORCLOSE] {
        assert_eq!(try_at(&mut client, ANN, &[], open(mode)), Err(ERR_ISDIR.into()));
    }
}

#[test]
fn a_refused_open_changes_nothing() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "ann", DMEXCL | 0o644);
    client.walk(ANN, 10, &["f"]);
    client.walk(ANN, 11, &["f"]);
    client.ok(T::Open { fid: 10, mode: OWRITE });
    client.write(10, 0, b"data");
    assert_eq!(try_at(&mut client, BOB, &["f"], open(OWRITE)), denied());
    assert_eq!(try_at(&mut client, BOB, &["f"], open(OREAD)), Err(ERR_EXCL.into()));
    client.refused(walk(10, 12, &[]), ERR_OPEN);
    client.ok(T::Clunk { fid: 10 });
    assert_eq!(try_at(&mut client, BOB, &["f"], open(OWRITE | OTRUNC)), denied());
    client.ok(T::Open { fid: 11, mode: OREAD });
    assert_eq!(client.read(11, 0, 10), b"data");

    put(&mut client, &["log"], "ann", "ann", DMAPPEND | 0o622);
    client.walk(DAN, 13, &["log"]);
    client.ok(T::Open { fid: 13, mode: OWRITE | OTRUNC });
    client.write(13, 0, b"one");
    assert_eq!(try_at(&mut client, DAN, &["log"], open(OWRITE | OTRUNC)), Ok(()));
    assert_eq!(look(&mut client, &["log"]).5, 3);
}

#[test]
fn a_file_that_is_taken_later_goes_on_for_who_has_it() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "ann", 0o666);
    for fid in [10, 11] {
        client.walk(BOB, fid, &["f"]);
        client.ok(T::Open { fid, mode: ORDWR });
    }
    let taken = wstat(Stat { mode: DMEXCL | 0o666, ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["f"], taken), Ok(()));
    client.write(10, 0, b"x");
    client.write(11, 1, b"y");
    client.ok(T::Clunk { fid: 10 });
    assert_eq!(try_at(&mut client, ANN, &["f"], open(OREAD)), Err(ERR_EXCL.into()));
    client.ok(T::Clunk { fid: 11 });
    assert_eq!(try_at(&mut client, ANN, &["f"], open(OREAD)), Ok(()));
}

#[test]
fn remove_on_close_has_its_right_from_the_open() {
    let mut client = new_client();
    put(&mut client, &["d"], "ann", "dev", DMDIR | 0o775);
    for (name, fid) in [("a", 10), ("b", 11), ("c", 12)] {
        put(&mut client, &["d", name], "ann", "ann", 0o666);
        client.walk(BOB, fid, &["d", name]);
    }
    assert_eq!(try_at(&mut client, DAN, &["d", "a"], open(OREAD | ORCLOSE)), denied());
    client.ok(T::Open { fid: 10, mode: OREAD | ORCLOSE });
    client.ok(T::Open { fid: 11, mode: OREAD | ORCLOSE });
    client.ok(T::Open { fid: 12, mode: ORDWR });
    set(&mut client, &["d", "a"], Stat { name: "moved", ..KEEP });
    put(&mut client, &["d", "a"], "ann", "ann", 0o666);
    set(&mut client, &["d"], Stat { mode: DMDIR | 0o755, ..KEEP });
    client.ok(T::Clunk { fid: 10 });
    client.ok(T::Remove { fid: 11 });
    client.refused(T::Remove { fid: 12 }, ERR_PERM);
    client.refused(T::Clunk { fid: 12 }, fileserver::ERR_NOFID);
    assert_eq!(steps(&mut client, ANN, &["d", "moved"]), Ok(1));
    assert_eq!(steps(&mut client, ANN, &["d", "b"]), Ok(1));
    assert_eq!(steps(&mut client, ANN, &["d", "a"]), Ok(2));
    assert_eq!(steps(&mut client, ANN, &["d", "c"]), Ok(2));
}

fn create(name: &'static str, perm: u32, mode: u8) -> impl Fn(u32) -> T<'static> {
    move |fid| T::Create { fid, name, perm, mode }
}

#[test]
fn a_create_needs_write_in_the_directory_and_nothing_else() {
    let mut client = new_client();
    put(&mut client, &["shut"], "ann", "dev", DMDIR | 0o755);
    put(&mut client, &["team"], "ann", "dev", DMDIR | 0o775);
    put(&mut client, &["drop"], "ann", "top", DMDIR | 0o752);
    put(&mut client, &["shut", "there"], "ann", "dev", 0o666);
    for (dir, granted) in [("shut", vec![ANN]), ("team", vec![ANN, BOB]), ("drop", vec![])] {
        for user in NONE..=ZED {
            let made = try_at(&mut client, user, &[dir], create("n", 0o666, OREAD | ORCLOSE));
            let is_granted = granted.contains(&user) || dir == "drop";
            assert_eq!(made, if is_granted { Ok(()) } else { denied() }, "{dir} {user}");
        }
    }
    assert_eq!(try_at(&mut client, BOB, &["shut"], create("there", 0, OREAD)), denied());
    let there = try_at(&mut client, ANN, &["shut"], create("there", 0, OREAD));
    assert_eq!(there, Err(ERR_EXISTS.into()));
    let in_file = try_at(&mut client, ANN, &["shut", "there"], create("n", 0, OREAD));
    assert_eq!(in_file, Err(ERR_NOTDIR.into()));
    let written = try_at(&mut client, ANN, &["shut"], create("n", DMDIR | 0o755, OWRITE));
    assert_eq!(written, Err(ERR_ISDIR.into()));
    for name in ["", ".", "..", "a/b", "a\nb"] {
        assert!(try_at(&mut client, ANN, &["shut"], create(name, 0, OREAD)).is_err());
    }
    for perm in [0o1000, 0o2000, 0o4000, 1 << 27, 1 << 28] {
        assert!(try_at(&mut client, ANN, &["shut"], create("n", perm, OREAD)).is_err());
        let set = try_at(&mut client, ANN, &["shut", "there"], wstat(Stat { mode: perm, ..KEEP }));
        assert!(set.is_err());
    }

    client.walk(BOB, 10, &["shut"]);
    client.refused(create("n", 0, OREAD)(10), ERR_PERM);
    assert_eq!(client.walk(10, 11, &["there"]).len(), 1);
    assert_eq!(steps(&mut client, ANN, &["shut", "n"]), Ok(1));
}

#[test]
fn a_new_file_has_its_maker_and_the_group_and_limits_of_its_directory() {
    let mut client = new_client();
    put(&mut client, &["d"], "ann", "top", DMDIR | 0o752);
    put(&mut client, &["m"], "eve", "all", DMDIR | 0o750);
    client.walk(NONE, 10, &["d"]);
    client.ok(create("n", 0, ORDWR)(10));
    client.write(10, 0, b"x");
    let made = look(&mut client, &["d", "n"]);
    assert_eq!((&*made.0, &*made.1, made.3), ("none", "top", 0));
    for (name, perm, want) in [("f", 0o777, 0o751), ("e", DMDIR | 0o777, DMDIR | 0o750)] {
        assert_eq!(try_at(&mut client, EVE, &["m"], create(name, perm, OREAD)), Ok(()));
        let made = look(&mut client, &["m", name]);
        assert_eq!((&*made.0, &*made.1, made.3), ("eve", "all", want));
    }
    let bits = DMAPPEND | DMEXCL | DMTMP;
    client.walk(EVE, 11, &["m"]);
    client.ok(create("x", bits | 0o600, OREAD)(11));
    assert_eq!(look(&mut client, &["m", "x"]).3, bits | 0o600);
    assert_eq!(try_at(&mut client, EVE, &["m", "x"], open(OREAD)), Err(ERR_EXCL.into()));
}

#[test]
fn a_remove_asks_the_directory_and_not_the_file() {
    let mut client = new_client();
    let remove = |fid| T::Remove { fid };
    put(&mut client, &["shut"], "ann", "dev", DMDIR | 0o755);
    put(&mut client, &["team"], "ann", "dev", DMDIR | 0o775);
    put(&mut client, &["shut", "f"], "bob", "bob", 0o666);
    put(&mut client, &["shut", "full"], "bob", "bob", DMDIR | 0o777);
    put(&mut client, &["shut", "full", "f"], "bob", "bob", 0o666);
    for user in [NONE, BOB, CAT, DAN, EVE, ZED] {
        assert_eq!(try_at(&mut client, user, &["shut", "f"], remove), denied());
        assert_eq!(try_at(&mut client, user, &["shut", "full"], remove), denied());
    }
    let full = try_at(&mut client, ANN, &["shut", "full"], remove);
    assert_eq!(full, Err(ERR_NOTEMPTY.into()));
    client.walk(ANN, 12, &["shut", "f"]);
    assert_eq!(try_at(&mut client, ANN, &["shut", "f"], remove), Ok(()));
    client.refused(remove(12), fileserver::ERR_GONE);
    client.refused(T::Clunk { fid: 12 }, fileserver::ERR_NOFID);

    put(&mut client, &["team", "f"], "eve", "eve", 0);
    assert_eq!(try_at(&mut client, CAT, &["team", "f"], remove), denied());
    assert_eq!(try_at(&mut client, BOB, &["team", "f"], remove), Ok(()));
    client.ok(T::Attach { fid: 13, afid: NOFID, uname: "bob", aname: "" });
    client.refused(remove(13), ERR_PERM);
    client.refused(T::Clunk { fid: 13 }, fileserver::ERR_NOFID);
    client.refused(remove(ANN), ERR_ROOT);
}

/// Each change to `f`, which is `ann`'s with the group `dev` and the mode 660 in a directory of
/// theirs with 755, and who is granted it.  What is refused changes nothing.
#[test]
fn a_wstat_needs_the_right_to_each_change() {
    let all = vec![NONE, ANN, BOB, CAT, DAN, EVE, ZED];
    let cases = [
        (Stat { length: 0, ..KEEP }, vec![ANN, BOB]),
        (Stat { mode: 0o600, ..KEEP }, vec![ANN, CAT]),
        (Stat { mode: DMAPPEND | DMTMP | 0o660, ..KEEP }, vec![ANN, CAT]),
        (Stat { mtime: 77, ..KEEP }, vec![ANN, CAT]),
        (Stat { name: "new", ..KEEP }, vec![ANN]),
        (Stat { gid: "ann", ..KEEP }, vec![ANN]),
        (Stat { gid: "all", ..KEEP }, vec![]),
        (Stat { gid: "top", ..KEEP }, vec![ANN, CAT]),
        (Stat { gid: "nogroup", ..KEEP }, vec![]),
        (Stat { gid: "none", ..KEEP }, vec![]),
        (Stat { mode: 0o600, length: 0, ..KEEP }, vec![ANN]),
        (Stat { mode: 0o600, name: "new", ..KEEP }, vec![ANN]),
        (Stat { mode: 0o640, gid: "top", ..KEEP }, vec![ANN, CAT]),
        (Stat { length: 0, mtime: 77, ..KEEP }, vec![ANN]),
        (Stat { uid: "bob", ..KEEP }, vec![]),
        (Stat { muid: "bob", ..KEEP }, vec![]),
        (Stat { atime: 77, ..KEEP }, vec![]),
        (Stat { qid: Qid { path: 1, version: 2, ty: 3 }, ..KEEP }, vec![]),
        (Stat { mode: DMDIR | 0o660, ..KEEP }, vec![]),
        (Stat { mode: 0o600, name: "there", ..KEEP }, vec![]),
        (Stat { ty: 77, dev: 78, ..KEEP }, all.clone()),
        (Stat { gid: "dev", uid: "ann", mode: 0o660, name: "f", length: 4, ..KEEP }, all.clone()),
        (KEEP, all),
    ];
    for (stat, granted) in cases {
        for user in NONE..=ZED {
            let mut client = new_client();
            put(&mut client, &["there"], "ann", "dev", 0o660);
            put(&mut client, &["f"], "ann", "dev", 0o660);
            set(&mut client, &["f"], Stat { length: 4, ..KEEP });
            let before = look(&mut client, &["f"]);
            client.walk(user, TRY, &["f"]);
            let result = ask(&mut client, T::Wstat { fid: TRY, stat });
            assert_eq!(result.is_ok(), granted.contains(&user), "{stat:?} {user}: {result:?}");
            if result.is_err() || granted.len() == USERS.len() {
                assert_eq!(look(&mut client, &["f"]), before, "{stat:?} {user}");
            }
        }
    }
}

#[test]
fn a_wstat_goes_by_the_file_as_it_was() {
    let mut client = new_client();
    put(&mut client, &["shut"], "ann", "ann", 0);
    put(&mut client, &["open"], "ann", "ann", 0o600);
    for name in ["shut", "open"] {
        set(&mut client, &[name], Stat { length: 4, ..KEEP });
    }
    let opened = wstat(Stat { mode: 0o600, length: 0, ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["shut"], opened), denied());
    let after = look(&mut client, &["shut"]);
    assert_eq!((after.3, after.5), (0, 4));
    let closed = wstat(Stat { mode: 0, length: 0, ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["open"], closed), Ok(()));
    let after = look(&mut client, &["open"]);
    assert_eq!((after.3, after.5), (0, 0));

    put(&mut client, &["f"], "ann", "ann", 0o666);
    set(&mut client, &["f"], Stat { length: 4, ..KEEP });
    set(&mut client, &["f"], Stat { mtime: 100, ..KEEP });
    client.time.set(200);
    let both = wstat(Stat { length: 0, mtime: 100, ..KEEP });
    assert_eq!(try_at(&mut client, BOB, &["f"], &both), denied());
    assert_eq!(try_at(&mut client, BOB, &["f"], wstat(Stat { mtime: 100, ..KEEP })), Ok(()));
    assert_eq!(try_at(&mut client, ANN, &["f"], &both), Ok(()));
    let after = look(&mut client, &["f"]);
    assert_eq!((after.4, after.5), (100, 0));
    client.walk(BOB, 10, &["f"]);
    client.ok(T::Open { fid: 10, mode: OWRITE });
    set(&mut client, &["f"], Stat { mode: 0o644, ..KEEP });
    client.write(10, 0, b"x");
    client.refused(T::Wstat { fid: 10, stat: Stat { length: 0, ..KEEP } }, ERR_PERM);
}

#[test]
fn a_leader_gives_a_file_only_from_and_to_a_group_they_lead() {
    let mut client = new_client();
    let to_dev = Stat { gid: "dev", ..KEEP };
    for user in [CAT, BOB, DAN] {
        put(&mut client, &["f"], "ann", "all", 0o660);
        assert_eq!(try_at(&mut client, user, &["f"], wstat(to_dev)), denied());
        let mode = wstat(Stat { mode: 0o600, ..KEEP });
        let want = if user == CAT { denied() } else { Ok(()) };
        assert_eq!(try_at(&mut client, user, &["f"], mode), want);
        set(&mut client, &["f"], Stat { name: ["x", "y", "z"][user as usize % 3], ..KEEP });
    }
    put(&mut client, &["f"], "ann", "all", 0o660);
    assert_eq!(try_at(&mut client, ANN, &["f"], wstat(to_dev)), Ok(()));
}

/// Neither a file that is taken nor one that is gone from its directory has other rules.
#[test]
fn an_open_file_is_changed_as_any_other() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "dev", DMEXCL | 0o664);
    client.walk(BOB, 10, &["f"]);
    client.ok(T::Open { fid: 10, mode: OWRITE });
    client.write(10, 0, b"four");
    assert_eq!(steps(&mut client, DAN, &["f"]), Ok(1));
    client.walk(DAN, 11, &["f"]);
    assert_eq!(client.stat(11).2, 4);
    assert_eq!(try_at(&mut client, CAT, &["f"], wstat(Stat { mode: 0o664, ..KEEP })), Ok(()));
    let taken = wstat(Stat { mode: DMEXCL | 0o664, ..KEEP });
    assert_eq!(try_at(&mut client, CAT, &["f"], &taken), Ok(()));
    client.walk(CAT, 12, &["f"]);
    client.walk(ANN, 13, &["f"]);
    assert_eq!(try_at(&mut client, ANN, &["f"], |fid| T::Remove { fid }), Ok(()));
    client.refused(T::Wstat { fid: 10, stat: Stat { mode: 0o600, ..KEEP } }, ERR_PERM);
    client.ok(T::Wstat { fid: 10, stat: Stat { length: 1, ..KEEP } });
    client.ok(T::Wstat { fid: 12, stat: Stat { mode: 0o600, mtime: 7, ..KEEP } });
    client.refused(T::Wstat { fid: 13, stat: Stat { name: "g", ..KEEP } }, fileserver::ERR_GONE);
}

/// `none` gains nothing by a line, and one's own name is a group without one.
#[test]
fn names_that_no_line_can_change() {
    let mut client = new_client();
    let lines = "none:none:none:none\ndev:dev:none:none,bob\n";
    client.server.set_groups(Groups::new(lines).unwrap());
    put(&mut client, &["f"], "zed", "dev", 0o060);
    assert_eq!(who_opens(&mut client, &["f"], OREAD), [BOB, ZED]);
    assert_eq!(try_at(&mut client, NONE, &["f"], wstat(Stat { mode: 0, ..KEEP })), denied());
    assert_eq!(try_at(&mut client, ZED, &["f"], wstat(Stat { gid: "zed", ..KEEP })), Ok(()));
    assert_eq!(look(&mut client, &["f"]).1, "zed");
}

/// With the checks off a change reads the disk no more than it has to, however many files the
/// directory has.
#[test]
fn a_change_does_not_read_the_whole_directory() {
    let disk = Disk::formatted(BLOCKS);
    let mut client = Client::new(disk.mount());
    let files = if cfg!(miri) { 40 } else { 400 };
    (0..files).for_each(|at| client.file(&format!("{at}"), b""));
    client.walk(NONE, 10, &[&format!("{}", files - 1)]);
    let most = 10;
    for stat in [KEEP, Stat { mode: 0o600, ..KEEP }, Stat { mtime: 5, gid: "dev", ..KEEP }] {
        disk.0.borrow_mut().reads_left = most;
        client.ok(T::Wstat { fid: 10, stat });
        disk.mend();
    }
}

#[test]
fn what_is_refused_to_all_is_refused_without_checks_too() {
    let mut client = new_client();
    put(&mut client, &["log"], "none", "none", DMAPPEND | 0o666);
    put(&mut client, &["f"], "none", "none", 0o666);
    set(&mut client, &["f"], Stat { length: 4, ..KEEP });
    let mtime = wstat(Stat { mtime: 5, ..KEEP });
    for request in [&mtime, &wstat(Stat { mode: 0, ..KEEP }), &wstat(Stat { gid: "zed", ..KEEP })] {
        assert_eq!(try_at(&mut client, NONE, &["f"], request), denied());
    }
    assert_eq!(try_at(&mut client, NONE, &["f"], wstat(Stat { length: 0, ..KEEP })), Ok(()));
    let longer = wstat(Stat { length: 1, ..KEEP });
    for has_checks in [true, false] {
        client.server.set_checks(has_checks);
        assert_eq!(try_at(&mut client, ANN, &["log"], &longer), Err(ERR_APPEND.into()));
        let same = wstat(Stat { length: 0, ..KEEP });
        assert_eq!(try_at(&mut client, ZED, &["log"], same), Ok(()));
        assert_eq!(try_at(&mut client, ZED, &[], wstat(Stat { name: "/", ..KEEP })), Ok(()));
        assert!(try_at(&mut client, ANN, &[], wstat(Stat { name: "r", ..KEEP })).is_err());
        assert!(try_at(&mut client, ANN, &[], wstat(Stat { length: 1, ..KEEP })).is_err());
        assert!(try_at(&mut client, ANN, &[], open(OEXEC)).is_err());
    }
    let atime = wstat(Stat { atime: 9, ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["f"], atime), Err(ERR_FIXED.into()));
    let given = wstat(Stat { uid: "new", gid: "other", muid: "third", ..KEEP });
    assert_eq!(try_at(&mut client, ZED, &["f"], given), Ok(()));
    let after = look(&mut client, &["f"]);
    assert_eq!((&*after.0, &*after.1, &*after.2), ("new", "other", "third"));
}

#[test]
fn a_stat_sent_back_whole_changes_nothing() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "dev", 0o644);
    let before = look(&mut client, &["f"]);
    client.walk(ZED, 10, &["f"]);
    let reply = client.ask(T::Stat { fid: 10 });
    let R::Stat { stat } = R::decode(&reply).unwrap().1 else { panic!() };
    client.ok(T::Wstat { fid: 10, stat: Stat { ty: b'M'.into(), dev: 3, ..stat } });
    assert_eq!(look(&mut client, &["f"]), before);
}

#[test]
fn a_directorys_length_is_none_whatever_it_holds() {
    let mut client = new_client();
    put(&mut client, &["d"], "ann", "dev", DMDIR | 0o775);
    put(&mut client, &["d", "f"], "ann", "dev", 0o666);
    let before = look(&mut client, &["d"]);
    for has_checks in [true, false] {
        client.server.set_checks(has_checks);
        client.walk(ANN, 10, &["d"]);
        let reply = client.ask(T::Stat { fid: 10 });
        let R::Stat { stat } = R::decode(&reply).unwrap().1 else { panic!() };
        assert_eq!(stat.length, 0);
        client.ok(T::Wstat { fid: 10, stat });
        client.ok(T::Wstat { fid: 10, stat: Stat { length: 0, ..KEEP } });
        client.refused(T::Wstat { fid: 10, stat: Stat { length: 4096, ..KEEP } }, ERR_ISDIR);
        client.ok(T::Clunk { fid: 10 });
    }
    assert_eq!(look(&mut client, &["d"]), before);
}

#[test]
fn a_given_muid_stays_with_a_new_time() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "dev", 0o666);
    assert_eq!(try_at(&mut client, BOB, &["f"], open(OWRITE | OTRUNC)), Ok(()));
    let both = |mtime| wstat(Stat { mtime, muid: "bob", ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["f"], both(7)), Ok(()));
    assert_eq!(look(&mut client, &["f"]).2, "ann");
    client.server.set_checks(false);
    let given = wstat(Stat { muid: "bob", ..KEEP });
    assert_eq!(try_at(&mut client, ZED, &["f"], given), Ok(()));
    assert_eq!(try_at(&mut client, ZED, &["f"], both(8)), Ok(()));
    assert_eq!(look(&mut client, &["f"]).2, "bob");
}

#[test]
fn who_changed_a_file_last_goes_with_its_time() {
    let mut client = new_client();
    put(&mut client, &["d"], "ann", "dev", DMDIR | 0o775);
    put(&mut client, &["d", "f"], "ann", "dev", 0o666);
    let muid = |client: &mut Disks, path: &[&str]| look(client, path).2;
    let mode = wstat(Stat { mode: 0o664, ..KEEP });
    let group = wstat(Stat { gid: "top", ..KEEP });
    client.walk(BOB, 10, &["d", "f"]);
    client.ok(T::Open { fid: 10, mode: OWRITE });
    client.write(10, 0, b"x");
    assert_eq!(muid(&mut client, &["d", "f"]), "bob");
    assert_eq!(try_at(&mut client, CAT, &["d", "f"], mode), Ok(()));
    assert_eq!(muid(&mut client, &["d", "f"]), "bob");
    let mtime = wstat(Stat { mtime: 9, ..KEEP });
    assert_eq!(try_at(&mut client, CAT, &["d", "f"], mtime), Ok(()));
    assert_eq!(muid(&mut client, &["d", "f"]), "cat");
    client.write(10, 0, b"");
    assert_eq!(muid(&mut client, &["d", "f"]), "cat");
    assert_eq!(try_at(&mut client, BOB, &["d", "f"], open(OWRITE | OTRUNC)), Ok(()));
    assert_eq!(muid(&mut client, &["d", "f"]), "bob");
    assert_eq!(try_at(&mut client, CAT, &["d", "f"], wstat(Stat { mtime: 9, ..KEEP })), Ok(()));
    assert_eq!(try_at(&mut client, ANN, &["d", "f"], group), Ok(()));
    assert_eq!(muid(&mut client, &["d", "f"]), "cat");
    let length = wstat(Stat { length: 1, ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["d", "f"], length), Ok(()));
    assert_eq!(muid(&mut client, &["d", "f"]), "ann");

    assert_eq!(try_at(&mut client, BOB, &["d"], create("n", 0, OREAD)), Ok(()));
    assert_eq!(muid(&mut client, &["d"]), "bob");
    let name = wstat(Stat { name: "o", ..KEEP });
    assert_eq!(try_at(&mut client, ANN, &["d", "n"], name), Ok(()));
    assert_eq!(muid(&mut client, &["d"]), "ann");
    assert_eq!(try_at(&mut client, BOB, &["d", "o"], |fid| T::Remove { fid }), Ok(()));
    assert_eq!(muid(&mut client, &["d"]), "bob");
}

/// Who mounts after `/adm/users` has changed goes by what it says then.
#[test]
fn the_groups_change_with_their_file() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "new", 0o060);
    put(&mut client, &["adm"], "adm", "adm", DMDIR | 0o755);
    put(&mut client, &["adm", "users"], "adm", "adm", 0o644);
    assert_eq!(try_at(&mut client, CAT, &["f"], open(OREAD)), denied());
    unchecked(&mut client, |client| {
        client.walk(NONE, SETUP, &["adm", "users"]);
        client.ok(T::Open { fid: SETUP, mode: OWRITE });
        client.write(SETUP, 0, b"7:new::cat\n");
        client.ok(T::Clunk { fid: SETUP });
    });
    set(&mut client, &["adm", "users"], Stat { muid: "adm", ..KEEP });
    assert_eq!(try_at(&mut client, CAT, &["f"], open(OREAD)), denied());
    client.ok(T::Attach { fid: 40, afid: NOFID, uname: "bob", aname: "" });
    assert_eq!(try_at(&mut client, CAT, &["f"], open(OREAD)), Ok(()));
}

/// A user is listed by a line of their own, not as a member or a leader, nor in a remark.
#[test]
fn users_have_lines_of_their_own() {
    let groups = Groups::new("#0:eve:eve:\n1:adm:cat:bob\n2:ann\nbob:3\n").unwrap();
    let listed = ["adm", "ann", "3", "eve", "cat", "bob", ""].map(|name| groups.has_line(name));
    assert_eq!(listed, [true, true, true, false, false, false, false]);
}

/// Anybody who gets to a file may ask that it be brought to the disk.
#[test]
fn a_wstat_that_changes_nothing_needs_no_permission() {
    let mut client = new_client();
    put(&mut client, &["f"], "ann", "dev", 0);
    for user in NONE..=ZED {
        assert_eq!(try_at(&mut client, user, &["f"], wstat(KEEP)), Ok(()), "{user}");
    }
}

/// One user gets half of the open files, all together three quarters, and the owner of the root the rest.
/// What is let go of can be had again.
#[test]
fn nobody_takes_all_open_files() {
    let mut client = new_client();
    let names: Vec<String> = (0..NOPEN).map(|index| format!("f{index}")).collect();
    for name in &names {
        put(&mut client, &[name], "ann", "dev", 0o666);
    }
    let mut next = 0;
    let mut take = |client: &mut Disks, user, count| {
        for _ in 0..count {
            let fid = 1000 + next as u32;
            client.walk(user, fid, &[&names[next]]);
            client.ok(T::Open { fid, mode: OREAD });
            next += 1;
        }
    };
    let full = Err(ERR_MANYOPEN.into());
    take(&mut client, BOB, NOPEN / 2);
    assert_eq!(try_at(&mut client, BOB, &["f0"], open(OREAD)), full);
    take(&mut client, CAT, NOPEN / 4);
    for user in [NONE, BOB, CAT, DAN] {
        assert_eq!(try_at(&mut client, user, &["f0"], open(OREAD)), full, "{user}");
    }
    take(&mut client, ANN, NOPEN / 4);
    client.ok(T::Clunk { fid: 1000 });
    assert_eq!(try_at(&mut client, BOB, &["f1"], open(OREAD)), Ok(()));
    assert_eq!(try_at(&mut client, DAN, &["f1"], open(OREAD)), Ok(()));
}

/// So it is with the fids.  With the checks off anybody may have all.
#[test]
fn nobody_takes_all_fids() {
    let mut client = new_client();
    let mut fids = 1000..;
    let mut take = |client: &mut Disks, user| {
        let walk = |newfid| T::Walk { fid: user, newfid, names: Default::default() };
        let refused = |client: &mut Disks, fid| ask(client, walk(fid)).err();
        let count = fids.by_ref().take_while(|&fid| refused(client, fid).is_none()).count();
        assert_eq!(refused(client, 999), Some(ERR_TOOMANY.into()));
        count
    };
    let others = USERS.len() - 1;
    assert_eq!(take(&mut client, BOB), NFID / 2 - 1);
    assert_eq!(take(&mut client, CAT), NFID / 4 - (others - 1));
    assert_eq!(take(&mut client, DAN), 0);
    assert_eq!(take(&mut client, ANN), NFID / 4 - 1);
    client.ok(T::Version { msize: 8192, version: "9P2000" });
    client.server.set_checks(false);
    client.ok(T::Attach { fid: BOB, afid: NOFID, uname: "bob", aname: "" });
    assert_eq!(take(&mut client, BOB), NFID - 1);
}
