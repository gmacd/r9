//! The plumber: `plumber [rules]` takes messages of this user's programs, and gives each to the
//! program that is to have it, or starts one, as the file of rules says.  That is `lib/plumbing` in
//! `$home`, or if there is none `/lib/plumb/basic`.  `plumb` sends a message.
//!
//! [`plumber`] says which files it has.  They are posted in `/srv` as `plumb.` and the user, for
//! mounts only, and with a number behind that when another user has the name.  A post of this user
//! whose plumber has ended is removed, and when one runs there can't be a second.  The command ends
//! when that is done, and the rest goes on without it.
//!
//! # The processes
//!
//! - The first has all of the state and waits for nothing but its pipe, so a file server that
//!   doesn't answer never holds it up.  [`processes`] has the others.
//! - One takes the requests for the files from the connection, and passes them on to that pipe.
//! - One at a time for each message, and four at most, looks at the files that rules ask for.
//! - One for each program that is started waits for its end, and another passes on to the log what
//!   it prints.
//!
//! The end of the first ends its connection with the next request, and what is mounted gives errors.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod processes;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use fileserver::LiveServer;
use libr9::{Clock, Error, File};
use plumber::{Action, Plumber};

use processes::{Event, Events, MSIZE, NS_PER_MS};

const RULES: &str = "/lib/plumb/basic";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let mut operands = flags.operands();
    let (rules, None) = (operands.next(), operands.next()) else { usage() };
    let rules = rules.map_or_else(default_rules, whole_path);
    let started = libr9::own_user().and_then(|user| {
        remove_ended()?;
        let (server, client) = File::pipe()?;
        let path = post(&client, &user)?;
        let started = processes::start_first(&server, || serve(&server, &user, &path, &rules));
        if started.is_err() {
            let _ = libr9::path_remove(&path);
        }
        started
    });
    if let Err(err) = started {
        libr9::fail("no plumber", err)
    }
}

fn default_rules() -> String {
    let mut value = [0; libr9::ENV_VALUE_MAX];
    let home =
        libr9::getenv("home", &mut value).ok().and_then(|home| core::str::from_utf8(home).ok());
    let own = home.map(|home| format!("{home}/lib/plumbing"));
    own.filter(|path| path.starts_with('/') && libr9::path_stat(path).is_ok())
        .unwrap_or_else(|| RULES.into())
}

fn whole_path(path: &str) -> String {
    if path.starts_with('/') {
        return path.into();
    }
    let dir = libr9::path_current().unwrap_or_else(|err| libr9::fail(".", err));
    format!("{}/{path}", dir.trim_end_matches('/'))
}

/// Remove this user's posts whose plumbers have ended, or fail if one runs.
fn remove_ended() -> Result<(), Error> {
    for path in libr9::plumber_posts()?.0 {
        if processes::is_served(&path)? {
            return Err(format!("{path} is there already").as_str().into());
        }
        libr9::path_remove(&path)?;
    }
    Ok(())
}

/// Post `client` by the first name that is free, and return its path.
fn post(client: &File, user: &str) -> Result<String, Error> {
    let name = format!("plumb.{user}");
    let path = format!("/srv/{name}");
    if libr9::path_stat(&path).is_err() && libr9::post_server(client, &name).is_ok() {
        return Ok(path);
    }
    let name = format!("{name}.{}", libr9::own_pid()?);
    libr9::post_server(client, &name)?;
    Ok(format!("/srv/{name}"))
}

/// Serve the files on `connection`, which is posted at `path`, until nobody can reach them.
fn serve(connection: &File, user: &str, path: &str, rules: &str) -> Result<(), Error> {
    let mut plumber = Plumber::new(user, Clock::open().now());
    let mut server = LiveServer::new(MSIZE);
    let mut events = Events::start(connection, path)?;
    let mut replies = Vec::new();
    let mut now = libr9::nsec() / NS_PER_MS;
    plumber.tick(now as u64);
    plumber.load(rules);
    loop {
        for action in plumber.actions() {
            match action {
                Action::Look(id) => events.look(id, &mut plumber),
                Action::Kill(id) => events.kill(id),
                Action::Run(id, args) => {
                    if let Err(err) = events.run(id, &args) {
                        plumber.ended(id, err.as_str());
                    }
                }
                Action::Show(text) => events.show(&text),
            }
        }
        server.answer(&mut plumber, &mut replies);
        processes::write_replies(connection, &mut replies)?;
        if plumber.is_busy() {
            continue;
        }
        let ms = plumber.until().map(|until| until.saturating_sub(now as u64).max(1));
        let event = events.next(ms)?;
        now = now.max(libr9::nsec() / NS_PER_MS);
        plumber.tick(now as u64);
        match event {
            Event::None => {}
            Event::Request(message) => server.request(message, &mut plumber, &mut replies)?,
            Event::Looked(id, answer) => plumber.looked(id, &answer),
            Event::Printed(text) => plumber.say(&String::from_utf8_lossy(text)),
            Event::Ended(id, status) => plumber.ended(id, &String::from_utf8_lossy(status)),
            Event::End => return Ok(()),
        }
    }
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("plumber [rules]")
}
