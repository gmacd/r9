//! Serves a netboot directory to a board, and follows the board's console.

use crate::{
    NETBOOT_KERNEL, Result,
    expect::{Answer, Matcher, Script, Verdict},
    terminal::{self, RawMode, Terminal},
    tftp::{self, Filter, Network, Server},
    uart,
};
use std::{
    env,
    fs::{self, File},
    io::{self, Read, Write},
    net::Ipv4Addr,
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};

/// The keys that make r9 reset the board: Ctrl-T twice, then `r`.
const RESET_KEYS: &[u8] = b"\x14\x14r";

/// What r9 prints when it gets them.
const RESET_ANSWER: &str = "console: resetting";

/// How long r9 may take to answer them.
const RESET_LIMIT: Duration = Duration::from_secs(5);

/// What r9 prints when it is up.
const READY_LINE: &str = "console: ready";

/// How long the board may take to boot the fallback kernel.  A hung r9 resets
/// itself after 15 seconds, and a boot takes about 25.
const FALLBACK_LIMIT: Duration = Duration::from_secs(120);

/// How often to ask for a reset until the board fetches the fallback kernel.
const FALLBACK_RETRY: Duration = Duration::from_secs(10);

/// How long the console is shown after a panic.
const AFTER_PANIC: Duration = Duration::from_secs(2);

/// The arguments of the `netboot` subcommand that concern serving.
pub fn args() -> [clap::Arg; 9] {
    [
        clap::arg!(--serve <network> "Serve the directory by TFTP, as this address/prefix length")
            .value_parser(clap::value_parser!(Network)),
        clap::arg!(--client <ipv4> "Serve only this address")
            .value_parser(clap::value_parser!(Ipv4Addr))
            .requires("serve"),
        clap::arg!(--uart <device> "Print the board's console from this serial device")
            .value_parser(clap::value_parser!(PathBuf))
            .requires("serve"),
        clap::arg!(--"uart-log" <path> "Raw console log (default: target/netboot-uart.log)")
            .value_parser(clap::value_parser!(PathBuf))
            .requires("uart"),
        clap::arg!(--expect <file> "Stop when these lines have appeared on the console")
            .value_parser(clap::value_parser!(PathBuf))
            .requires("uart"),
        clap::arg!(--timeout <seconds> "Time limit for --expect (default: 180)")
            .value_parser(clap::value_parser!(u32))
            .requires("expect"),
        clap::arg!(--fallback <kernel> "Leave the board running this kernel if --expect fails")
            .value_parser(clap::value_parser!(PathBuf))
            .requires("expect"),
        clap::arg!(--console "Send typed keys to the board; Ctrl-] exits")
            .requires("uart")
            .conflicts_with("expect"),
        clap::arg!(--reboot "Make the r9 that is running reset the board").requires("uart"),
    ]
}

/// A serial device to follow, and where to log its raw output.
struct Console {
    device: PathBuf,
    log: PathBuf,
}

/// Expected console output, and how long to wait for it.
struct Check {
    script: Script,
    limit: Duration,
}

/// A kernel to serve after a failed check, and whether it has been sent.  The
/// server's log is what tells, so it holds the line to look for.
struct Fallback {
    kernel: Vec<u8>,
    sent_line: Mutex<Option<String>>,
    sent: AtomicBool,
}

impl Fallback {
    /// Reads the kernel now, so that it may be the one served last time, which
    /// this run replaces.
    fn load(path: &Path) -> Result<Self> {
        let kernel = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if kernel.is_empty() {
            return Err(format!("{}: empty", path.display()).into());
        }
        Ok(Self { kernel, sent_line: Mutex::new(None), sent: AtomicBool::new(false) })
    }

    /// Replaces the kernel in `root`.  The rename leaves a transfer that is
    /// under way with the old file.
    fn install(&self, root: &Path) -> Result<()> {
        let new = root.join("fallback.tmp");
        fs::write(&new, &self.kernel)?;
        fs::rename(&new, root.join(NETBOOT_KERNEL))?;
        let line = format!("{NETBOOT_KERNEL}: sent {} bytes", self.kernel.len());
        *self.sent_line.lock().unwrap() = Some(line);
        Ok(())
    }

    /// Notes a line of the server's log.
    fn watch(&self, line: &str) {
        if self.sent_line.lock().unwrap().as_ref().is_some_and(|sent| line.ends_with(sent)) {
            self.sent.store(true, Ordering::Relaxed);
        }
    }

    fn sent(&self) -> bool {
        self.sent.load(Ordering::Relaxed)
    }
}

/// Serves a directory until interrupted, until the exit key is typed, or until
/// a console check is decided.
pub struct ServeStep {
    network: Network,
    filter: Filter,
    console: Option<Console>,
    check: Option<Check>,
    interactive: bool,
    reboot: bool,
    fallback: Option<Arc<Fallback>>,
}

impl ServeStep {
    /// Returns `None` if serving was not asked for.
    pub fn new(matches: &clap::ArgMatches, workspace: &Path) -> Result<Option<Self>> {
        let Some(&network) = matches.get_one::<Network>("serve") else { return Ok(None) };
        let filter = Filter::new(network, matches.get_one("client").copied())?;
        let console = matches.get_one::<PathBuf>("uart").map(|device| Console {
            device: device.clone(),
            log: matches
                .get_one::<PathBuf>("uart-log")
                .cloned()
                .unwrap_or_else(|| workspace.join("target/netboot-uart.log")),
        });
        if let Some(console) = &console {
            uart::check(&console.device)?;
        }
        let limit = matches.get_one::<u32>("timeout").copied().unwrap_or(180);
        let check = match matches.get_one::<PathBuf>("expect") {
            Some(path) => Some(Check {
                script: Script::load(path)?,
                limit: Duration::from_secs(limit.into()),
            }),
            None => None,
        };
        let interactive = matches.get_flag("console");
        if interactive {
            terminal::check_input()?;
        }
        let reboot = matches.get_flag("reboot");
        let fallback = match matches.get_one::<PathBuf>("fallback") {
            Some(path) => Some(Arc::new(Fallback::load(path)?)),
            None => None,
        };
        Ok(Some(Self { network, filter, console, check, interactive, reboot, fallback }))
    }

    /// Serves `root`, which must have passed [`check_root`].
    pub fn run(self, root: PathBuf) -> Result<()> {
        let mut console = match &self.console {
            Some(console) => {
                let device = uart::open(&console.device)?;
                check_log(&console.log, &root)?;
                let log = File::create(&console.log)
                    .map_err(|e| format!("{}: {e}", console.log.display()))?;
                Some((device, log))
            }
            None => None,
        };

        let _raw_mode = if self.interactive { Some(RawMode::enter()?) } else { None };
        let terminal = Arc::new(Terminal::new(self.interactive));
        let log = {
            let (terminal, fallback) = (terminal.clone(), self.fallback.clone());
            Arc::new(move |line: &str| {
                if let Some(fallback) = &fallback {
                    fallback.watch(line);
                }
                terminal.line(&format!("tftp: {line}"));
            })
        };
        let address = self.network.host();
        let server = Server::bind(address, tftp::PORT, self.filter, root.clone(), log)?;
        let exit_key = if self.interactive { "Ctrl-]" } else { "Ctrl-C" };
        terminal.line(&format!("tftp: serving as {address}, press {exit_key} to stop"));

        let (sender, events) = mpsc::sync_channel(16);
        if let Some((device, _)) = &console {
            let (device, sender) = (device.try_clone()?, sender.clone());
            thread::spawn(move || read_console(device, &sender));
        }
        if self.interactive {
            let sender = sender.clone();
            thread::spawn(move || read_keys(&sender));
        }
        thread::spawn(move || sender.send(Event::ServerStopped(server.run())));

        // Until r9 answers the reset keys, output comes from the old boot, and
        // the check must not see it.
        let mut reset = None;
        if self.reboot
            && let Some((device, _)) = &mut console
        {
            device.write_all(RESET_KEYS)?;
            reset = Some((Answer::new(RESET_ANSWER), Instant::now() + RESET_LIMIT));
        }

        let mut check = self.check.map(|c| (c.script, Instant::now() + c.limit));
        let result = loop {
            if reset.as_ref().is_some_and(|(_, end)| *end <= Instant::now()) {
                terminal.line("netboot: r9 did not answer the reset keys: power-cycle the board");
                reset = None;
            }
            let ends = [check.as_ref().map(|(_, end)| *end), reset.as_ref().map(|(_, end)| *end)];
            let wait = ends
                .into_iter()
                .flatten()
                .min()
                .map(|end| end.saturating_duration_since(Instant::now()));
            let event = match wait {
                Some(Duration::ZERO) => None,
                Some(wait) => events.recv_timeout(wait).ok(),
                None => Some(events.recv()?),
            };
            match (event, &mut console) {
                (Some(Event::Console(bytes)), Some((device, log))) => {
                    log.write_all(&bytes)?;
                    terminal.console(&bytes);
                    let bytes = match &mut reset {
                        Some((answer, _)) => match answer.feed(&bytes) {
                            Some(rest) => {
                                reset = None;
                                rest
                            }
                            None => continue,
                        },
                        None => &bytes,
                    };
                    if let Some((script, _)) = &mut check {
                        device.write_all(&script.feed(bytes))?;
                        if script.matcher.verdict() == Some(&Verdict::Panic) {
                            listen_on(&terminal, &events, log)?;
                        }
                        if script.matcher.verdict().is_some() {
                            break conclude(&terminal, &script.matcher);
                        }
                    }
                }
                (Some(Event::Keys(bytes)), Some((device, _))) => {
                    let (keys, exit) = terminal::typed(&bytes);
                    device.write_all(keys)?;
                    if exit {
                        terminal.fresh_line();
                        return Ok(());
                    }
                }
                (Some(Event::KeysClosed(e)), _) => {
                    terminal.fresh_line();
                    return Err(format!("lost the terminal: {e}").into());
                }
                (Some(Event::ConsoleClosed(e)), _) => {
                    terminal.fresh_line();
                    return Err(format!("lost the console: {e}").into());
                }
                (Some(Event::ServerStopped(e)), _) => {
                    terminal.fresh_line();
                    return Err(format!("the TFTP server stopped: {e}").into());
                }
                (_, _) => {
                    if let Some((script, end)) = &mut check
                        && *end <= Instant::now()
                    {
                        script.matcher.end_line();
                        break conclude(&terminal, &script.matcher);
                    }
                }
            }
        };

        if let (Err(e), Some(fallback), Some((device, log))) =
            (&result, &self.fallback, &mut console)
        {
            terminal.line(&e.to_string());
            fallback.install(&root)?;
            recover(&terminal, &events, device, log, fallback)?;
        }
        result
    }
}

/// Resets the board until it has booted the fallback kernel.  If r9 has hung,
/// the board's watchdog resets it instead.
fn recover(
    terminal: &Terminal,
    events: &mpsc::Receiver<Event>,
    device: &mut File,
    log: &mut File,
    fallback: &Fallback,
) -> Result<()> {
    terminal.line("netboot: booting the fallback kernel");
    let end = Instant::now() + FALLBACK_LIMIT;
    let mut retry = Instant::now();
    let mut ready = Answer::new(READY_LINE);
    while Instant::now() < end {
        if !fallback.sent() && retry <= Instant::now() {
            device.write_all(RESET_KEYS)?;
            retry = Instant::now() + FALLBACK_RETRY;
        }
        match events.recv_timeout(Duration::from_secs(1)) {
            Ok(Event::Console(bytes)) => {
                log.write_all(&bytes)?;
                terminal.console(&bytes);
                let mut rest = bytes.as_slice();
                while let Some(after) = ready.feed(rest) {
                    if fallback.sent() {
                        terminal.fresh_line();
                        terminal.line("netboot: the fallback kernel is running");
                        return Ok(());
                    }
                    ready = Answer::new(READY_LINE);
                    rest = after;
                }
            }
            Ok(Event::ConsoleClosed(e)) => return Err(format!("lost the console: {e}").into()),
            Ok(Event::ServerStopped(e)) => {
                return Err(format!("the TFTP server stopped: {e}").into());
            }
            Ok(Event::Keys(_) | Event::KeysClosed(_)) | Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(e) => return Err(e.into()),
        }
    }
    terminal.fresh_line();
    Err("netboot: the board did not boot the fallback kernel: power-cycle it".into())
}

/// Shows and logs what comes for [`AFTER_PANIC`] more, as the kernel prints its stack after the
/// message of a panic.
fn listen_on(terminal: &Terminal, events: &mpsc::Receiver<Event>, log: &mut File) -> Result<()> {
    let end = Instant::now() + AFTER_PANIC;
    while let Some(left) = end.checked_duration_since(Instant::now())
        && let Ok(event) = events.recv_timeout(left)
    {
        if let Event::Console(bytes) = event {
            log.write_all(&bytes)?;
            terminal.console(&bytes);
        }
    }
    Ok(())
}

/// Reports the result of a console check.  No verdict means it ran out of time.
fn conclude(terminal: &Terminal, matcher: &Matcher) -> Result<()> {
    terminal.fresh_line();
    let missing = matcher.missing().unwrap_or_default();
    match matcher.verdict() {
        Some(Verdict::Pass) => {
            terminal.line("netboot: ok");
            Ok(())
        }
        Some(Verdict::Panic) => Err(format!("netboot: panic, missing: {missing}").into()),
        Some(Verdict::Unwanted(text)) => {
            Err(format!("netboot: must not appear before {missing}: {text}").into())
        }
        Some(Verdict::Restart) => {
            Err(format!("netboot: the board reset, missing: {missing}").into())
        }
        None => Err(format!("netboot: timed out, missing: {missing}").into()),
    }
}

/// What the serving loop waits for.
enum Event {
    Console(Vec<u8>),
    ConsoleClosed(io::Error),
    Keys(Vec<u8>),
    KeysClosed(io::Error),
    ServerStopped(io::Error),
}

/// Passes on console output until the device fails or nobody listens.
fn read_console(device: File, events: &mpsc::SyncSender<Event>) {
    let e = forward(device, |bytes| events.send(Event::Console(bytes)).is_ok());
    let _ = events.send(Event::ConsoleClosed(e));
}

/// Passes on typed keys until the terminal fails or nobody listens.
fn read_keys(events: &mpsc::SyncSender<Event>) {
    let e = forward(io::stdin(), |bytes| events.send(Event::Keys(bytes)).is_ok());
    let _ = events.send(Event::KeysClosed(e));
}

/// Reads until the source fails or ends, or `send` returns false.
fn forward(mut source: impl Read, send: impl Fn(Vec<u8>) -> bool) -> io::Error {
    let mut buffer = [0; 1024];
    loop {
        match source.read(&mut buffer) {
            Ok(0) => return io::ErrorKind::UnexpectedEof.into(),
            Ok(n) if send(buffer[..n].to_vec()) => {}
            Ok(_) => return io::ErrorKind::BrokenPipe.into(),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return e,
        }
    }
}

/// Makes the directory for the console log, and refuses a log inside the
/// served directory, where any served host could fetch it.
fn check_log(log: &Path, root: &Path) -> Result<()> {
    let parent = match log.parent() {
        Some(parent) if !parent.as_os_str().is_empty() => parent,
        _ => Path::new("."),
    };
    fs::create_dir_all(parent)?;
    if fs::canonicalize(parent)?.starts_with(root) {
        return Err(format!(
            "{}: the console log may not be in the served directory",
            log.display()
        )
        .into());
    }
    Ok(())
}

/// The canonical form of a directory that may be served.  The root directory,
/// the home directory and the directories above it are refused.
pub fn check_root(dir: &Path) -> Result<PathBuf> {
    let root = fs::canonicalize(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    if !root.is_dir() {
        return Err(format!("{}: not a directory", dir.display()).into());
    }
    let home = env::home_dir().and_then(|home| fs::canonicalize(home).ok());
    if root.parent().is_none() || home.is_some_and(|home| home.starts_with(&root)) {
        return Err(
            format!("refusing to serve {}: use a directory of its own", dir.display()).into()
        );
    }
    Ok(root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fallback_is_installed_and_its_transfer_noticed() {
        let root = env::temp_dir().join(format!("r9-fallback-{}", std::process::id()));
        fs::create_dir_all(&root).unwrap();
        let served = root.join(NETBOOT_KERNEL);
        fs::write(&served, b"good").unwrap();
        let fallback = Fallback::load(&served).unwrap();
        fs::write(&served, b"tested").unwrap();

        fallback.watch("10.0.0.2 kernel_2712.img: sent 4 bytes");
        assert!(!fallback.sent());
        fallback.install(&root).unwrap();
        assert_eq!(fs::read(&served).unwrap(), b"good");
        fallback.watch("10.0.0.2 kernel_2712.img: sent 6 bytes");
        assert!(!fallback.sent());
        fallback.watch("10.0.0.2 kernel_2712.img: sent 4 bytes");
        assert!(fallback.sent());
        fs::remove_dir_all(&root).unwrap();
    }
    use crate::testdir::TestDir;
    use std::os::unix::fs::symlink;

    #[test]
    fn a_failed_check_names_the_text() {
        let conclusion = |output: &[u8]| {
            let mut matcher = Matcher::new("one\n!no\\0010\ntwo").unwrap();
            matcher.feed(output);
            conclude(&Terminal::new(false), &matcher).map_err(|e| e.to_string())
        };
        assert_eq!(conclusion(b"one\ntwo\n"), Ok(()));
        assert_eq!(
            conclusion(b"one\nno\x08\n"),
            Err("netboot: must not appear before two: no\\0010".into())
        );
        assert_eq!(conclusion(b"one\n"), Err("netboot: timed out, missing: two".into()));
    }

    #[test]
    fn check_root_refuses_broad_directories() {
        let dir = TestDir::new("root");
        assert_eq!(check_root(dir.path()).unwrap(), dir.path());
        let home = env::home_dir().unwrap();
        symlink("/", dir.path().join("link")).unwrap();
        fs::write(dir.path().join("file"), "").unwrap();
        for bad in [
            Path::new("/"),
            &home,
            home.parent().unwrap(),
            &dir.path().join("link"),
            &dir.path().join("file"),
            &dir.path().join("missing"),
        ] {
            assert!(check_root(bad).is_err(), "{}", bad.display());
        }
    }

    #[test]
    fn console_log_stays_out_of_the_served_directory() {
        let dir = TestDir::new("log");
        let root = dir.path().join("root");
        fs::create_dir_all(root.join("sub")).unwrap();
        symlink(&root, dir.path().join("link")).unwrap();
        assert!(check_log(&dir.path().join("uart.log"), &root).is_ok());
        assert!(check_log(&dir.path().join("new/uart.log"), &root).is_ok());
        for bad in ["root/uart.log", "root/sub/uart.log", "link/uart.log"] {
            assert!(check_log(&dir.path().join(bad), &root).is_err(), "{bad}");
        }
    }

    #[test]
    fn arguments_depend_on_each_other() {
        let parse =
            |line: &str| crate::netboot_command().try_get_matches_from(line.split(' ')).map(|_| ());
        assert!(parse("netboot --arch aarch64").is_ok());
        assert!(parse("netboot --serve 192.168.42.1/24 --client 192.168.42.2").is_ok());
        assert!(parse("netboot --serve 192.168.42.1/24 --uart u --expect e --timeout 9").is_ok());
        assert!(parse("netboot --serve 192.168.42.1/24 --uart u --console").is_ok());
        assert!(parse("netboot --serve 192.168.42.1/24 --uart u --console --reboot").is_ok());
        assert!(parse("netboot --serve 192.168.42.1/24 --uart u --expect e --reboot").is_ok());
        for bad in [
            "netboot --serve 192.168.42.1",
            "netboot --client 192.168.42.2",
            "netboot --uart u",
            "netboot --serve 192.168.42.1/24 --uart-log l",
            "netboot --serve 192.168.42.1/24 --console",
            "netboot --serve 192.168.42.1/24 --reboot",
            "netboot --serve 192.168.42.1/24 --uart u --console --expect e",
            "netboot --serve 192.168.42.1/24 --expect e",
            "netboot --serve 192.168.42.1/24 --uart u --timeout 9",
            "netboot --serve 192.168.42.1/24 --uart u --expect e --timeout -1",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
}
