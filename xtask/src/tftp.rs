//! A read-only TFTP server, just enough for a network bootloader.
//!
//! It implements read requests in octet mode (RFC 1350) with the `blksize`
//! and `tsize` options (RFC 2347, 2348 and 2349).  `netascii` and `mail`
//! modes are refused, and so is every write.  TFTP has no authentication, so
//! every packet is treated as hostile: requests are answered only if a
//! [`Filter`] accepts their source, and only for files [`resolve`] accepts.

use std::{
    fs::{self, File},
    io::{self, ErrorKind, Read},
    net::{IpAddr, Ipv4Addr, SocketAddr, UdpSocket},
    path::{Path, PathBuf},
    str::FromStr,
    sync::{Arc, Mutex},
    thread,
    time::{Duration, Instant},
};

/// The well-known TFTP port.
pub const PORT: u16 = 69;

const MAX_REQUEST: usize = 512;
const MAX_NAME: usize = 255;
const MIN_BLOCK: usize = 8;
const DEFAULT_BLOCK: usize = 512;
/// The largest block whose packet fits in one Ethernet frame, with room to
/// spare for IP options.
const MAX_BLOCK: usize = 1428;
const MAX_BLOCKS: u64 = u16::MAX as u64;
const HEADER: usize = 4;

const MAX_TRANSFERS: usize = 4;
const MAX_STRANGERS: usize = 16;
const RETRIES: usize = 5;
const RETRY_AFTER: Duration = Duration::from_secs(1);
const TRANSFER_LIMIT: Duration = Duration::from_secs(60);

const RRQ: u16 = 1;
const WRQ: u16 = 2;
const DATA: u16 = 3;
const ACK: u16 = 4;
const ERROR: u16 = 5;
const OACK: u16 = 6;

/// Receives one line, without a newline, for each event worth reporting.
pub type Log = Arc<dyn Fn(&str) + Send + Sync>;

/// The server's own address and the prefix length of the network it is on,
/// written `192.168.42.1/24`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Network {
    host: Ipv4Addr,
    prefix: u32,
}

impl Network {
    /// The server's own address.
    pub fn host(&self) -> Ipv4Addr {
        self.host
    }

    /// Whether `address` can belong to a host on this network, which excludes
    /// the network and broadcast addresses.
    fn has_host(&self, address: Ipv4Addr) -> bool {
        let mask = u32::MAX << (32 - self.prefix);
        let (host, address) = (self.host.to_bits(), address.to_bits());
        address & mask == host & mask && address & !mask != 0 && address & !mask != !mask
    }
}

impl FromStr for Network {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, String> {
        let (host, prefix) =
            s.split_once('/').ok_or("expected <ipv4>/<prefix-len>, such as 192.168.42.1/24")?;
        let host: Ipv4Addr = host.parse().map_err(|_| "not an IPv4 address")?;
        let prefix = prefix.parse().map_err(|_| "the prefix length is not a number")?;
        if !(8..=30).contains(&prefix) {
            return Err("the prefix length must be from 8 to 30".into());
        }
        let network = Self { host, prefix };
        if host.is_unspecified() || host.is_multicast() || !network.has_host(host) {
            return Err("give the address of this host, not of the network".into());
        }
        Ok(network)
    }
}

/// Decides which source addresses are answered.
#[derive(Clone, Copy, Debug)]
pub struct Filter {
    network: Network,
    client: Option<Ipv4Addr>,
}

impl Filter {
    /// Accepts the other hosts on `network`, or only `client` if it is given.
    pub fn new(network: Network, client: Option<Ipv4Addr>) -> Result<Self, String> {
        let filter = Self { network, client };
        match client {
            Some(client) if !filter.allows(client.into()) => {
                Err(format!("{client} is not another host on the served network"))
            }
            _ => Ok(filter),
        }
    }

    fn allows(&self, source: IpAddr) -> bool {
        let IpAddr::V4(source) = source else { return false };
        self.network.has_host(source)
            && source != self.network.host
            && self.client.is_none_or(|client| client == source)
    }
}

/// Why a requested file is not served.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Refusal {
    NotFound,
    AccessViolation,
}

impl Refusal {
    fn code(self) -> u16 {
        match self {
            Refusal::NotFound => 1,
            Refusal::AccessViolation => 2,
        }
    }

    fn message(self) -> &'static str {
        match self {
            Refusal::NotFound => "not found",
            Refusal::AccessViolation => "access violation",
        }
    }
}

/// Maps a requested name to a regular file inside `root`, which must be
/// canonical.
///
/// One leading `/` means the root: the Pi's firmware asks for some files both
/// with it and without.
///
/// A name that breaks the rules is an access violation.  A well-formed name
/// that leads to nothing, to a directory or out of the root is not found, so
/// the answer says nothing about files outside the root.
pub fn resolve(root: &Path, name: &[u8]) -> Result<PathBuf, Refusal> {
    let name = std::str::from_utf8(name).map_err(|_| Refusal::AccessViolation)?;
    if name.len() > MAX_NAME {
        return Err(Refusal::AccessViolation);
    }
    let name = name.strip_prefix('/').unwrap_or(name);
    if !name.split('/').all(valid_component) {
        return Err(Refusal::AccessViolation);
    }
    let path = fs::canonicalize(root.join(name)).map_err(|_| Refusal::NotFound)?;
    if path.starts_with(root) && path.is_file() { Ok(path) } else { Err(Refusal::NotFound) }
}

fn valid_component(component: &str) -> bool {
    !matches!(component, "" | "." | "..")
        && component.bytes().all(|b| b.is_ascii_alphanumeric() || b"._-+".contains(&b))
}

/// A read or write request, borrowed from its packet.
#[derive(Debug, PartialEq)]
struct Request<'a> {
    write: bool,
    name: &'a [u8],
    octet: bool,
    block_size: Option<usize>,
    wants_size: bool,
}

impl<'a> Request<'a> {
    /// Parses a request, or returns `None` if it is not one.  Options that
    /// are unknown, invalid or cut short are ignored.
    fn parse(packet: &'a [u8]) -> Option<Self> {
        if packet.len() > MAX_REQUEST {
            return None;
        }
        let (opcode, rest) = packet.split_first_chunk()?;
        let write = match u16::from_be_bytes(*opcode) {
            RRQ => false,
            WRQ => true,
            _ => return None,
        };
        let (name, rest) = split_field(rest)?;
        let (mode, mut rest) = split_field(rest)?;
        let octet = mode.eq_ignore_ascii_case(b"octet");
        let mut request = Self { write, name, octet, block_size: None, wants_size: false };
        while let Some((option, tail)) = split_field(rest) {
            let Some((value, tail)) = split_field(tail) else { break };
            if option.eq_ignore_ascii_case(b"blksize") {
                request.block_size = request.block_size.or(parse_block_size(value));
            } else if option.eq_ignore_ascii_case(b"tsize") {
                request.wants_size = true;
            }
            rest = tail;
        }
        Some(request)
    }
}

/// Splits off the bytes before the first NUL, and drops the NUL.
fn split_field(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = bytes.iter().position(|&b| b == 0)?;
    Some((&bytes[..end], &bytes[end + 1..]))
}

/// The block size to use for a requested one.  Sizes over the maximum are
/// lowered to it.  Sizes under the protocol's minimum are invalid, since the
/// server may not answer with more than was asked for.
fn parse_block_size(value: &[u8]) -> Option<usize> {
    if value.is_empty() || !value.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let size = value.iter().fold(0usize, |size, digit| {
        size.saturating_mul(10).saturating_add(usize::from(digit - b'0'))
    });
    (size >= MIN_BLOCK).then_some(size.min(MAX_BLOCK))
}

/// A client's answer during a transfer.
#[derive(Debug, PartialEq)]
enum Reply {
    Ack(u16),
    Error(u16),
}

impl Reply {
    fn parse(packet: &[u8]) -> Option<Self> {
        let (opcode, rest) = packet.split_first_chunk()?;
        let (value, _) = rest.split_first_chunk()?;
        let value = u16::from_be_bytes(*value);
        match u16::from_be_bytes(*opcode) {
            ACK => Some(Reply::Ack(value)),
            ERROR => Some(Reply::Error(value)),
            _ => None,
        }
    }
}

fn error_packet(code: u16, message: &str) -> Vec<u8> {
    let mut packet = [ERROR.to_be_bytes(), code.to_be_bytes()].concat();
    packet.extend_from_slice(message.as_bytes());
    packet.push(0);
    packet
}

/// The option acknowledgement, or `None` if no known option was asked for.
fn option_packet(request: &Request, length: u64) -> Option<Vec<u8>> {
    let mut packet = OACK.to_be_bytes().to_vec();
    if let Some(size) = request.block_size {
        packet.extend_from_slice(format!("blksize\0{size}\0").as_bytes());
    }
    if request.wants_size {
        packet.extend_from_slice(format!("tsize\0{length}\0").as_bytes());
    }
    (packet.len() > 2).then_some(packet)
}

type Slot = Option<(SocketAddr, Vec<u8>)>;

/// The transfers in flight, by client endpoint and file name.
#[derive(Default)]
struct Slots(Mutex<[Slot; MAX_TRANSFERS]>);

/// The result of asking for a transfer slot.
enum Claim {
    Granted(SlotGuard),
    Duplicate,
    Full,
}

impl Slots {
    fn claim(self: &Arc<Self>, client: SocketAddr, name: &[u8]) -> Claim {
        let mut slots = self.0.lock().unwrap();
        if slots.iter().flatten().any(|(c, n)| *c == client && n == name) {
            return Claim::Duplicate;
        }
        let Some(index) = slots.iter().position(Option::is_none) else { return Claim::Full };
        slots[index] = Some((client, name.to_vec()));
        Claim::Granted(SlotGuard { slots: self.clone(), index })
    }
}

/// Holds a transfer slot until dropped.
struct SlotGuard {
    slots: Arc<Slots>,
    index: usize,
}

impl Drop for SlotGuard {
    fn drop(&mut self) {
        self.slots.0.lock().unwrap()[self.index] = None;
    }
}

/// Refused source addresses that have been reported, up to a fixed number.
#[derive(Default)]
struct Strangers([Option<IpAddr>; MAX_STRANGERS]);

impl Strangers {
    /// Whether this source should be reported: it is new and there is room
    /// to remember it.
    fn is_news(&mut self, source: IpAddr) -> bool {
        if self.0.contains(&Some(source)) {
            return false;
        }
        match self.0.iter_mut().find(|slot| slot.is_none()) {
            Some(slot) => {
                *slot = Some(source);
                true
            }
            None => false,
        }
    }
}

/// One file on its way to one client.  The socket is connected to the
/// client, so the kernel discards packets from anyone else.
struct Transfer {
    socket: UdpSocket,
    file: File,
    length: u64,
    block_size: usize,
    options: Option<Vec<u8>>,
}

impl Transfer {
    /// Sends the file, and returns an account of what went wrong if it
    /// cannot.
    fn run(&mut self) -> Result<(), String> {
        let deadline = Instant::now() + TRANSFER_LIMIT;
        if let Some(options) = &self.options {
            self.exchange(options, 0, deadline)?;
        }
        let mut packet = [0; HEADER + MAX_BLOCK];
        packet[..2].copy_from_slice(&DATA.to_be_bytes());
        let mut left = self.length;
        for block in 1..=u16::MAX {
            let size = left.min(self.block_size as u64) as usize;
            let end = HEADER + size;
            packet[2..HEADER].copy_from_slice(&block.to_be_bytes());
            if let Err(e) = self.file.read_exact(&mut packet[HEADER..end]) {
                let _ = self.socket.send(&error_packet(0, "read failed"));
                return Err(format!("read failed: {e}"));
            }
            self.exchange(&packet[..end], block, deadline)?;
            left -= size as u64;
            if size < self.block_size {
                return Ok(());
            }
        }
        Err("too many blocks".into())
    }

    /// Sends a packet until the client acknowledges `block`.  Other packets
    /// neither trigger a retransmission nor extend the wait.
    fn exchange(&self, packet: &[u8], block: u16, deadline: Instant) -> Result<(), String> {
        let mut reply = [0; MAX_REQUEST];
        for _ in 0..=RETRIES {
            self.socket.send(packet).map_err(|e| format!("send failed: {e}"))?;
            let resend = deadline.min(Instant::now() + RETRY_AFTER);
            loop {
                let wait = resend.saturating_duration_since(Instant::now());
                if wait.is_zero() {
                    break;
                }
                self.socket.set_read_timeout(Some(wait)).map_err(|e| e.to_string())?;
                match self.socket.recv(&mut reply) {
                    Ok(n) => match Reply::parse(&reply[..n]) {
                        Some(Reply::Ack(acked)) if acked == block => return Ok(()),
                        Some(Reply::Error(code)) => {
                            return Err(format!("client stopped with error {code}"));
                        }
                        _ => {}
                    },
                    Err(e) if is_transient(&e) => {}
                    Err(e) => return Err(format!("receive failed: {e}")),
                }
            }
            if Instant::now() >= deadline {
                return Err("took too long".into());
            }
        }
        Err("client stopped answering".into())
    }
}

fn is_transient(e: &io::Error) -> bool {
    matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::TimedOut | ErrorKind::Interrupted)
}

/// The listening server.
pub struct Server {
    listener: UdpSocket,
    address: Ipv4Addr,
    filter: Filter,
    root: PathBuf,
    slots: Arc<Slots>,
    log: Log,
}

impl Server {
    /// Listens on `address`, which is also the address transfers are sent
    /// from.  `root` must be canonical.
    ///
    /// Falls back to the wildcard address in two cases: macOS lets an
    /// unprivileged process have a low port only there, and an interface
    /// whose link is down may not have its address yet.
    pub fn bind(
        address: Ipv4Addr,
        port: u16,
        filter: Filter,
        root: PathBuf,
        log: Log,
    ) -> Result<Self, String> {
        let listener = UdpSocket::bind((address, port)).or_else(|e| {
            let reason = match e.kind() {
                ErrorKind::PermissionDenied => format!("may not listen on {address} alone"),
                ErrorKind::AddrNotAvailable => format!("no interface has {address} yet"),
                _ => return Err(e),
            };
            let listener = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, port))?;
            log(&format!(
                "{reason}: listening on all interfaces, and filtering requests by source address"
            ));
            Ok(listener)
        });
        let listener = listener.map_err(|e| bind_error(address, port, &e))?;
        Ok(Self { listener, address, filter, root, slots: Arc::default(), log })
    }

    /// Answers requests until the listening socket fails.
    pub fn run(&self) -> io::Error {
        let mut strangers = Strangers::default();
        let mut packet = [0; MAX_REQUEST + 1];
        loop {
            let (length, client) = match self.listener.recv_from(&mut packet) {
                Ok(received) => received,
                Err(e) if is_transient(&e) => continue,
                Err(e) => return e,
            };
            if self.filter.allows(client.ip()) {
                self.handle(&packet[..length], client);
            } else if strangers.is_news(client.ip()) {
                (self.log)(&format!("{}: ignored, not a host being served", client.ip()));
            }
        }
    }

    /// Answers one request from a source the filter accepted.
    fn handle(&self, packet: &[u8], client: SocketAddr) {
        let Some(request) = Request::parse(packet) else {
            (self.log)(&format!("{}: ignored a malformed request", client.ip()));
            return;
        };
        let subject = format!("{} {}", client.ip(), request.name.escape_ascii());
        let outcome = if request.write {
            self.refuse(client, Refusal::AccessViolation.code(), "writing is not allowed")
        } else if !request.octet {
            self.refuse(client, 0, "only octet mode is supported")
        } else {
            match resolve(&self.root, request.name) {
                Ok(path) => self.start(&request, &path, client, &subject),
                Err(refusal) => self.refuse(client, refusal.code(), refusal.message()),
            }
        };
        if let Err(problem) = outcome {
            (self.log)(&format!("{subject}: {problem}"));
        }
    }

    /// Starts a transfer on its own thread, which reports how it ended.
    fn start(
        &self,
        request: &Request,
        path: &Path,
        client: SocketAddr,
        subject: &str,
    ) -> Result<(), String> {
        let guard = match self.slots.claim(client, request.name) {
            Claim::Granted(guard) => guard,
            Claim::Duplicate => return Ok(()),
            Claim::Full => return Err("ignored, too many transfers".into()),
        };
        let opened = File::open(path).and_then(|file| Ok((file.metadata()?, file)));
        let (length, file) = match opened {
            Ok((metadata, file)) if metadata.is_file() => (metadata.len(), file),
            _ => {
                let refusal = Refusal::NotFound;
                return self.refuse(client, refusal.code(), refusal.message());
            }
        };
        let block_size = request.block_size.unwrap_or(DEFAULT_BLOCK);
        if length / block_size as u64 >= MAX_BLOCKS {
            return self.refuse(client, 0, "file too large for this block size");
        }
        let options = option_packet(request, length);
        let socket = self.connect(client)?;
        let mut transfer = Transfer { socket, file, length, block_size, options };
        let (log, subject) = (self.log.clone(), subject.to_owned());
        thread::Builder::new()
            .spawn(move || {
                let result = transfer.run();
                drop(guard);
                match result {
                    Ok(()) => log(&format!("{subject}: sent {length} bytes")),
                    Err(problem) => log(&format!("{subject}: {problem}")),
                }
            })
            .map(|_| ())
            .map_err(|e| format!("cannot start a transfer: {e}"))
    }

    /// Sends an ERROR packet, and returns its message as the outcome.
    fn refuse(&self, client: SocketAddr, code: u16, message: &str) -> Result<(), String> {
        self.connect(client)?
            .send(&error_packet(code, message))
            .map_err(|e| format!("{message} (reply failed: {e})"))?;
        Err(message.into())
    }

    /// A new socket that exchanges packets only with `client`.
    fn connect(&self, client: SocketAddr) -> Result<UdpSocket, String> {
        UdpSocket::bind((self.address, 0))
            .and_then(|socket| socket.connect(client).map(|()| socket))
            .map_err(|e| format!("cannot answer from {}: {e}", self.address))
    }
}

fn bind_error(address: Ipv4Addr, port: u16, e: &io::Error) -> String {
    let advice = match e.kind() {
        ErrorKind::PermissionDenied => {
            "On Linux, allow it with `sysctl net.ipv4.ip_unprivileged_port_start=69`, \
             or give the binary CAP_NET_BIND_SERVICE."
        }
        ErrorKind::AddrInUse => {
            "Another TFTP server may hold the port. On macOS, Internet Sharing does: turn it off."
        }
        _ => "Check that the address belongs to this host.",
    };
    format!("cannot listen on UDP port {port} for {address}: {e}\n{advice}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;
    use std::{os::unix::fs::symlink, sync::mpsc};

    const LOCALHOST: Ipv4Addr = Ipv4Addr::LOCALHOST;

    fn network(s: &str) -> Network {
        s.parse().unwrap()
    }

    #[test]
    fn network_syntax() {
        assert_eq!(network("192.168.42.1/24").host(), Ipv4Addr::new(192, 168, 42, 1));
        for bad in [
            "",
            "192.168.42.1",
            "192.168.42.1/",
            "192.168.42.1/x",
            "192.168.42.1/-1",
            "192.168.42.1/0",
            "192.168.42.1/7",
            "192.168.42.1/31",
            "192.168.42.1/33",
            "192.168.42.0/24",
            "192.168.42.255/24",
            "0.0.0.0/8",
            "224.0.0.1/24",
            "::1/24",
            "host/24",
        ] {
            assert!(bad.parse::<Network>().is_err(), "{bad}");
        }
    }

    #[test]
    fn filter_accepts_only_other_hosts_on_the_network() {
        let filter = Filter::new(network("192.168.42.1/24"), None).unwrap();
        let allows = |s: &str| filter.allows(s.parse().unwrap());
        assert!(allows("192.168.42.2"));
        assert!(allows("192.168.42.254"));
        for bad in [
            "192.168.42.1",
            "192.168.42.0",
            "192.168.42.255",
            "192.168.43.2",
            "10.0.0.1",
            "127.0.0.1",
            "0.0.0.0",
            "255.255.255.255",
            "::ffff:192.168.42.2",
            "::1",
        ] {
            assert!(!allows(bad), "{bad}");
        }
    }

    #[test]
    fn filter_with_a_client_accepts_only_it() {
        let network = network("192.168.42.1/24");
        let filter = Filter::new(network, Some(Ipv4Addr::new(192, 168, 42, 2))).unwrap();
        assert!(filter.allows("192.168.42.2".parse().unwrap()));
        assert!(!filter.allows("192.168.42.3".parse().unwrap()));
        assert!(Filter::new(network, Some(Ipv4Addr::new(192, 168, 43, 2))).is_err());
        assert!(Filter::new(network, Some(network.host())).is_err());
    }

    #[test]
    fn strangers_are_reported_once_and_bounded() {
        let mut strangers = Strangers::default();
        let address = |n: usize| IpAddr::from([10, 0, 0, n as u8]);
        for n in 0..MAX_STRANGERS {
            assert!(strangers.is_news(address(n)));
            assert!(!strangers.is_news(address(n)));
        }
        assert!(!strangers.is_news(address(MAX_STRANGERS)));
        assert!(!strangers.is_news(address(0)));
    }

    #[test]
    fn resolve_finds_files_in_the_root() {
        let dir = TestDir::new("resolve-ok");
        fs::create_dir(dir.path().join("overlays")).unwrap();
        fs::write(dir.path().join("config.txt"), "x").unwrap();
        fs::write(dir.path().join("overlays/a_b-c+d.dtb"), "x").unwrap();
        symlink("config.txt", dir.path().join("inside")).unwrap();
        for name in ["config.txt", "overlays/a_b-c+d.dtb"] {
            assert_eq!(resolve(dir.path(), name.as_bytes()), Ok(dir.path().join(name)));
            let rooted = format!("/{name}");
            assert_eq!(resolve(dir.path(), rooted.as_bytes()), Ok(dir.path().join(name)));
        }
        assert_eq!(resolve(dir.path(), b"inside"), Ok(dir.path().join("config.txt")));
    }

    #[test]
    fn resolve_refuses_bad_names() {
        let dir = TestDir::new("resolve-bad");
        fs::write(dir.path().join("config.txt"), "x").unwrap();
        let long = "a".repeat(MAX_NAME + 1);
        for name in [
            &b""[..],
            b".",
            b"..",
            b"../config.txt",
            b"a/../config.txt",
            b"./config.txt",
            b"/",
            b"//config.txt",
            b"/../config.txt",
            b"/./config.txt",
            b"a//b",
            b"config.txt/",
            b"..\\config.txt",
            b"a\\b",
            b"C:config.txt",
            b"config.txt\0",
            b"con\0fig.txt",
            b"config txt",
            b"config.txt\n",
            b"\x1b[2J",
            b"~",
            b"\xff\xfe",
            "caf\u{e9}".as_bytes(),
            long.as_bytes(),
        ] {
            let result = resolve(dir.path(), name);
            assert_eq!(result, Err(Refusal::AccessViolation), "{}", name.escape_ascii());
        }
    }

    #[test]
    fn resolve_does_not_find_directories_or_escapes() {
        let outside = TestDir::new("resolve-outside");
        fs::write(outside.path().join("secret"), "x").unwrap();
        let dir = TestDir::new("resolve-escape");
        fs::create_dir(dir.path().join("sub")).unwrap();
        symlink(outside.path().join("secret"), dir.path().join("file")).unwrap();
        symlink(outside.path(), dir.path().join("dir")).unwrap();
        symlink("/nonexistent", dir.path().join("dangling")).unwrap();
        for name in [
            "sub",
            "file",
            "dir/secret",
            "dangling",
            "missing",
            "sub/missing",
            "/file",
            "/etc/passwd",
        ] {
            assert_eq!(resolve(dir.path(), name.as_bytes()), Err(Refusal::NotFound), "{name}");
        }
        let longest = "a".repeat(MAX_NAME);
        assert_eq!(resolve(dir.path(), longest.as_bytes()), Err(Refusal::NotFound));
    }

    const FULL_REQUEST: &[u8] = b"\0\x01config.txt\0octet\0blksize\x001024\0tsize\x000\0";

    #[test]
    fn parses_requests() {
        let request = Request::parse(FULL_REQUEST).unwrap();
        assert_eq!(
            request,
            Request {
                write: false,
                name: b"config.txt",
                octet: true,
                block_size: Some(1024),
                wants_size: true,
            }
        );
        let request = Request::parse(b"\0\x02f\0NetASCII\0").unwrap();
        assert!(request.write && !request.octet);
        let request = Request::parse(b"\0\x01f\0OCTET\0windowsize\x004\0BLKSIZE\x00512\0").unwrap();
        assert!(request.octet && !request.wants_size);
        assert_eq!(request.block_size, Some(512));
    }

    #[test]
    fn clamps_block_sizes() {
        for (value, size) in [
            (&b"8"[..], Some(8)),
            (b"1428", Some(1428)),
            (b"1429", Some(1428)),
            (b"65464", Some(1428)),
            (b"99999999999999999999999999999999", Some(1428)),
            (b"0", None),
            (b"7", None),
            (b"", None),
            (b"-1", None),
            (b"+512", None),
            (b"5x", None),
            (b"\xff", None),
        ] {
            assert_eq!(parse_block_size(value), size, "{}", value.escape_ascii());
        }
    }

    #[test]
    fn malformed_packets_do_not_panic() {
        let mode_end = b"\0\x01config.txt\0octet\0".len();
        for end in 0..=FULL_REQUEST.len() {
            let parsed = Request::parse(&FULL_REQUEST[..end]);
            assert_eq!(parsed.is_some(), end >= mode_end, "prefix of {end}");
            Reply::parse(&FULL_REQUEST[..end]);
        }
        for bad in [
            &b"\0\0f\0octet\0"[..],
            b"\0\x03f\0octet\0",
            b"\0\x04\0\x01",
            b"\xff\xfff\0octet\0",
            b"\0\x01f",
            b"\0\x01foctet",
            b"\0\x01f\0octet",
        ] {
            assert_eq!(Request::parse(bad), None, "{}", bad.escape_ascii());
        }
        for odd in [
            &b"\0\x01f\0octet\0blksize"[..],
            b"\0\x01f\0octet\0blksize\0",
            b"\0\x01f\0octet\0blksize\0\0",
            b"\0\x01f\0octet\0blksize\x00512",
            b"\0\x01f\0octet\0\0\0\0",
            b"\0\x01\0\0",
        ] {
            assert_eq!(Request::parse(odd).unwrap().block_size, None, "{}", odd.escape_ascii());
        }
        for fill in 0..=u8::MAX {
            for length in 0..64 {
                let mut packet = vec![fill; length];
                Request::parse(&packet);
                Reply::parse(&packet);
                packet.splice(0..0, RRQ.to_be_bytes());
                Request::parse(&packet);
            }
        }
    }

    #[test]
    fn oversized_requests_are_dropped() {
        let mut packet = b"\0\x01f\0octet\0".to_vec();
        packet.resize(MAX_REQUEST, 0);
        assert!(Request::parse(&packet).is_some());
        packet.push(0);
        assert_eq!(Request::parse(&packet), None);
    }

    #[test]
    fn slots_are_bounded_and_reused() {
        let slots = Arc::new(Slots::default());
        let client = |port| SocketAddr::from((LOCALHOST, port));
        let mut guards = Vec::new();
        for port in 1..=MAX_TRANSFERS as u16 {
            let Claim::Granted(guard) = slots.claim(client(port), b"f") else { panic!() };
            guards.push(guard);
        }
        assert!(matches!(slots.claim(client(1), b"f"), Claim::Duplicate));
        assert!(matches!(slots.claim(client(9), b"f"), Claim::Full));
        guards.pop();
        assert!(matches!(slots.claim(client(9), b"f"), Claim::Granted(_)));
    }

    /// A server on an ephemeral loopback port.  Its filter is for another
    /// loopback address, so that 127.0.0.1 counts as a client.
    struct Fixture {
        dir: TestDir,
        server: SocketAddr,
        lines: mpsc::Receiver<String>,
    }

    impl Fixture {
        fn new(name: &str) -> Self {
            Self::with_filter(name, Filter::new(network("127.0.0.9/8"), None).unwrap())
        }

        fn with_filter(name: &str, filter: Filter) -> Self {
            let dir = TestDir::new(name);
            let (sender, lines) = mpsc::channel();
            let log: Log = Arc::new(move |line: &str| {
                let _ = sender.send(line.to_owned());
            });
            let server = Server::bind(LOCALHOST, 0, filter, dir.path().into(), log).unwrap();
            let address = server.listener.local_addr().unwrap();
            thread::spawn(move || server.run());
            Self { dir, server: address, lines }
        }

        fn line(&self) -> String {
            self.lines.recv_timeout(Duration::from_secs(10)).unwrap()
        }

        fn client(&self) -> Client {
            let socket = UdpSocket::bind((LOCALHOST, 0)).unwrap();
            socket.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
            Client { socket, server: self.server, transfer: None }
        }
    }

    struct Client {
        socket: UdpSocket,
        server: SocketAddr,
        transfer: Option<SocketAddr>,
    }

    impl Client {
        fn request(&self, packet: &[u8]) {
            self.socket.send_to(packet, self.server).unwrap();
        }

        fn receive(&mut self) -> Vec<u8> {
            let mut packet = [0; 2048];
            let (length, from) = self.socket.recv_from(&mut packet).unwrap();
            assert_ne!(from, self.server);
            assert_eq!(*self.transfer.get_or_insert(from), from);
            packet[..length].to_vec()
        }

        fn ack(&self, block: u16) {
            let packet = [ACK.to_be_bytes(), block.to_be_bytes()].concat();
            self.socket.send_to(&packet, self.transfer.unwrap()).unwrap();
        }

        /// Receives DATA packets up to the short one, and returns the
        /// contents and the number of blocks.
        fn fetch(&mut self, block_size: usize) -> (Vec<u8>, u16) {
            let mut contents = Vec::new();
            for block in 1.. {
                let packet = self.receive();
                assert_eq!(packet[..2], DATA.to_be_bytes());
                assert_eq!(packet[2..4], u16::to_be_bytes(block));
                contents.extend_from_slice(&packet[4..]);
                self.ack(block);
                if packet.len() - 4 < block_size {
                    return (contents, block);
                }
            }
            unreachable!()
        }

        fn is_ignored(&self) -> bool {
            self.socket.set_read_timeout(Some(Duration::from_millis(300))).unwrap();
            self.socket.recv(&mut [0; 16]).is_err()
        }
    }

    fn pattern(length: usize) -> Vec<u8> {
        (0..length).map(|i| (i * 7 + i / 256) as u8).collect()
    }

    #[test]
    fn serves_a_file_without_options() {
        let fixture = Fixture::new("plain");
        let contents = pattern(1300);
        fs::write(fixture.dir.path().join("f"), &contents).unwrap();
        let mut client = fixture.client();
        client.request(b"\0\x01f\0octet\0");
        assert_eq!(client.fetch(512), (contents, 3));
        assert_eq!(fixture.line(), "127.0.0.1 f: sent 1300 bytes");
    }

    #[test]
    fn serves_a_file_with_options() {
        let fixture = Fixture::new("options");
        let contents = pattern(5000);
        fs::write(fixture.dir.path().join("f"), &contents).unwrap();
        let mut client = fixture.client();
        client.request(b"\0\x01f\0octet\0blksize\x001468\0windowsize\x008\0tsize\x000\0");
        assert_eq!(client.receive(), b"\0\x06blksize\x001428\0tsize\x005000\0");
        client.ack(0);
        assert_eq!(client.fetch(1428), (contents, 4));
    }

    #[test]
    fn ends_an_exact_multiple_with_an_empty_block() {
        let fixture = Fixture::new("multiple");
        fs::write(fixture.dir.path().join("f"), pattern(1024)).unwrap();
        fs::write(fixture.dir.path().join("empty"), "").unwrap();
        let mut client = fixture.client();
        client.request(b"\0\x01f\0octet\0");
        assert_eq!(client.fetch(512), (pattern(1024), 3));
        let mut client = fixture.client();
        client.request(b"\0\x01empty\0octet\0");
        assert_eq!(client.fetch(512), (Vec::new(), 1));
    }

    #[test]
    fn retransmits_when_an_ack_is_lost() {
        let fixture = Fixture::new("lost-ack");
        fs::write(fixture.dir.path().join("f"), pattern(700)).unwrap();
        let mut client = fixture.client();
        client.request(b"\0\x01f\0octet\0");
        let first = client.receive();
        assert_eq!(client.receive(), first);
        client.ack(1);
        let second = client.receive();
        assert_eq!(second[2..4], [0, 2]);
        client.ack(1);
        assert_eq!(client.receive(), second);
        client.ack(2);
        assert_eq!(fixture.line(), "127.0.0.1 f: sent 700 bytes");
    }

    /// The server has both requests before the client answers.  One that it reads after the
    /// transfer has ended is a new one, so two that are only sent early say nothing.
    #[test]
    fn a_repeated_request_does_not_start_a_second_transfer() {
        let fixture = Fixture::new("duplicate");
        fs::write(fixture.dir.path().join("f"), pattern(600)).unwrap();
        let mut client = fixture.client();
        let address = client.socket.local_addr().unwrap();
        let filter = Filter::new(network("127.0.0.9/8"), None).unwrap();
        let root = fixture.dir.path().into();
        let server = Server::bind(LOCALHOST, 0, filter, root, Arc::new(|_| {})).unwrap();
        for _ in 0..2 {
            server.handle(b"\0\x01f\0octet\0", address);
        }
        assert_eq!(client.fetch(512), (pattern(600), 2));
        assert!(client.is_ignored());
    }

    #[test]
    fn a_client_error_ends_the_transfer() {
        let fixture = Fixture::new("client-error");
        fs::write(fixture.dir.path().join("f"), pattern(600)).unwrap();
        let mut client = fixture.client();
        client.request(b"\0\x01f\0octet\0tsize\x000\0");
        client.receive();
        client.socket.send_to(&error_packet(8, "no"), client.transfer.unwrap()).unwrap();
        assert_eq!(fixture.line(), "127.0.0.1 f: client stopped with error 8");
    }

    #[test]
    fn refuses_what_it_does_not_serve() {
        let fixture = Fixture::new("refusals");
        fs::write(fixture.dir.path().join("f"), "x").unwrap();
        let huge = File::create(fixture.dir.path().join("huge")).unwrap();
        huge.set_len(MAX_BLOCKS * 512).unwrap();
        for (request, code, line) in [
            (&b"\0\x01missing\0octet\0"[..], 1, "127.0.0.1 missing: not found"),
            (b"\0\x01../f\0octet\0", 2, "127.0.0.1 ../f: access violation"),
            (b"\0\x01\x1b[2J\0octet\0", 2, "127.0.0.1 \\x1b[2J: access violation"),
            (b"\0\x02new\0octet\0", 2, "127.0.0.1 new: writing is not allowed"),
            (b"\0\x02f\0octet\0", 2, "127.0.0.1 f: writing is not allowed"),
            (b"\0\x01f\0netascii\0", 0, "127.0.0.1 f: only octet mode is supported"),
            (b"\0\x01huge\0octet\0", 0, "127.0.0.1 huge: file too large for this block size"),
        ] {
            let mut client = fixture.client();
            client.request(request);
            assert_eq!(client.receive()[..4], [0, 5, 0, code]);
            assert_eq!(fixture.line(), line);
        }
        assert!(!fixture.dir.path().join("new").exists());
        assert_eq!(fs::read(fixture.dir.path().join("f")).unwrap(), b"x");
    }

    #[test]
    fn a_refused_source_gets_no_reply() {
        let filter = Filter::new(network("127.0.0.1/8"), None).unwrap();
        let fixture = Fixture::with_filter("stranger", filter);
        fs::write(fixture.dir.path().join("f"), "x").unwrap();
        let client = fixture.client();
        for request in [&b"\0\x01f\0octet\0"[..], b"\0\x01missing\0octet\0", b"\0\x02f\0octet\0"] {
            client.request(request);
        }
        assert!(client.is_ignored());
        assert_eq!(fixture.line(), "127.0.0.1: ignored, not a host being served");
        assert!(fixture.lines.try_recv().is_err());
    }
}
