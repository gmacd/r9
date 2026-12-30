# Networking: how systems do it, and a design for M22

Taken on 2026-12-30, for `../milestones/M22.md`. Facts come from manuals, papers, RFCs, datasheets and the
documentation of crates. No source code of any system was opened. A name in brackets is a source of section 1.
"Unverified" marks what is from memory, or was seen only in a search engine's extract. "Computed" marks our own sums.

## 1. Sources

| Short | Where it was read |
|---|---|
| ip(3) | https://9p.io/magic/man2html/3/ip |
| ether(3) | https://9p.io/magic/man2html/3/ether |
| tls(3) | https://9p.io/magic/man2html/3/tls |
| dial(2) | https://9p.io/magic/man2html/2/dial |
| factotum(4) | https://9p.io/magic/man2html/4/factotum |
| ndb(6), ndb(8) | https://9p.io/magic/man2html/6/ndb and https://9p.io/magic/man2html/8/ndb |
| listen(8), ipconfig(8) | https://9p.io/magic/man2html/8/listen and https://9p.io/magic/man2html/8/ipconfig |
| net | "The Organization of Networks in Plan 9", https://9p.io/sys/doc/net/net.html, table 1 from net.pdf beside it |
| il | "The IL Protocol", https://9p.io/sys/doc/il/il.html |
| cve | CVE-2026-9054, https://www.tenable.com/cve/CVE-2026-9054 |
| io-pkt | https://www.qnx.com/developers/docs/7.1/com.qnx.doc.core_networking/topic/overview.html and https://www.qnx.com/developers/docs/7.1/com.qnx.doc.neutrino.sys_arch/topic/net_Manager.html |
| io-sock | https://www.qnx.com/developers/docs/8.0/com.qnx.doc.neutrino.io_sock/topic/overview_Architecture_iosock.html |
| napi, af_xdp, scaling | https://docs.kernel.org/networking/napi.html, `af_xdp.html` and `scaling.html` beside it |
| zcrx | https://docs.kernel.org/networking/iou-zcrx.html (search extract) |
| bbr | https://www.ietf.org/archive/id/draft-ietf-ccwg-bbr-07.html (search extract) |
| ns3 | https://fuchsia.googlesource.com/fuchsia/+/main/src/connectivity/network/netstack3/docs/CORE_BINDINGS.md |
| smoltcp | README and CHANGELOG of https://github.com/smoltcp-rs/smoltcp, https://docs.rs/smoltcp/latest/smoltcp/ (0.14.0) |
| smoltcp-if, smoltcp-tcp | `iface/struct.Interface.html` and `socket/tcp/struct.Socket.html` under the same docs.rs path |
| redox | https://github.com/redox-os/netstack (search extract; the Redox book refused our reader) |
| snap | https://research.google/pubs/snap-a-microkernel-approach-to-host-networking/ (search extract), slides at https://sigops.org/s/conferences/sosp/2019/slides/marty.pdf |
| wg | https://www.wireguard.com/papers/wireguard.pdf |
| RFC n | https://www.rfc-editor.org/rfc/rfcn.txt |
| 6mops | https://datatracker.ietf.org/doc/html/draft-ietf-v6ops-6mops-12 (search extract) |
| virtio | https://docs.oasis-open.org/virtio/virtio/v1.2/csd01/virtio-v1.2-csd01.html |
| rp1 | https://datasheets.raspberrypi.com/rp1/rp1-peripherals.pdf, build 2023-11-07, chapter 7 |
| ug1087 | AMD's registers for the Cadence GEM of its Zynq UltraScale+, https://docs.amd.com/r/en-US/ug1087-zynq-ultrascale-registers/GEM-Module, and the pages of single registers beside it |
| am011 | https://docs.amd.com/r/en-US/am011-versal-acap-trm/RX-Descriptor-Words (search extract) |
| mchp-rx | Microchip's GMAC, the same family, https://onlinedocs.microchip.com/oxy/GUID-5474CCCD-F385-4AD7-9759-539BB1019357-en-US-10/GUID-7598067A-554B-41C9-851C-DDDC37B436BA.html |
| mchp-tx | https://onlinedocs.microchip.com/oxy/GUID-D4CAD149-CB72-498B-B8E7-7E8255593463-en-US-7/GUID-2542C53C-BE1E-4690-8AE1-E434067555ED.html (search extract) |
| mchp-phy | https://onlinedocs.microchip.com/oxy/GUID-2ACDA668-0A87-46A1-B7FC-9DC74A5461AD-en-US-3/GUID-0971157E-645B-45ED-B8FF-C7503B34541E.html |
| phy | https://www.broadcom.com/products/ethernet-connectivity/copper-phy/gigabitphy/bcm54213pe |
| qemu | the manual page of QEMU 10.2.1 on this host, and https://www.qemu.org/docs/master/system/devices/net.html |
| tree | `aarch64/lib/bcm2712-rpi-500.dtb` |
| pcie, usb | `../hardware/bcm2712-pcie.md`, `../hardware/rp1-usb.md` |

man.9front.org, fqa.9front.org and cat-v.org refuse automated readers. So what is said of 9front is unverified, but for the CVE.

## 2. What each system does

### Plan 9

- The kernel has the protocols. `ip` serves up to 16 independent stacks. Addresses are 16 bytes, with IPv4 mapped into IPv6 [ip(3)].
- Each protocol is a directory with `clone`, `stats` and a directory for each conversation: `ctl`, `data`, `listen`,
  `local`, `remote`, `status`, `err` [ip(3)].
- Opening `clone` reserves a conversation and gives its `ctl`. `connect addr!port` or `announce port` is written there. Opening
  `listen` blocks until a call comes, and gives the `ctl` of a new conversation [ip(3)].
- Stack-wide files: `ipifc` (interfaces), `arp`, `iproute`, `ipselftab`, `ndb` (1024 bytes for what DHCP found), `log` [ip(3)].
- UDP has a mode `headers`: each message starts with both addresses and ports, so that one file serves many peers [ip(3)].
- An Ethernet card is a device of its own, `#l`, with up to 8 conversations, each for one packet type. Type -1 gets a copy of
  all. Several on one type each get a copy. One write is one frame, and the source address is filled in [ether(3)].
- Name lookup is in user processes. A program writes `net!host!service` to `/net/cs` and reads lines of a clone file and an
  address, one for each way to get there. `cs` asks `/net/dns` [net] [ndb(8)]. `dial` tries each line until one works [net].
- `ndb` is text: `attr=value` pairs. What a host lacks is taken from the networks around it [ndb(6)].
- `listen` runs `/bin/service/tcp80` and the like for each call, as user `none` in a new name space, with the call as descriptors
  0 to 2. A second directory holds trusted services [listen(8)].
- `ipconfig` does DHCP in user space, writes `/net/ndb`, and stays to renew the lease [ipconfig(8)].
- `import` of another machine's `/net` makes that a gateway, with no code for it [net].
- About half of the kernel's 25,000 lines were network code [net]. On a 25 MHz MIPS a pipe moved 8.15 MB/s with 0.255 ms for a
  round trip, and IL over Ethernet 1.02 MB/s with 1.42 ms [net, table 1].
- IL kept the boundaries of 9P messages, which TCP doesn't. Its header is 18 bytes. It has no flow control, and relies on requests
  and replies to limit traffic [il].
- `tls` is a filter: a descriptor is given to it, and it has its own `data` and `hand`. The device does records only. The
  handshake is a program's [tls(3)]. Keys are with `factotum`, which speaks the authentication for the program over its file
  `rpc` [factotum(4)]. So neither needs anything of `/net` but plain files.

### 9front

- Kernel stack too. **In 2026 a TCP, IL, RUDP or GRE packet shorter than its header made the kernel panic** [cve]; that page's
  links lead to 9front's repository.
- IL is still there, by the same page. Address translation in the stack, better IPv6 configuration and modern TLS were added
  (unverified).

### QNX

- `io-pkt` is one user process, from the network drivers to the sockets. One thread for each CPU, and layer 2 is multi-threaded
  [io-pkt]. Its design follows NetBSD's stack, and the manual speaks of a zero-copy architecture without saying where [io-pkt].
- `io-sock` replaces it, with its services ported from FreeBSD. Drivers are libraries loaded into the process. A resource manager on
  top turns `open`, `read`, `write` and `ioctl` messages into calls of the stack [io-sock].
- Several `io-pkt` can run, each with its own hardware [io-pkt]. So layers inside the process don't pass messages: only the
  program's call crosses a boundary (our reading; no page says so).

### Linux

- NAPI: the first interrupt masks the device's interrupts, and a poll takes packets up to a budget. Interrupts come back when none
  is left. The poll can run in a kernel thread [napi].
- AF_XDP: a program and the kernel share memory cut into equal chunks, and four rings with one producer and one consumer each: fill, completion,
  receive, transmit. A flag tells when a system call is needed to wake the kernel. It has a copy mode for any driver [af_xdp].
- `io_uring` can receive into a program's memory without a copy. The card must split headers from data and steer flows [zcrx].
- Many queues: the card spreads flows by a hash over queues, one for each CPU [scaling].
- BBR models the path's rate and delay in place of reacting to loss. Version 3 is still an Internet-Draft, meant as Experimental [bbr].

### Recent work

- **Netstack3** (Fuchsia, Rust): `core` is `no_std`, platform-agnostic, with no `async` and no executor. `bindings` tie it to the
  system. Tests give the core a fake world, and are deterministic [ns3].
- **smoltcp**: section 4.
- **Redox**: the stack is a user program on smoltcp, and drivers are programs too [redox]. Its page doesn't give numbers.
- **Snap** (Google): the stack is a user process of single-threaded engines, updated without a reboot. The paper claims over 3 times the
  Gbit/s for each core of a kernel stack, for remote calls [snap]. It gets that with dedicated cores and shared memory, not with messages.
- **QUIC** is a transport over UDP with TLS 1.3 inside [RFC 9000]. A client's first datagram has at least 1200 bytes [RFC 9000]. To `/net` it
  is a user program or library above UDP.
- **WireGuard**: a UDP tunnel whose peers are known by key, in under 4,000 lines without the cryptography. It sends nothing to who isn't
  authenticated, and can work without allocating [wg]. As a program it would need UDP and an interface fed by a program.
- **TCP** today is RFC 9293, which replaces RFC 793 and six others. It requires, among others: a first sequence number that outsiders can't
  compute (MUST-9), slow start, congestion avoidance and backoff (MUST-19, by RFC 5681 and 6298), probes of a zero window
  (MUST-36). A blind reset is answered with a challenge ACK, as RFC 5961 has it.
- **IPv6 first**: networks that give IPv4 only to who needs it are being standardized [6mops]. An IPv6 node must take DNS servers from router
  advertisements [RFC 8504, 8.3]. The least MTU is 1280 [RFC 8200]. Clients prefer IPv6 and start the next address after 250 ms
  without waiting for a failure [RFC 8305].

## 3. Hardware

### virtio-net [virtio 5.1]

- Device ID 1. Queue 0 receives, queue 1 transmits. A control queue comes only with its feature (17).
- "A truly minimal driver would only accept VIRTIO_NET_F_MAC", which is bit 5. Bit 3 is the MTU, bit 16 the link's status.
- Each packet has a header of 12 bytes before it, `num_buffers` included, in the interface that isn't legacy. All zeros means a
  plain packet with its checksums done.
- Without merged buffers (15) and without segmentation offload, a receive buffer has at least 1526 bytes.
- r9's `virtio/queue.rs` knows queue 0 only, in `set_up` and in `notify`, and 32 entries at most. Both numbers must become parameters.

### The Pi 500+: a Cadence GEM in RP1

What RP1's datasheet says [rp1 7]:

- The core is GEM_GXL 1p09: 10, 100 and 1000 Mbit/s, RGMII, 64-bit addresses, 4 address filters, frames up to 16383 bytes, and full store
  and forward only.
- `eth` is at RP1 0x4010_0000 and `eth_cfg` at 0x4010_4000, so BAR1 + 0x10_0000 and + 0x10_4000.
- `eth_cfg` is documented to the bit: STATUS (0x04) has link in bit 0, speed in 2:1, duplex in 3, and illegal bursts in 4 and 5.
  CLKGEN (0x14) has the transmit clock, whose speed comes from the MAC unless overridden, and a delay in bit 9. INTE is 0x20 and INTS 0x28, where
  bit 0 is the MAC's interrupt.

What it leaves out: **every register of the MAC itself**, the descriptors, MDIO, the number of queues and the order of a start. It refers to
Cadence's user guide, revision 15, which we didn't find in public.

The same family is documented by others. Versions differ, so each fact is to be checked on the board:

| Register | Offset [ug1087] | What is needed of it |
|---|---|---|
| network_control | 0x000 | 2 receive on, 3 transmit on, 4 MDIO on, 9 start to transmit, 10 halt |
| network_config | 0x004 | 0 100 Mbit/s, 1 full duplex, 8 frames of 1536, 10 gigabit, 17 drop the FCS, 20:18 MDC divisor, 22:21 bus width, 24 receive checksums |
| network_status | 0x008 (unverified) | 2 MDIO idle [mchp-phy] |
| dma_config | 0x010 | 4:0 burst, 7 and 6 byte order, 11 transmit checksums, 23:16 receive buffer in 64 bytes, 24 drop when no buffer, 30 64-bit addresses |
| queue pointers | 0x018 receive, 0x01c transmit | the high words are at 0x4d4 and 0x4c8 |
| interrupts | 0x024 status, 0x028 enable | |
| MDIO | 0x034 | clause 22; at most 2.5 MHz [mchp-phy] |
| own address | 0x088, 0x08c | |
| design | 0x280 to 0x2a4 | how the core was built; read these first |

- Receive descriptor: word 0 has the address, bit 1 wrap, bit 0 owner (1 is ours). Word 1 has the length in 12:0, start in 14 and end in 15 [mchp-rx].
  Transmit: word 1 has used in 31, wrap in 30, last in 15, the length in 13:0 [mchp-tx]. With 64-bit addresses the high part is in word 2 [am011].
- The queue's address must be written before receive is on, and the pointer isn't to be used to find frames [ug1087].

What the tree and our sheets add:

- Interrupt source 6, level high [tree], so INTID 166 with IACK by the rule of [pcie 3]. Clocks `pclk`, `hclk`, `tsu_clk` and `tx_clk` [tree].
- The PHY is at MDIO address 1, mode `rgmii-id`: the PHY makes both delays. Its reset is RP1's GPIO 32, active low, for 5 ms [tree].
- `local-mac-address` is zero in the stock tree [tree]. The firmware is expected to fill it in what it hands over (unverified).
- RP1's DMA isn't coherent, and memory is at 0x10_0000_0000 + x [usb 4]. That is above 32 bits, so 64-bit descriptors are needed.
  `dma::Shared` fits.
- The PHY is said to be a BCM54213PE. Broadcom's page names features and offers no datasheet [phy]. The registers of IEEE 802.3 clause 22 may do. Whether the
  delays need Broadcom's own registers is the largest unknown; the firmware has set the PHY up when it netbooted.
- **The firmware uses this Ethernet to netboot, and may leave it receiving.** A reset of the PCIe link doesn't reset what is in RP1 [usb 3], and r9
  makes RP1 a bus master for USB today. No document says that the MAC is stopped, nor does `aarch64/src` mention it. Its old buffers were probably at PCI
  addresses that r9's windows no longer map, as USB's were at 0x3b01_4000 [usb 6], so harm is unlikely but not excluded.

## 4. smoltcp, or a TCP of our own

Facts, version 0.14.0 of 2026-08-07 [smoltcp]:

- Licence 0BSD, which asks for nothing. `no_std`, no heap, Rust 1.91. Needs `bitflags`, `byteorder`, `cfg-if`, `heapless`, `managed`.
- Has Ethernet, ARP, IPv4 with fragments, IPv6 with neighbour discovery and SLAAC, ICMP, UDP, TCP, DHCPv4, DNS. TCP has window scaling,
  reassembly, Reno and CUBIC, Nagle, delayed ACKs, keep-alive and zero window probes.
- Doesn't have, by its README: selective ACKs, timestamps, avoidance of silly windows, path MTU probing, 802.1Q.
- Limits set when it is built, with small defaults: 2 addresses, 2 routes, 4 neighbours, 4 gaps in reassembly, 1 DNS server.
- One listening socket takes one connection, and the next SYN is reset. A backlog is a pool of sockets [smoltcp-tcp].
- `poll` serves the whole interface at once, and says when it wants to be called next [smoltcp-if]. So one thread.
- 0.13.0 and 0.13.1, both of 2026, fixed panics that a peer could cause: a SYN from the unspecified address, an overflow in SACK
  numbers, a DHCP lease with odd times, a multicast query of zero [smoltcp CHANGELOG].

| | smoltcp | Our own |
|---|---|---|
| Until TCP works | soonest: about four subtasks fewer than section 8 | T9 to T11 |
| Risk | known gaps, others test it too | subtle faults; needs loss tests and a second peer |
| Files of `/net` | `status`, `err`, backlog and routes built around it | fit from the start |
| Clean room | a fault can't be followed into its source without a ruling | no question |
| What r9 has now | the first foreign crate in a user program: `user/Cargo.lock` has none | as `lib/usb`, `lib/ninep`, `lib/diskfs` |

**Recommended: our own, as a library without I/O, with smoltcp as the peer in host tests.** The RFC is precise, all of r9's
other formats and protocols were made so, and a TCP that takes the time and packets as arguments can be run through a million lossy
connections on the host. The fallback is agreed before: if T10 can't pass its loss tests in two rounds, smoltcp takes TCP's
place behind the same interface, and nothing above changes.

## 5. In the kernel, or a user process

What r9's code says today:

- `pread` and `pwrite` copy through a kernel buffer, allocated and zeroed for each call. At most 8 KiB move (`IOUNIT`).
- A mounted file is a pipe with 9P. A message is at most 8 KiB, so a read brings at most 8168 bytes.
- A pipe has a ring of 8 KiB each way and 3 KiB to spare. There are 32 pipes, 64 processes, and 64 descriptors in a process.
- 256 requests of one mount can wait, so blocked reads and `listen`s hold a tag each and block nobody (`devmnt.rs`, S-19).

Copies of received data, counted from the code:

| | Kernel stack | User stack |
|---|---|---|
| From the card's memory | 1 to a queue | 1 to the call's buffer, 1 to the stack, 1 to the conversation's buffer |
| To the program | 1 to the call's buffer, 1 out | 1 into the reply, 1 in, 1 to the ring, 1 to the reply's buffer, 1 to the call's buffer, 1 out |
| Sum | 3 | 9 |
| Switches of process for a read | 1 | at least 2, and 3 or more system calls in the server |

At 1 Gbit/s TCP carries at most 118.7 MB/s in 81,274 full frames a second (computed). That is 14,500 reads of 8168 bytes a second, or
69 µs for each if they follow one another (computed). **No document of r9 has the time of a pipe's round trip or a mounted read**, so whether
that is reached isn't known. T1 measures it. 100 Mbit/s leaves 690 µs.

For the kernel: fewer copies and switches, timers and interrupts at hand, and it is what Plan 9 does. For a user process:

- **What comes from the network is untrusted.** A fault in a parser ends a process that can be started again, not the machine. The CVE of 9front is
  that very fault in a kernel, and Rust's bounds checks make it a panic too: in r9 a kernel panic stops all.
- The plan already says so: file systems and graphics are in user space, and `usbd` drives devices over a small kernel device.
- The kernel stays small. Plan 9's was half network.
- Nothing is lost of `/net`: a mounted tree has the same names, and can be bound, replaced and one day exported.
- M17's debugger, and a new version without a reboot, work on a process.
- Tests on the host run the whole stack, not a part.

**Recommended: a user process, `netd`, over a small kernel device for frames.** r9 is for one person at a desk, and safety is worth more than
the last factor of throughput. The costs have known cures that change no file: larger messages, several frames in a read, and rings in a shared segment as
AF_XDP has them, where the kernel copies between the card's memory and the segment. The card's own memory isn't given to a process: there is no IOMMU, so
a wrong descriptor writes anywhere.

If T1 finds less than 12.5 MB/s for a mounted stream on the board, which is 100 Mbit/s, the pipe and mount path is improved first, as every file server gains from it.

## 6. What to take, and what to avoid

Take:

- Plan 9's tree and its text messages, `cs` with its lines, `ndb`, `dial` as the only way for programs, and `listen` with a directory of services.
- `#l` with one conversation for a packet type, so that a sniffer or a second stack needs nothing new.
- QNX's one process for all protocols. ARP, IP and TCP as processes of their own would add a pipe for each layer.
- Netstack3's core without I/O: time, randomness and packets are arguments. It is what makes loss tests repeatable.
- Snap's and smoltcp's single thread that owns all state. No locks. Other threads only move bytes.
- NAPI's idea: the interrupt masks and wakes, a kernel process empties the ring up to a budget, then unmasks.
- Addresses of 16 bytes everywhere, so that IPv6 is no second path.

Avoid:

- IL, RUDP, GRE, ESP, `ipmux`: nobody to talk to. 9P over TCP needs only the length each message starts with.
- Ports up to 32767, local ports from 5000 upwards, and ARP entries that never expire [ip(3)]. Ports are 1 to 65535, local ones random.
- Offloads, many queues, `io_uring`-like calls, BBR: no use has been shown. The virtio driver takes MAC, MTU and STATUS.
- IP forwarding: refused, not only off.
- Sending a reset or an ICMP error without a limit on their rate.
- QUIC, WireGuard and TLS in M22. Each is a program above UDP or a descriptor. TLS comes first of them, and needs keys and certificates, thus a milestone.

## 7. The design

```text
programs      dial, announce, listen (libr9)      ping, hget, listen, ipconfig
/net/cs       user/cs: ndb and /net/dns           /net/dns   user/dns: cache, UDP, TCP
/net          user/netd: 9P tree, ARP, ND, IPv4, IPv6, ICMP, UDP, TCP       lib/net, lib/tcp
/net/ether0   #l in port/src/devether.rs: frames, one conversation for a type
drivers       port/src/virtio/net.rs              port/src/gem.rs with aarch64/src/rp1.rs
```

### The tree of `/net`

| File | |
|---|---|
| `ether0/clone`, `addr`, `stats`, `ifstats` | the card, as in ether(3); `stats` has the link, speed, and counts of drops by reason |
| `ether0/n/ctl`, `data`, `type`, `stats` | `connect 0x800`, `connect -1`, `promiscuous`; a read gives one frame |
| `ipifc/clone`, `ipifc/n/ctl`, `status` | `bind ether /net/ether0`, `add addr mask`, `remove`, `mtu`, `unbind`; a loopback is always there |
| `arp`, `iproute`, `ipselftab`, `ndb`, `log` | as in ip(3); neighbours of IPv6 are in `arp` too, and entries age |
| `tcp/clone`, `tcp/stats`, `tcp/n/...` | `ctl`, `data`, `listen`, `local`, `remote`, `status`, `err` |
| `udp/...` | the same, and `headers` |
| `icmp/...`, `icmpv6/...` | for `ping` |
| `cs`, `dns` | each a server of its own, mounted on the same `/net` |

- `netd` posts `/srv/net`. The profile binds `#l` and mounts `net`, `cs` and `dns` as a union.
- `ctl` messages: `connect a!p [local]`, `announce [a!]p`, `bind`, `hangup`, `keepalive ms`, `ttl`, `nodelay`. An error is the write's error string: `connection refused`,
  `timed out`, `no route`, `address in use`.
- A read of `data` waits until something is there, and gives 0 after the peer's FIN. After a reset it fails. A write waits for room in the send buffer. Any wait ends by Tflush.
- The last clunk of `ctl` and `data` closes the conversation. TCP then ends by itself, and TIME-WAIT keeps a small record only.
- UDP: one read is one datagram, and the rest is lost. More than 8168 bytes don't fit a message: such a datagram is counted and dropped.
- Limits are numbers in one place: conversations, bytes for each, half-open calls, fragments, neighbours. At a limit new things are refused, and nothing is allocated for a SYN
  over the limit.
- **To check early:** over 9P the open of `clone` and `listen` changes which file a fid is. `devmnt.rs` ignores the qid in the reply to an open today, so the Chan keeps that of `clone`.
  Reads and writes go by fid and should work, but no server has done it yet.

### Inside `netd`

- One thread owns the stack and answers 9P, late where a request must wait. One reads requests, one reads frames for each card, one keeps the time. They talk by M18's channels. If M18 slips,
  helper processes can send frames as requests, as `wsys` does for input, for one more round trip.
- Its library is `lib/net` (formats, checksums, ARP, ND, IP, UDP, ICMP, routes) and `lib/tcp`. Neither makes a system call. `forbid(unsafe_code)` in both, and in `netd` as far as possible.
- Congestion control is Reno by RFC 5681 with the timer of RFC 6298, then selective ACKs. The interface leaves room for CUBIC.

### Drivers

- A driver has `transmit(frame)`, a receive ring and `link()`. `#l` queues for each conversation, drops the newest when one is full, and counts it.
- virtio-net first. The Ethernet of RP1 next, behind the same trait, stopped before RP1 becomes a bus master.
- Randomness: r9 has none. A generator in the kernel gives `/dev/random`, seeded from `rng-seed` in `/chosen`, which QEMU 10.2.1's `virt` supplies (seen in its tree), and from the times of
  interrupts. The stock tree of the board has no `rng-seed`, but it has an `rng200` [tree], for which we know no public manual. If the firmware adds a seed isn't known.
  Without a seed, sequence numbers and DNS queries can be guessed, and `netd` says so on the console.

### Names

- `/lib/ndb/local` with `sys`, `dom`, `ip`, `ipnet`, `dns`, `tcp=http port=80`. DHCP's answers go to `/net/ndb`, which is looked at first.
- `cs` takes `net!host!service`, `tcp!10.0.2.2!80`, `$dns` and `*`. It gives IPv6 lines before IPv4 ones when there is a route for them.
- `dns` is a resolver that asks the servers it was given. It has a random ID and port for each query, checks the question in the answer, follows a bounded number of aliases, and
  uses TCP for a long answer. It isn't a server for others.
- `dial` tries the lines in order at first. T15 adds the 250 ms of RFC 8305.

### Testing

1. **Fuzzing on the host.** Every parser takes any bytes: no panic, and what it accepts it writes back the same. Seeded and bounded in the gate, longer by hand, with `ulimit -v` and `timeout`.
   State fuzzing as for `devusb`: random segments, calls and times against one connection, with rules that must always hold.
2. **Two stacks in one process** over a simulated wire with loss, repeats, reordering, corruption and delay, all from a seed, on virtual time. The bytes must arrive whole or both ends must be told.
   No test waits for real time.
3. **A second opinion**: the same wire with smoltcp at the other end, as a dependency for tests only.
4. **QEMU against a host program**: `-netdev dgram` over Unix sockets carries frames to `xtask net-peer`, which answers DHCP, DNS, echo and a file, and spoils frames by a seed. It
   needs no rights, and no packet can leave the host. This is the gate's test.
5. **QEMU's user networking** with `restrict=on`: "no guest IP packets will be routed over the host to the outside", while forwarding rules still work [qemu]. `hostfwd` on 127.0.0.1 tests
   announcing, and `guestfwd` to a command tests dialling. The TCP the guest meets is QEMU's own (unverified: libslirp's), so it isn't a test against Linux.
   Ping works to 10.0.2.2 only [qemu]. Its DNS isn't used, because it asks the host's resolver.
6. **Against Linux's TCP**: needs a tap device. Making one without root failed here: AppArmor forbids it on this host. See decision 4. `tc netem` can then add loss (unverified).
7. `filter-dump` keeps what a run sent, for `tcpdump` [qemu]. `ulimit` and a time limit hold for every run.
8. **The board** on a cable straight to the build host, with no route beyond it.

## 8. Subtasks

Each is meant for one agent in a day or less. It starts after M18, and after M20 where users matter.

| | Subtask | Done when |
|---|---|---|
| T1 | `netbench`: time of a pipe's round trip, a mounted 8 KiB read and a stream, with one and four readers | Numbers for `virt` and the board are in this sheet, and section 5 is confirmed or changed |
| T2 | Random numbers: a generator in the kernel, `/dev/random`, seeds from the tree and interrupts | It passes the published vectors; two boots differ; a boot without a seed says so |
| T3 | `lib/net` formats: Ethernet, ARP, IPv4, IPv6, ICMP, UDP, TCP headers and options, checksums | Vectors from the RFCs; the fuzz test of each parser; Miri |
| T4 | Queues by number in `virtio/queue.rs`, and `virtio/net.rs` with a kernel process that empties the ring | Host tests with a false device that lies about lengths and indexes; the disk's tests still pass; stress is due |
| T5 | `#l`: `clone`, `ctl`, `data`, `addr`, `stats`; types, copies, full queues | Host tests; in QEMU a program sends an ARP request and prints the answer |
| T6 | `xtask net-peer` over Unix datagrams, with ARP, echo and seeded spoiling; `--net` for QEMU | A frame goes both ways in the boot check; the same seed gives the same run |
| T7 | `netd`: the tree, late replies, flush, `ipifc`, loopback, ARP, IPv4 with bounded reassembly, ICMP; `ping`. First of all, `clone` and `listen` over 9P | `ping` to the peer and to 127.0.0.1; ^C ends a waiting read; `netd` killed and started again works |
| T8 | UDP with `headers`; `dial`, `announce`, `listen`, `accept` in `libr9`; DHCP in `ipconfig` | An address by DHCP from the peer and from QEMU; a lease renewed on a short time; hostile answers refused |
| T9 | `lib/tcp`: states, opening, closing, resets, sequence numbers, TIME-WAIT | Each row of RFC 9293 section 3.10 has a test; both ends closing or opening at once; blind resets |
| T10 | `lib/tcp`: windows, reassembly, retransmission, Reno, probes, Nagle, delayed ACK | 10,000 seeded transfers with up to 20% loss are whole; the same against smoltcp; a table of RFC 9293's MUSTs |
| T11 | TCP in `netd`: files, backlog, limits, `status`, `err`; `hget` | 10 MB each way in QEMU by `hostfwd` and `guestfwd`, compared by sum; 1000 calls one after another leak nothing; a flood of SYNs leaves an open connection working |
| T12 | `lib/ndb` and `cs` | Lookups as ndb(6) has them, by a reviewer who hasn't seen the tests; `dial` by service name |
| T13 | `dns` | Names from the peer's server; aliases in a circle, a wrong ID, a cut answer and a spoofed one are handled |
| T14 | `listen` with `/bin/service`, and the profile | Echo runs as `none`; 20 calls at once; at the limit of processes calls are refused and the shell still works |
| T15 | IPv6: neighbour discovery, SLAAC, DNS from advertisements, ICMPv6; both families in `dial` | All of T8, T11 and T13 over IPv6; a dead IPv6 address costs about 250 ms in virtual time |
| T16 | Selective ACKs and the measured slow spots of T1: larger messages, or several frames in a read | Numbers before and after, with and without loss |
| T17 | A look at the GEM: stop it before bus mastering, read its design registers, `eth_cfg` and the PHY's ID | A sheet `hardware/rp1-ethernet.md` with what the board reports; it says whether the firmware left it running |
| T18 | `gem.rs`: MDIO, link, address, rings of 64-bit descriptors, interrupt 6 with IACK | Host tests with a false device; then on the board the link comes up at 1 Gbit/s and `ping` works from the build host |
| T19 | The board: netboot, DHCP, TCP both ways, the cable pulled, reset while receiving | 1 GB each way whole; speed written down; twenty remote resets pass; the USB devices still work |
| T20 | An adversary's review: a new agent attacks `netd`, `dns` and `ipconfig` from the peer | Findings fixed or listed as issues; an hour of the state fuzzer without a fault |

T1 to T3, T6 and T9 depend on nothing in the kernel's network code and can run beside each other. T17 needs only M11, so it can start at any time. T18 needs T5.

## 9. Decisions for Graham

| | Question | Recommended |
|---|---|---|
| 1 | The stack in the kernel, or a user process? | A user process with a small kernel device, checked by T1's numbers |
| 2 | TCP of our own, or smoltcp in the product? | Our own; smoltcp in host tests only; the fallback of section 4 |
| 3 | RP1's MAC and PHY aren't in public manuals. M11 and M13 had a sheet made from observations of Linux, by someone other than the driver's author. May that be done here? | First AMD's and Microchip's manuals and the board. The sheet only if T17 or T18 is stuck, and with your leave |
| 4 | A test against Linux's TCP needs a tap device, made once by you as root, with no forwarding | Yes, before T11. Without it the board's cable is the first such test |
| 5 | IPv6 in M22, or after it? | In it, after IPv4 works, with 16-byte addresses from T3 on |
| 6 | Does r9 listen for anything when it starts? | Nothing, until you turn a service on. Nothing in M22 is encrypted or authenticated |
| 7 | How is the board connected for T18 and T19? | By a cable straight to the build host, not to your network |
| 8 | What comes after: TLS, 9P over TCP with `import`, or WireGuard? | TLS with something like `factotum`; not decided here |

## 10. Not verified

- All of 9front but the CVE; how Redox's stack works now; Snap's numbers beyond its abstract; when Netstack3 replaced its predecessor.
- The GEM of RP1 against AMD's and Microchip's descriptions: the offsets, the 64-bit descriptors, the number of queues. Cadence's guide wasn't found.
- The PHY: its exact part, and whether the delays need registers that aren't public.
- Whether the firmware leaves the MAC receiving, and whether it gives `rng-seed` and the MAC address in its tree.
- Any time or speed of r9's pipes and mounts. Section 5 counts copies from the code, and nothing was run.
- Whether QEMU's `restrict=on` also stops its own DNS from asking outside. The design doesn't rely on it.
