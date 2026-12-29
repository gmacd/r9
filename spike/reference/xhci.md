# xHCI: registers, rings, commands and events

Taken on 2026-12-28 from Intel's *eXtensible Host Controller Interface for Universal
Serial Bus*, revision 1.2, May 2019 (intel.com,
`extensible-host-controler-interface-usb-xhci.pdf`), in our own words. Numbers in
brackets are its sections. This sheet, not memory, is what `port/src/usb/xhci` is
checked against. **Silent** marks what the specification leaves open, and **r9** what we
choose there or where it gives a choice.

Only what r9 needs is here: one interrupter, USB 2 ports, control and interrupt
transfers. Not here: streams, isochronous transfers, SuperSpeed link states,
virtualization, save and restore.

Everything is little-endian. "The controller" is the xHC, "software" the driver. RW1C: a
1 written clears the bit, a 0 does nothing.

## 1. Where things are (5.1, 5.2)

Four groups of registers in one BAR, BAR 0 on PCI. Accesses are 32 bits, or 64 for the
64-bit registers. Reserved bits: *RsvdP* are read and written back as they were, *RsvdZ*
are written as 0 (5.1.1).

| Group | At |
|---|---|
| Capability | 0 |
| Operational | CAPLENGTH |
| Ports | operational + 0x400 + 0x10 × (port - 1), ports counted from 1 |
| Runtime | RTSOFF |
| Doorbells | DBOFF + 4 × slot |

**64-bit registers** where only 32-bit accesses are possible: the low word first, then the
high one (5.1). **r9** does so, with one addition. RP1's core reads the segment table when
ERSTBA's *low* word is written (`spike/hardware/rp1-usb.md`, section 2), so the high word has
to be there by then. QEMU 10.2.1 takes ERSTBA and CRCR when their *high* word is written: with
the high word first it fetched its first command from address 0 (seen in its `usb_xhci_*`
trace). It also reads the segment table at each such write once ERSTSZ isn't 0, and gives HCE
if only half of the address is there, which shows above 4 GiB. So ERSTBA's high word is
written before ERSTSZ, while that is 0 from the reset, and its low and high word after ERDP.
Every other register is written low, high.

### Capability registers (5.3), read only

| At | Name | Bits |
|---|---|---|
| 0x00 | CAPLENGTH, HCIVERSION | 7:0 length; 31:16 version, BCD, 0x0120 is 1.2 |
| 0x04 | HCSPARAMS1 | 7:0 slots; 18:8 interrupters; 31:24 ports |
| 0x08 | HCSPARAMS2 | 3:0 scheduling threshold; 7:4 log2 of the event ring segments allowed; 25:21 and 31:27 scratchpad buffers, high and low 5 bits; 26 they are kept over a power down |
| 0x0c | HCSPARAMS3 | exit latencies |
| 0x10 | HCCPARAMS1 | 0 AC64, 64-bit addresses; 2 CSZ, contexts of 64 bytes; 3 PPC, port power switches; 4 PIND, indicators; 5 LHRC, light reset; 9 SPC; 10 SEC; 11 CFC; 15:12 streams; 31:16 the first extended capability, in words from 0 |
| 0x14 | DBOFF | 31:2, in bytes |
| 0x18 | RTSOFF | 31:5, in bytes |
| 0x1c | HCCPARAMS2 | |

- With AC64 0 the controller ignores the high word of every address. **r9**: memory
  above 4 GiB is then refused.
- Extended capabilities (7): each begins with ID 7:0 and the distance to the next, in
  words, 15:8; 0 ends the list. ID 1 is the hand-over from a BIOS (7.1): **r9** has no
  BIOS and leaves it alone. ID 2, *Supported Protocol* (7.2): minor 23:16, major 31:24;
  "USB " at +4; at +8 the first port 7:0, their number 15:8, speed IDs of its own 31:28;
  at +0xc the slot type 4:0, which is 0 for USB 2 and 3 (7.2.2.1.4).

### Operational registers (5.4)

| At | Name | Bits |
|---|---|---|
| 0x00 | USBCMD | 0 R/S, run; 1 HCRST, reset; 2 INTE, interrupts; 3 HSEE, HSE to the host's error signal |
| 0x04 | USBSTS | 0 HCH, halted; 2 HSE, host system error, RW1C; 3 EINT, RW1C; 4 PCD, a port has changed, RW1C; 8, 9 save, restore; 10 SRE, RW1C; 11 CNR, not ready; 12 HCE, controller error, read only |
| 0x08 | PAGESIZE | bit n: 2^(n + 12) bytes |
| 0x14 | DNCTRL | device notifications |
| 0x18 | CRCR, 64 bits | 0 RCS, the cycle state; 1 CS, stop; 2 CA, abort; 3 CRR, running, read only; 63:6 the ring's address |
| 0x30 | DCBAAP, 64 bits | 63:6 |
| 0x38 | CONFIG | 7:0 slots enabled; not to change while running |

- CRCR's address and RCS read as 0, and a write of them while CRR is 1 is ignored
  (5.4.5).
- PAGESIZE has one bit set. **Silent** on several: **r9** takes the lowest.

### PORTSC (5.4.8)

| Bits | Name | |
|---|---|---|
| 0 | CCS | connected |
| 1 | PED | enabled. **A 1 written disables the port** |
| 3 | OCA | over-current |
| 4 | PR | a 1 starts a reset; 1 until it is done |
| 8:5 | PLS | link state; written only with LWS |
| 9 | PP | power |
| 13:10 | | speed ID: 1 full, 2 low, 3 high; on USB 2 valid only once the port has been reset |
| 15:14 | PIC | indicators |
| 16 | LWS | a 1 lets PLS be written |
| 17 to 23 | CSC PEC WRC OCC PRC PLC CEC | the change bits, RW1C: connection, enabled, warm reset, over-current, reset, link state, configuration. WRC and CEC are SuperSpeed's |
| 24 | CAS | |
| 27:25 | WCE WDE WOE | wake on connect, disconnect, over-current |
| 30, 31 | DR, WPR | not removable; warm reset, SuperSpeed's |

- A write must therefore keep 9, 15:14 and 27:25, and have a 1 elsewhere only where it
  means it. PED and PR are not both written as 1.
- Written only while the controller runs. After power on, 20 ms until it is good.

### Runtime registers (5.5)

MFINDEX at 0: 13:0 the microframe. Interrupter n at 0x20 + 32 n:

| At | Name | Bits |
|---|---|---|
| 0x00 | IMAN | 0 IP, pending, RW1C; 1 IE, enabled |
| 0x04 | IMOD | 15:0 the least interval in units of 250 ns, 4000 (1 ms) after a reset, 0 for none; 31:16 the counter |
| 0x08 | ERSTSZ | 15:0 entries of the segment table |
| 0x10 | ERSTBA, 64 bits | 63:6 the table's address |
| 0x18 | ERDP, 64 bits | 2:0 segment, a hint; 3 EHB, handler busy, RW1C; 63:4 how far software has read |

### Doorbells (5.6)

7:0 target, 31:16 stream. Doorbell 0 is the command ring's, with target 0. A slot's has
the endpoint's index (section 7) as its target. Not to be rung for a slot or endpoint
that isn't enabled (4.8.3). Reads give 0.

## 2. Start, stop and reset (4.2, 5.4.1)

1. CNR must be 0 before anything but USBSTS is written.
2. Stop: R/S = 0, then HCH becomes 1 within 16 ms (5.4.1.1).
3. Reset: only with HCH 1. HCRST = 1; it reads 1 until the reset is done, and until then
   no operational or runtime register may be written. Then CNR again. **Silent** on the
   time; **r9** allows 1 s each. PCI's config space keeps its state. The ports come back
   with power (4.19.4) if they had it.
4. CONFIG, then DCBAAP, then CRCR.
5. The segment table's contents, then ERSTSZ, ERDP, ERSTBA; IMOD; IMAN.IE. **r9** writes
   ERSTBA's high word before ERSTSZ too (section 1).
6. USBCMD: INTE, then R/S. **r9** writes both at once. HCH becomes 0.
7. Each port with a device then gives an event (4.2, 4.19.2).

**Errors.** HSE: a memory access failed; the controller clears R/S and stops (4.10.2.6).
HCE: the controller has failed inside, and all its work stops; only HCRST helps
(4.24.1). Neither needs to come with an interrupt. So whoever waits must read USBSTS. A
controller that is gone from the bus reads as all ones, which no USBSTS is (its reserved
bits read 0).

**r9**: any of the three is final. Also HCH while it should run. A controller that
failed isn't reset and started again; **T7** or later may want that.

## 3. Memory (4.20, 6, table 6-1)

| | Most | Aligned to | Within |
|---|---|---|---|
| Device context base address array | 2048 | 64 | a page |
| Device context | 2048 | 64 | a page |
| Input context | 33 contexts | 64 | a page |
| Command ring segment | 64 KiB | 64 | 64 KiB |
| Event ring segment | 64 KiB, 16 to 4096 TRBs | 64 | 64 KiB |
| Transfer ring segment | 64 KiB | 16 | 64 KiB |
| Event ring segment table | 512 KiB | 64 | |
| Scratchpad buffer array | 248 | 64 | a page |
| Scratchpad buffer | a page | a page | a page |

"A page" is PAGESIZE's. The scratchpad array's 248 bytes can't be right, as 1023 buffers may be
asked for (5.3.4). **r9** refuses only an array that doesn't fit a page.

- The base address array (6.1) has a 64-bit entry for each slot, and entry 0 has the
  address of the scratchpad array, or 0. It has slots + 1 entries, zero at first.
- Scratchpads (4.20, 6.6): as many zeroed pages as HCSPARAMS2 says, 0 to 1023, listed as
  64-bit addresses. Given before the start, and never touched again until a reset.
- The segment table (6.5) has entries of 16 bytes: address 63:6 in the first two words,
  then the number of TRBs in 15:0.

## 4. TRBs and rings

A TRB is 16 bytes: a parameter of 64 bits, a status word, a control word. In the control
word bit 0 is the cycle bit and 15:10 the type (6.4). The controller may read a TRB as
soon as its cycle bit is right, so that word is written last, after a barrier.

| Type | | Type | |
|---|---|---|---|
| 1 | Normal | 15 | Stop Endpoint |
| 2, 3, 4 | Setup, Data, Status stage | 16 | Set TR Dequeue Pointer |
| 6 | Link | 17 | Reset Device |
| 8 | No Op, on a transfer ring | 23 | No Op, on the command ring |
| 9, 10 | Enable, Disable Slot | 32 | Transfer event |
| 11 | Address Device | 33 | Command Completion event |
| 12 | Configure Endpoint | 34 | Port Status Change event |
| 13 | Evaluate Context | 37 | Host Controller event |
| 14 | Reset Endpoint | 39 | MFINDEX wrap |

**Cycle bits** (4.9.2). The memory starts as zeros, and both sides with a cycle state of
1. The producer writes its state in each TRB; the consumer owns a TRB whose bit is as
its own state. Each side turns its state over when it passes the end.

**Command and transfer rings** end in a *Link* TRB (6.4.4.1, 4.11.5.1): the address of
the ring's start 63:4; control bit 1 *toggle cycle*, 4 chain, 5 IOC. Its own cycle bit
is written with the producer's state as the producer passes it, before that state turns
over. The ring is full when one step more would reach the consumer. TRBs from the
consumer to the producer may not be changed.

**The event ring** (4.9.4) has no link. The segment table gives its size, and the
controller starts at its first TRB with cycle 1.
- It is full with one TRB left, and that gets a Host Controller event with code 21,
  *Event Ring Full*. The controller then stops its commands and transfers until ERDP is
  written.
- Software reads as many as there are, then writes ERDP once. The same value isn't
  written twice, unless the ring goes from full to empty. But EHB is cleared only by
  such a write. **r9** writes ERDP at the end of a look if it found events or EHB is 1.
- After a segment's last TRB comes the first, with the cycle state turned over.
- **r9**: one segment of 256 TRBs, and ERDP is also written after each half of a ring,
  so that a handler which reads for long doesn't let it fill up.

**Commands** (4.6): one TRB each. All fields not named are 0. Slot 31:24, endpoint
20:16.

| Command | Parameter | Control |
|---|---|---|
| No Op (4.6.2) | | |
| Enable Slot (4.6.3) | | slot type 20:16; the event has the slot |
| Disable Slot (4.6.4) | | slot |
| Address Device (4.6.5) | input context | slot; 9 BSR: don't send SET_ADDRESS |
| Configure Endpoint (4.6.6) | input context, ignored with DC (6.4.3.5) | slot; 9 DC: drop all |
| Evaluate Context (4.6.7) | input context | slot |
| Reset Endpoint (4.6.8) | | slot, endpoint; 9 TSP: keep the transfer's state |
| Stop Endpoint (4.6.9) | | slot, endpoint; 23 SP: for a suspend |
| Set TR Dequeue (4.6.10) | address, bit 0 its cycle state | slot, endpoint |
| Reset Device (4.6.11) | | slot |

**Events** (6.4.2). The status word has the completion code in 31:24.

| Event | Parameter | Status 23:0 | Control |
|---|---|---|---|
| Transfer | the TRB's address | bytes *not* moved | slot 31:24, endpoint 20:16, 2 ED |
| Command Completion | the command's address, 63:4 | | slot 31:24 |
| Port Status Change | port 31:24 | | |
| Host Controller | | | |

**Completion codes** (6.4.5): 1 success, 2 data buffer, 3 babble, 4 USB transaction, 5
TRB, 6 stall, 7 no resources, 8 no bandwidth, 9 no slots, 11 slot not enabled, 12
endpoint not enabled, 13 short packet, 17 parameter, 19 context state, 21 event ring
full, 22 incompatible device, 24 command ring stopped, 25 command aborted, 26, 27, 28
stopped (27: the length isn't valid; 28: after a short packet), 33 undefined, 36 split
transaction. 192 to 223 are a vendor's errors, 224 to 255 a vendor's success. 0 is never
given.

**Doorbell.** Written after the TRBs, with a barrier between: the controller reads until
the first TRB whose cycle bit isn't its own.

### A command that doesn't finish (4.6.1.2)

- Software times every command. **Silent** on the time, except that an Address Device
  waits for a device and may take some seconds; **r9** lets the
  machine choose, 5 s on `virt`.
- *Abort:* CRCR.CA = 1. A command in progress ends with code 25; it may also have
  finished just before, or between commands nothing comes. Then comes an event with code
  24, whose pointer is where the ring stopped, and CRR becomes 0.
- If CRR stays 1 for long, such as 5 s, the controller is broken, and needs a reset.
  **r9**: it has failed, after a limit that the machine chooses too.
- The ring goes on from where it stopped when the doorbell is rung. Ringing it before
  CRR is 0 has no defined effect. An address and cycle state may be written to CRCR
  first.
- **r9** has one command on the ring at a time. After an abort it writes CRCR so that the
  ring starts again, with cycle state 1, at the next TRB whose address is a multiple of
  64: CRCR has no bits 5:4, so only every fourth TRB can be named. So it doesn't matter
  whether the event with code 24 comes.
- Before that it writes the control word of *every* TRB, while the ring is stopped: cycle
  bit 0 from the new start to the link, 1 before the new start, 0 in the link. To pass over
  places without writing them is wrong: a lap later their old cycle bit is valid, and the
  controller runs what they hold, goes past the place where software writes next, and
  that command is never seen.
- The cycle state is always 1 there because QEMU 10.2.1 seems to take 1 whatever RCS
  says.
- An event names its command by address alone. One for a command that was given up can
  come late, if the event ring was full. Events come in the order of the commands, so once
  any completion has been matched, none of an older command follows. Until then no two
  commands may be at one place. There are 64 places to start at, taken in turn, so **r9**
  gives the controller up after 64 commands in a row without a completion.
- The write of CA has 0 elsewhere. The address and RCS are ignored while CRR is 1. If
  the ring stopped by itself just before, the write would set the address to 0, which
  the write after it corrects.
- An aborted Enable Slot leaves it open whether a slot was enabled.

## 5. Interrupts (4.17)

- The controller sets IP when an event is there, IE is 1, EHB is 0, and the counter of
  IMOD is 0. With INTE it then sends its message. It sets EHB with it, and sends no
  other until EHB is cleared.
- With MSI and MSI-X, IP clears itself once the message is sent. With a level interrupt
  software clears it. RP1 makes its edge from that level, so there one IP that is left
  set would be the last interrupt. **r9** always clears it.
- So the handler reads events until there are none, then writes ERDP with EHB = 1 (which
  clears it). An event that came in between raises the interrupt again, as it isn't yet
  read by ERDP (4.17.2). None is lost.
- EINT is set with IP. If software uses it, it clears it before it clears IP (5.4.2).
- **r9**: IMOD is 0 for now, as each command waits for its own interrupt. With
  transfers, **T7** may want 125 µs or so; a keyboard makes few events either way.
- **r9**: the handler starts by reading USBSTS. On PCI that also pushes ahead of it what
  the controller wrote to memory before its message.

## 6. Ports (4.3, 4.19)

- Only a change bit that turns from 0 to 1, when all others of the port are 0, makes a
  Port Status Change event (4.19.2). While any is 1, no more come for that port. So:
  read PORTSC, write the change bits that were seen, and read it again.
- The event isn't ordered against a read of PORTSC. An event may be for a change already
  seen and cleared.
- A USB 2 port with a new device is connected and not enabled: *Polling*. Reset it with
  PR = 1 (written with the kept bits only); PRC comes with PED = 1, and the speed is
  then valid. Wait 100 ms with a steady connection first, and 10 ms after (USB 2.0
  7.1.7.3, 7.1.7.5).
- The specification has each port with a device give an event after the start (section 2).
  QEMU 10.2.1 gives none for the bits that were set before. So **r9** starts with every
  USB 2 port taken as changed.
- The driver keeps a bit for each port that had an event, and clears nothing at the port.
  **T7** takes the bits, reads and clears.
- Ports of a protocol with major 3 are left alone. **r9** drops their events.

## 7. Slots and contexts (4.5, 6.2)

Contexts take 32 bytes, or 64 with CSZ, and then the second half is reserved. A *device
context*, which the controller writes, has a slot context and up to 31 endpoint
contexts. An *input context*, which software writes, has a control context before those:
word 0 drops, word 1 adds, bit n for context n.

**Endpoint index**: 1 is endpoint 0; for the others 2 × number, plus 1 for IN.

**Slot context** (6.2.2):

| Word | Bits |
|---|---|
| 0 | 19:0 route, 0 on a root port; 23:20 speed ID; 25 multiple translators; 26 hub; 31:27 the last context that is valid |
| 1 | 15:0 exit latency; 23:16 root port; 31:24 ports of a hub |
| 2 | 7:0 slot of the parent hub, 15:8 its port, for a slow device behind a fast hub; 17:16 think time; 31:22 interrupter |
| 3 | 7:0 the device's address; 31:27 state |

States: 0 disabled or enabled, 1 default, 2 addressed, 3 configured.

**Endpoint context** (6.2.3):

| Word | Bits |
|---|---|
| 0 | 2:0 state; 23:16 interval |
| 1 | 2:1 retries, 3; 5:3 type; 15:8 burst; 31:16 maximum packet |
| 2, 3 | 0 the cycle state; 63:4 where the ring starts |
| 4 | 15:0 average length of a TRB; 31:16 most bytes in an interval |

- Types: 4 control, 3 interrupt OUT, 7 interrupt IN. States: 0 disabled, 1 running, 2
  halted, 3 stopped, 4 error. The state in memory may lag, so software follows it by the
  events (4.8.3).
- Interval: 2^n × 125 µs. High speed: `bInterval` - 1. Full and low speed: `bInterval` ×
  8 rounded down to a power of two, 3 to 10 (6.2.3.6).
- Average TRB length: 8 for control endpoints (4.14.1.1).
- `bInterval` 0 isn't allowed by USB. **r9**: it is taken as 1.

**Adding a device** (4.3): reset the port; Enable Slot; a zeroed device context into the
base address array, whose entry comes before Address Device; an input context that adds
slot (entries 1, speed, root port) and endpoint 0 (control, 3 retries, its ring, the
maximum packet: 8 low, 64 high, 8 full until known); Address Device. It sends
SET_ADDRESS, so software never does. Only one slot may be in the default state at a time
(4.5.3). Then read 8 bytes of the device descriptor, and if `bMaxPacketSize0` differs,
Evaluate Context with only endpoint 0 added. An Enable Slot that was aborted has allocated
no slot (4.6.3). An Address Device that failed leaves its slot in the default state (4.6.5),
so it is disabled before the next device is addressed.

**Configuring** (4.6.6): an input context with slot added (and entries up to the last
endpoint) and each new endpoint; never endpoint 0. Transfers only after both Configure
Endpoint and SET_CONFIGURATION have succeeded (4.3.5). 3.3.5 has the command first, since
a controller without the bandwidth can then refuse before the device is told. An endpoint
that is changed is dropped and added, in one command or in two. **r9**: a program sends
SET_CONFIGURATION, and the driver adds an endpoint when it is first opened. After a
later SET_CONFIGURATION it drops all of them (the command with bit 9, DC), as the
device's toggles start again. An endpoint that was refused is only not used.

**Hubs** (4.3.3, 4.5.2, 4.6.7, 6.2.2). The fields are those of the slot context above. How they are
used was written without the specification at hand, on 2026-12-29. **It isn't checked against its
text**, nor by QEMU, whose hub has no translator:

- The route has 4 bits for each hub on the way, the first in the lowest, with the hub's port.
  Ports above 15 are said as 15.
- A slow device behind a fast hub has the slot and port of the last fast hub on its way,
  whatever slow hubs come after that, and the multiple translators bit if that hub uses one for each
  port. A fast device has none of that.
- A hub's own slot gets the hub bit and the number of ports, and at high speed the
  multiple translators bit and the think time, 0 to 3 for 8 to 32 bit times, all 0 at other speeds.
  **r9** says so with a Configure Endpoint that adds only the slot, before anything behind the
  hub is addressed, and repeats it in each later Configure Endpoint.
- **r9** disables the slots behind a hub before the hub's own.

**High speed**: bits 12:11 of `wMaxPacketSize`, the further transactions, are the burst of
the context. **r9** serves none, so it is 0.

**Removing** (4.6.4): transfers stopped, Disable Slot, and only after its completion the
entry in the base address array is zeroed and memory given back. Code 11 says that the slot
was disabled already. If the command fails
because the controller is dead, it may still write until it is reset or its bus
mastering is off.

## 8. Transfers

**Transfer TRBs** (6.4.1): address; status word: length 16:0, 21:17 packets left, 31:22
interrupter; control word: 2 ISP, event at a short packet; 4 chain; 5 IOC, event when
done; 6 IDT, the data is in the parameter; 9 BEI, no interrupt for the event. A buffer
doesn't cross 64 KiB.

**Control** (4.11.2.2), one TRB each:

| Stage | Parameter | Length | Control |
|---|---|---|---|
| Setup | the 8 bytes | 8 | IDT; 17:16 0 no data, 2 OUT, 3 IN |
| Data, if any | buffer | wLength | 16 direction, 1 IN; ISP |
| Status | | 0 | 16 the other direction, IN without data; IOC |

- A short packet in the data stage gives an event with code 13 and the bytes left, and
  the status stage still gives its own (4.10.1.1), which may repeat code 13. The transfer
  is done with the second.
- **Interrupt IN**: a Normal TRB with IOC and ISP for each report. Code 1 or 13; length
  less residue is what came.
- *Stall* (4.10.2.1): code 6, and the endpoint is halted. Also after 3, 4 and 36. Then
  Reset Endpoint, Set TR Dequeue Pointer past the transfer, and the doorbell for the
  next. An endpoint other than 0 needs CLEAR_FEATURE(ENDPOINT_HALT) at the device before
  that doorbell.
- *Error* (4.8.3): code 5 puts the endpoint in the error state and not in the halted one.
  Reset Endpoint fails with 19 there, and Set TR Dequeue Pointer alone ends it. That command
  works in the stopped and the error state only, and Reset Endpoint in the halted state only.
  For an endpoint that is disabled all three commands, Stop Endpoint too, give 19.
- *Data toggle* (4.6.8): Reset Endpoint starts it again, and Set TR Dequeue Pointer doesn't.
  For an endpoint that isn't halted only dropping and adding it does.
- *Giving a transfer up* (4.6.9): Stop Endpoint. It gives a transfer event with 26, 27
  or 28, then its completion. It may fail with 19 if the endpoint halted by itself
  meanwhile. Then Set TR Dequeue Pointer. The controller waits for ever for a status
  stage, so software has to time it.
- Endpoint 0 after an address or configuration: the ring starts where the context says.
- An event for a slot or TRB that is gone is possible after a removal: it is dropped.
