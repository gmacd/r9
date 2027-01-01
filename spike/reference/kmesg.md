# kmesg: the kernel's log of what the console printed

Read from cons(3) of Plan 9 (`~/code/r9/plan9/sys/man/3/cons`) and from its sources
`sys/src/9/port/devcons.c` and `sys/src/9/port/portdat.h`, on 2027-01-01.

## Plan 9

- cons(3): "The `kmesg` file holds the last 16 kilobytes of output written to the console by
  the kernel's print statements or by processes writing to `/dev/cons`. It is useful for
  retrieving boot messages once the boot process is over." The directory entry is
  `"kmesg", {Qkmesg}, 0, 0440`.
- **src**: the log is a 16 KiB buffer with a count, under a lock (`KMESGSIZE` in `portdat.h`;
  the pc kernel makes it 256 KiB, "lots, for acpi debugging"). `kmesgputs` takes the lock and
  appends: a write bigger than the whole log keeps only its tail; when the log is full the
  buffer slides down to make room, so the oldest bytes drop off the front. Everything the
  console prints goes through `putstrn0`, which logs it before the screen and the UART, and
  what the keyboard echoes is logged too.
- **src**: a read takes no lock, "to avoid tying up a process that's writing to the buffer":
  the count never gets smaller, so the worst a reader sees is a slurred buffer. A read gives
  the log from the file's offset, clamped to the count, and none once the offset is past the
  end. So it is a read of the whole log from an offset, and the log grows under it.

## r9

- The log is `Kmesg` in `port/src/devcons.rs`: 16 KiB, the tail of what the console prints,
  kept under the console's output lock, an `IrqLock`. Everything `port::println`, `port::print`
  and `devcons::write_bytes` writes goes into it, whether the UART is there or not; what the
  early log replays to the UART when the console arrives is already in the log, so it goes in
  once. What the CPU that seizes the console for a panic prints is not kept: the kernel is
  stopping there too, and no one can read the log afterwards.
- The file is `#c/kmesg`, in `port/src/cons.rs`: read only, mode 0444 as `pid` and `ppid` are,
  not 0440 as in Plan 9, for r9 has no groups to give it to. The boot name space binds `#c`
  onto `/dev`, so the file is `/dev/kmesg`, and `cat /dev/kmesg` gives the boot messages once
  they have scrolled past.
- Unlike Plan 9, a read takes the output lock. The lock is held for one copy of at most the
  whole log, and a read is a process call, never an interrupt, so there is no reason for the
  unlocked read Plan 9 does; a reader gets the log as it is, and what has slid past by then is
  gone, as in Plan 9.
- The log grows with what is read of it, as in Plan 9: the console logs everything it prints,
  and a reader that prints the log to the console — `cat /dev/kmesg` — has that output logged
  too, so the read sees its own words added to the log and gives them back. The read runs to the
  end of the log, at most 16 KiB, and then stops, so the output is bounded and the command ends.
  The boot messages sit at the front of the log, so they come first, and the echo of the command
  and of its own output follows; this is the same in Plan 9, whose `conswrite` logs through
  `putstrn0`.