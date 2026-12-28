# Disks and partitions

From Plan 9's manual at 9p.io, read on 2026-12-28: sd(3) and prep(8).

## sd(3), the device `#S`

- A directory for each unit has `ctl`, `raw`, and a file for each partition. A disk has
  the partition `data` to begin with, which is all of it.
- Messages to `ctl`, with sectors in decimal:
  - `part name start-sector end-sector`
  - `delpart name`
- `data` may be deleted. A partition that a process has open can't be.
- `ctl` reads as lines. `geometry` has the number of sectors and the bytes of one.
  Each partition has a line `part name start end`, `data` too: `part data 0 242725`.

## prep(8), the Plan 9 partition table

- It is text in the **second sector** of the disk, or of the PC partition that holds
  it. The first sector is left for boot data.
- It is a sequence of lines `part name start end`. Sector 0 is the first of the disk or PC
  partition that has the table.
- The end sector is not part of the partition: 0 to 5 and 5 to 10 don't overlap.
- Names by convention: `9fat`, `fossil`, `fs`, `nvram`, `other`, `swap` and more. A
  partition of another system has that system's name, such as `dos`.
- `prep -p file` prints the messages for `ctl` that give the kernel the table, and ends.
  `-w` writes the table, `-a name` makes a partition, `-b` begins with a blank table.
- `prep` refuses a partition that overlaps another.
- Its `BUGS`: without a table, `prep -p` prints messages that delete all partitions.

The manual does not say: how long a name is or what may be in it, what ends the table, what
`part` does for a name that is there or for one that overlaps, or what the errors are.
