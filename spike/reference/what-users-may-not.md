# What a user may no longer do once r9 checks permissions

For the user to read before the round that turns the checks on (M20-T9 and T10). The details are in `users.md`, `device-files.md` and `permissions.md`.

**You, as `r9`, the host's owner, on your own machine:** nearly nothing changes. You have the screen, the sound, the disks and USB, and every program that you start has them too. `nologin` on your card means that nobody asks for a password.

What does change for you:

- Your files on the card must be given from `none` to `r9` once, by hand. Until that is done you can't write them. The steps are at the end of this page.
- A file whose mode says that you may not write it can't be written. Today the mode is only shown. You can change the mode of your own files, with `chmod`.
- Files that belong to somebody else, `adm`'s for example, are only as open to you as their mode says. For a repair you start `diskfs -a`, which checks nothing.
- Nobody can give a file to another user, not even you, but with `diskfs -a`. To a group you are in, you can.
- A script or program in `/tmp` runs only if its mode says so, or else `rc` says `file is not executable`. After `echo ... >/tmp/x` you type `chmod +x /tmp/x`, or run it as `rc /tmp/x`. So it will be on the card too, once the checks are on there.
- Commands from the current directory need `./` when a command in `/bin` has the same name, as `/bin` comes first in `$path`.

**Another user of the machine, with a login:**

- has no screen, mouse, keyboard or sound of the machine, and no disk or USB device by itself. They work at the console where you run `login`. So `wsys`, `doom`, `acme`, `tone`, `prep` and `diskfs` don't run for them;
- can't set the clock, the watchdog or the name of the host's owner, and can't halt the machine;
- can't end, stop, debug or read the memory of your programs, or send them notes. They can see that they run, and with which arguments. So no password belongs in an argument;
- can't take away or replace what you have posted in `/srv` or named in `#g`;
- reads and writes your files as far as their modes allow others;
- can still get in the way of other users, by taking all processes or open files that aren't kept for you, and at this moment in yours too, by filling the kernel's memory (S-128). Then you can't start or end anything until their programs end or you start the machine again.

**How somebody gets a login,** if you want that at all. Only you can do these:

- `newuser ann` puts them on the list and makes their home, `/usr/ann` on the disk. They have the files there, and you read them as their modes allow.
- `passwd ann` sets the password, 8 to 128 bytes, typed twice. `passwd -d ann` takes it away, and then they can't log in. They can't change it by themselves yet.
- `login ann` asks for it and starts their shell. After a wrong one it waits two seconds and ends. What they left running goes on after the shell has ended, until the round after this one.
- `chgrp` gives a file to a group. The groups are in `/adm/users`, which only `diskfs -a` lets you edit by hand.

**A program that you start with `none`,** because you don't trust it:

- has all these limits, and owns nothing: of the files that it makes, on a disk or in memory, it can later only do what their mode gives to everybody;
- can still read what is typed at the console where it runs, and take `^C` there. A window doesn't help, as its `/dev/cons` is then the console of the machine. So type no password while such a program runs;
- can still use up memory, processes and the time of the machine.

**What isn't protected at all:** whoever has the card in their hand reads it, as nothing on it is encrypted.

## The step for your card

Your files are `none`'s today, and the directories are open to everybody. One command gives the whole card to you. You type it on the PC, as r9 uses the card whenever it runs from it. **Not yet:** a new r9 comes as an image of the whole card today, and writing that loses all files on it. How the r9 that checks permissions gets onto your card without that comes with M20-T10, and these steps are for that day. If you want a new image and no old files, you don't need them.

Do it right before the first start of the r9 that checks permissions, and start no older r9 on the card afterwards: that checks nothing, so anybody could change the owners again.

1. Halt r9, take every other card and stick out of the PC, put this card in, and find its name, as `checkpoints/S-69.md` says: it must be the card of 16039018496 bytes. Below it is `/dev/sdX`. In a reader that is built in it can be `/dev/mmcblk0`, and its first part is `/dev/mmcblk0p1`.
2. If the PC has mounted a part of the card by itself, unmount it with `sudo umount /dev/sdX1`, and don't eject it. A command that says `Device or resource busy` wants that.
3. Copy the card with the `dd` that is there; that file is the one to keep. Make a second one, and try the step on that:

       cd /home/dev/code/r9/r9-spike1
       cargo build -p xtask
       cp ../r9-sd-good.img ../r9-sd-try.img
       target/debug/xtask give r9 ../r9-sd-try.img
       target/debug/xtask give --write r9 ../r9-sd-try.img
       target/debug/xtask give r9 ../r9-sd-try.img

   The last line of the last command must say `all is done`. The size that they print is that of the copy, 536870912 bytes.
4. `sudo target/debug/xtask give r9 /dev/sdX`. The `sudo` is needed because a card belongs to root. This changes nothing. It prints how the disk is connected, `usb` for a reader in a USB port and `mmc` for one that is built in, its name, and its size, which must be that of step 1, how much of it is for the files of r9, which must be less than the 512 MiB that you copied, how many files would become yours, how many others can write now and in which directories those are, and under which name an `/adm` that is there would be kept.
5. `sudo target/debug/xtask give --write --size 16039018496 r9 /dev/sdX` does it. The size is there so that no other disk is taken for the card.
6. Take the card out, put it in again, look up its name again, unmount it as in step 2, and type the command of step 4 once more. It must say `all is done`. If it doesn't, do step 5 again, once. If it doesn't say so then either, don't use the card, and take the copy that you kept.

What it does:

- It repairs the file system first, if a stop in the middle of a change left it so.
- All files become yours, whoever they say they belong to, as anybody could set that. It doesn't judge what is in them: a script that somebody put into `/bin` before is yours too.
- Nobody else can write any of them afterwards. A file or directory that was open on purpose has to be opened again with `chmod`.
- `/adm` is made new. It has the users, the groups and the passwords, and belongs to `adm`: whoever could write there could give themselves any group, and so your files. It says that you own the machine and need no password. An `/adm` that is there is kept as `/adm.old`, which only you can read.
- If the power goes in the middle, or it ends with an error, type the same command again. If the card is too full, it says so before it changes anything.
- Done again later it does all of it again: passwords and groups that you have set since are then in `/adm.old` or `/adm.old1`, and no longer count.

It refuses a disk that can't be taken out, one that is mounted on the PC, a single partition, and one that isn't a card of r9's. It can't see that QEMU has an image open, so don't use it on one that runs. In r9 `diskfs -o` and `diskfs -O` do the same to a disk that isn't in use.
