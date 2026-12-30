#!/bin/sh
# Check a machine that has only a core of programs in memory, and the others on its disk, and
# the image of a card for a Raspberry Pi, with other programs that know its formats.
# usage: card-check.sh
# The machines start into windows where they can, with `wsys` from the disk.  There is a shell, and
# it can halt the machine, when `wsys` is not there, has no mouse and no keyboard, or hangs.
# The kernel in target is then such a one: build it again for the other checks.
set -u
PATH=$PATH:/usr/sbin
cd "$(dirname "$0")/.." || exit 1
. spike/room.sh
dir=$(mktemp -d)
log="$dir/console"
pid=
trap '[ -n "$pid" ] && kill -9 $pid 2>/dev/null; rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT PIPE TERM

fail() {
    echo "card-check: $1"
    tail -n 60 "$log"
    exit 1
}

# Boot with the options $3, type $1, and wait until $2 is at the end of a line.
run() {
    : >"$log"
    rm -f "$dir/keys"
    mkfifo "$dir/keys"
    # shellcheck disable=SC2086
    qemu-system-aarch64 $args $3 -display none -monitor none \
        -kernel target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz <"$dir/keys" >"$log" 2>&1 &
    pid=$!
    exec 3>"$dir/keys"
    await "init: starting rc"
    echo "$1" >&3
    await "$2"
    kill $pid
    wait $pid 2>/dev/null
    pid=
    exec 3>&-
}

await() {
    i=0
    until tr -d '\r' <"$log" | grep -q -e "$1\$"; do
        grep -qi panic "$log" && fail "panic"
        kill -0 $pid 2>/dev/null || fail "QEMU ended"
        [ $i -lt 900 ] || fail "missing: $1"
        sleep 0.1
        i=$((i + 1))
    done
}

has() { tr -d '\r' <"$log" | grep -q -e "$1" || fail "missing: $1"; }
hasnt() { ! tr -d '\r' <"$log" | grep -q -e "$1" || fail "there: $1"; }

: >"$log"
cargo xtask image --size 128M "$dir/card.img" >/dev/null 2>&1 || fail "no card"
cp -r target/user/card "$dir/card"
# Four shells that add to the history at once, after it was removed.
cat >"$dir/card/lib/many" <<'END'
rm $history
for(i in 1 2 3 4){
	for(j in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20) echo echo $i $j | rc -i >/dev/null >[2=1] &
	jobs=($jobs $apid)
}
for(i in $jobs) wait $i
echo kept `{wc -l <$history} `{ls -l $history}
END
echo "only on the disk" >"$dir/card/lib/extra"
cp target/user/card/bin/wc "$dir/card/bin/ls"
cargo xtask mkfs "$dir/disk" 64M "$dir/card" >/dev/null 2>&1 || fail "no image"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"
drive="-drive if=none,id=d0,format=raw,file=$dir/disk -device virtio-blk-device,drive=d0"
halted="init: all memory was given back"

run 'ls /boot/bin/wc; echo a b c | wc; lc /lib; cat /lib/extra; ls -d /lib; whatis grep; echo kept >$home/note; halt' "$halted" "$drive"
has "^crowd: not tested"
has "ls: /boot/bin/wc: "
has " 1 *3 *6"
has "motd"
has "^only on the disk"
has "^/lib"
has "^/bin/grep"
hasnt "another build"
hasnt "did not end"
cargo xtask fsck "$dir/disk" >/dev/null 2>&1 || fail "the disk is not in order"

window='while(! {mount /srv/wsys /mnt && test -d /mnt/1} >[2]/dev/null) sleep 1; cat /mnt/1/wctl; ps'
run "$window"'; cat $home/note; echo a b c d | wc; ls -l $history; " ls; rc /lib/many; halt' "$halted" "$drive"
has "40 60 900 600 visible"
has "^a-rw------- .*/lib/history"
has "^kept 80 a-rw------- "
has "^ls /boot/bin/wc; echo a b c | wc; "
has " wsys"
has "kept"
has " 1 *4 *8"
all_args=$args
args=$(echo "$args" | sed 's/-device qemu-xhci -device usb-kbd,id=kbd -device usb-mouse//')
run "$window; halt" "$halted" "$drive"
has "40 60 900 600 visible"
args=$all_args
run "mkdir \$home/bin; mkdir \$home/bin/rc; {echo '#!/bin/rc'; echo 'while() sleep 1000'} >\$home/bin/rc/wsys; halt" "$halted" "$drive"
run "while(! ps | grep ' wsys\$') sleep 1; echo a b c d e | wc; halt" "$halted" "$drive"
has " wsys"
has " 1 *5 *10"
run 'rm -r $home/bin; halt' "$halted" "$drive"

# A shell that halts the machine runs its sigexit, also one that another started, but one that hangs
# doesn't keep the machine.  A shell that can't tell init ends all the same.  Under load a shell can
# need longer than init waits.  Init says so then, and the run is repeated, as it shows nothing.
# The prompt of the shell may stand before it.
cut="^\(% \)*init: no longer waits for process"
says_bye() {
    for _ in 1 2 3 4 5; do
        run "$1" "$halted" "$drive"
        tr -d '\r' <"$log" | grep -q "$cut"
        was_cut=$?
        run 'cat $home/bye; rm $home/bye; echo shell^ed' "shelled" "$drive"
        [ $was_cut = 0 ] || break
    done
    [ $was_cut != 0 ] || fail "five times a shell had no time for its sigexit"
    has "bye 3"
}
bye='fn sigexit {for(i in 1 2 3) {echo bye $i >>$home/bye; ls / >/dev/null}}; halt'
says_bye "$bye"
says_bye "rc -c '$bye'"
run 'fn sigexit {while() sleep 1000}; halt' "$halted" "$drive"
has "$cut"
run 'init=99999; halt' "$halted" "$drive"
run 'rc -c halt & rc -c halt & @{halt}' "$halted" "$drive"

run 'mv /n/disk/bin /n/disk/old; mkdir /n/disk/bin; rm -r /n/disk/lib; halt' "$halted" "$drive"
hasnt "did not end"
run 'echo shell^ed' "shelled" "$drive"
has "^init: the disk has none of the other programs"

run 'echo a | wc; lc /boot; echo shell^ed' "shelled" ""
hasnt "mc: "
has "wsys: file does not exist"
has "^bin .*rc"
has "init: no disk with the other programs"
hasnt " 1 *1 *2 *$"

echo other >"$dir/build"
cp "$dir/build" "$dir/card/lib/build"
cargo xtask mkfs "$dir/disk" 64M "$dir/card" >/dev/null 2>&1 || fail "no image"
run 'echo shell^ed' "shelled" "$drive"
has "^init: the programs on the disk are of another build"

sfdisk -l "$dir/card.img" >"$log" 2>&1 || fail "sfdisk"
has "card.img1 *2048 *133119 *131072 *64M *c "
has "card.img2 *133120 *262143 *129024 *63M *da "
dd if="$dir/card.img" bs=1M skip=1 count=64 of="$dir/boot" status=none
fsck.vfat -n "$dir/boot" >"$log" 2>&1 || fail "fsck.vfat"
printf '%s\n' kernel=kernel_2712.img kernel_address=0x80000 device_tree=bcm2712-rpi-500.dtb \
    os_check=0 uart_2ndstage=1 framebuffer_depth=32 >"$dir/config.txt"
if command -v grub-fstest >/dev/null; then
    while read -r name file; do
        grub-fstest "$dir/boot" cp "/$name" "$dir/out" && cmp "$dir/out" "$file" || fail "$name"
    done <<EOF
config.txt $dir/config.txt
kernel_2712.img target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz
bcm2712-rpi-500.dtb aarch64/lib/bcm2712-rpi-500.dtb
EOF
else
    echo "card-check: no grub-fstest, so the firmware's files are not compared"
fi
args=$(cargo xtask qemu-args --arch aarch64 --machine raspi4b 2>/dev/null) || fail "no arguments"
card="-drive if=sd,format=raw,file=$dir/card.img"
run 'echo a b c | wc; echo kept >$home/note; halt' "$halted" "$card"
has "^init: /dev/sd0/fs is on /n/disk"
hasnt "not a file system"
has " 1 *3 *6"
cargo xtask fsck "$dir/card.img" >/dev/null 2>&1 || fail "the card is not in order"
run 'cat $home/note; echo shell^ed' "shelled" "$card"
has "kept"
dd if="$dir/card.img" bs=1M skip=1 count=64 status=none | cmp - "$dir/boot" || fail "the firmware's part was changed"

# A disk that can only be read, as is a card that says so.  QEMU has no such cards.
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"
cp "$dir/card.img" "$dir/locked"
run 'echo a b c | wc; echo x >/n/disk/new
touch /n/disk/bin/wc; echo kept >$home/note; cat $home/note; echo home $home; halt' \
    "$halted" "-drive if=none,id=d0,format=raw,readonly=on,file=$dir/locked -device virtio-blk-device,drive=d0"
has "^init: /dev/sd0/fs is on /n/disk, only read"
has " 1 *3 *6"
has "file system is only read"
has "kept"
has "home /tmp"
hasnt "did not end"
hasnt "another build"
cmp "$dir/card.img" "$dir/locked" || fail "a locked card was changed"

# A disk that can be written is taken before one that can't.
cargo xtask mkfs "$dir/other" 16M >/dev/null 2>&1 || fail "no image"
run 'echo home $home; halt' "$halted" \
    "-drive if=none,id=d0,format=raw,readonly=on,file=$dir/locked -device virtio-blk-device,drive=d0 \
    -drive if=none,id=d1,format=raw,file=$dir/other -device virtio-blk-device,drive=d1"
has "home /n/disk/usr/none"
run 'echo home $home; halt' "$halted" \
    "-drive if=none,id=d1,format=raw,file=$dir/other -device virtio-blk-device,drive=d1 \
    -drive if=none,id=d0,format=raw,readonly=on,file=$dir/locked -device virtio-blk-device,drive=d0"
has "home /n/disk/usr/none"

# A free block is marked as used: a locked disk isn't repaired, and there is a shell all the same.
python3 - "$dir/locked" <<'EOF' || fail "no damage"
import sys
FS, BITMAP, BLOCK = 133120 * 512, 2 * 4096, 129024 // 8 - 10
with open(sys.argv[1], 'r+b') as disk:
    at = FS + BITMAP + BLOCK // 8
    disk.seek(at)
    byte = disk.read(1)[0]
    assert byte >> BLOCK % 8 & 1 == 0
    disk.seek(at)
    disk.write(bytes([byte | 1 << BLOCK % 8]))
EOF
cp "$dir/locked" "$dir/before"
run 'echo shell^ed' "shelled" \
    "-drive if=none,id=d0,format=raw,readonly=on,file=$dir/locked -device virtio-blk-device,drive=d0"
has "needs a repair, but the disk can only be read"
has "^init: no disk with the other programs"
cmp "$dir/before" "$dir/locked" || fail "a locked disk was repaired"
echo "card-check: ok"
