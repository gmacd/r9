#!/bin/sh
# Check a machine that has only a core of programs in memory, and the others on its disk, and
# the image of a card for a Raspberry Pi, with other programs that know its formats.
# usage: card-check.sh
# The kernel in target is then such a one: build it again for the other checks.
set -u
PATH=$PATH:/usr/sbin
cd "$(dirname "$0")/.." || exit 1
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
cargo xtask mkfs "$dir/disk" 64M target/user/card >/dev/null 2>&1 || fail "no image"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"
drive="-drive if=none,id=d0,format=raw,file=$dir/disk -device virtio-blk-device,drive=d0"
halted="init: all memory was given back"

run 'ls /boot/bin/wc; echo a b c | wc; lc /lib; echo kept >$home/note; whatis grep; halt' "$halted" "$drive"
has "^crowd: not tested"
has "ls: /boot/bin/wc: "
has " 1 *3 *6"
has "motd"
hasnt "another build"
hasnt "did not end"
cargo xtask fsck "$dir/disk" >/dev/null 2>&1 || fail "the disk is not in order"

run 'cat $home/note; echo a b c d | wc; halt' "$halted" "$drive"
has "kept"
has " 1 *4 *8"

run 'echo a | wc; echo shell^ed' "shelled" ""
has "init: no disk with the other programs"
hasnt " 1 *1 *2"

echo other >"$dir/build"
cp -r target/user/card "$dir/card" && cp "$dir/build" "$dir/card/lib/build"
cargo xtask mkfs "$dir/disk" 64M "$dir/card" >/dev/null 2>&1 || fail "no image"
run 'echo shell^ed' "shelled" "$drive"
has "^init: the programs on the disk are of another build"

sfdisk -l "$dir/card.img" >"$log" 2>&1 || fail "sfdisk"
has "card.img1 *2048 *133119 *131072 *64M *c "
has "card.img2 *133120 *262143 *129024 *63M *da "
dd if="$dir/card.img" bs=1M skip=1 count=64 of="$dir/boot" status=none
fsck.vfat -n "$dir/boot" >"$log" 2>&1 || fail "fsck.vfat"
if command -v grub-fstest >/dev/null; then
    while read -r name file; do
        grub-fstest "$dir/boot" cp "/$name" "$dir/out" && cmp "$dir/out" "$file" || fail "$name"
    done <<EOF
kernel_2712.img target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz
bcm2712-rpi-500.dtb aarch64/lib/bcm2712-rpi-500.dtb
EOF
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
echo "card-check: ok"
