#!/bin/sh
# Check a machine that has only a core of programs in memory, and the others on its disk.
# usage: card-check.sh
# The kernel in target is then such a one: build it again for the other checks.
set -u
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
cargo xtask dist --arch aarch64 --core >/dev/null 2>&1 || fail "no kernel"
cargo xtask mkfs "$dir/disk" 64M target/user/card >/dev/null 2>&1 || fail "no image"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"
drive="-drive if=none,id=d0,format=raw,file=$dir/disk -device virtio-blk-device,drive=d0"
halted="init: all memory was given back"

run 'ls /boot/bin/wc; echo a b c | wc; lc /lib; echo kept >$home/note; whatis grep; halt' "$halted" "$drive"
has "^crowd: not tested"
has "ls: /boot/bin/wc: "
has "^ *1 *3 *6"
has "motd"
hasnt "another build"
hasnt "did not end"
cargo xtask fsck "$dir/disk" >/dev/null 2>&1 || fail "the disk is not in order"

run 'cat $home/note; echo a b c d | wc; halt' "$halted" "$drive"
has "kept"
has "^ *1 *4 *8"

run 'echo a | wc; echo shell^ed' "shelled" ""
has "init: no disk with the other programs"
hasnt "^ *1 *1 *2"

echo other >"$dir/build"
cp -r target/user/card "$dir/card" && cp "$dir/build" "$dir/card/lib/build"
cargo xtask mkfs "$dir/disk" 64M "$dir/card" >/dev/null 2>&1 || fail "no image"
run 'echo shell^ed' "shelled" "$drive"
has "^init: the programs on the disk are of another build"
echo "card-check: ok"
