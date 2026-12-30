#!/bin/sh
# Build a kernel with Doom, and play the game's first demo in it under QEMU.
# usage: doom-check.sh <wad> [virt | raspi4b]
# Passes when the demo has as many tics as it has everywhere, which for the shareware game
# doom1.wad 1.9 is 5026.  The kernel in target is then one with Doom: build it again for
# the other checks.
set -u
wad=$(realpath "${1:?wad}")
machine=${2:-raspi4b}
cd "$(dirname "$0")/.." || exit 1
. spike/room.sh
cargo xtask dist --arch aarch64 --doom "$wad" || exit 1
args=$(cargo xtask qemu-args --arch aarch64 --machine "$machine" --no-windows) || exit 1
log=$(mktemp)
# In a directory of its own, so that a grep over /tmp/* does not read the keys.
fifo=$(mktemp -d)/keys
mkfifo "$fifo" || exit 1
pid=
trap 'rm -rf "$log" "${fifo%/*}"; [ -z "$pid" ] || kill "$pid" 2>/dev/null' EXIT
trap 'exit 1' INT TERM
# shellcheck disable=SC2086
qemu-system-aarch64 $args -display none -monitor none \
    -kernel target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz <"$fifo" >"$log" 2>&1 &
pid=$!
exec 3>"$fifo"
typed=
i=0
while [ $i -lt $((${DOOM_TIMEOUT:-180} * 5)) ]; do
    if [ -z "$typed" ] && grep -q "init: starting rc" "$log"; then
        echo "doom -timedemo demo1" >&3
        typed=1
    fi
    if grep -q -e "gametics in" -e "panic" "$log"; then break; fi
    kill -0 $pid 2>/dev/null || break
    sleep 0.2
    i=$((i + 1))
done
kill $pid 2>/dev/null
wait $pid 2>/dev/null
pid=
exec 3>&-
if grep "timed 5026 gametics" "$log"; then
    echo "doom-check $machine: ok"
else
    tail -n 20 "$log"
    echo "doom-check $machine: failed"
    exit 1
fi
