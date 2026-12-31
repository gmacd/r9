#!/bin/sh
# Check how many requests an SD card gets, under QEMU's raspi4b.
# usage: reads-check.sh
# Starting a program of 270 KB for the first time may read each of its blocks once, starting it
# again may read none, and neither may saving a file over an old one, which has a limit for its
# writes too.  The start that reads none writes only the shell's history.  QEMU's trace has the requests.  They are counted and not timed, so a busy host
# changes nothing.
set -u
cd "$(dirname "$0")/.." || exit 1
. spike/room.sh
dir=$(mktemp -d)
log="$dir/console" trace="$dir/trace"
pid=
trap '[ -n "$pid" ] && kill -9 $pid 2>/dev/null; rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT PIPE TERM

fail() {
    echo "reads-check: $1"
    echo "---- console ----"
    cat "$log"
    exit 1
}

# Wait for the line $1.
await() {
    i=0
    until tr -d '\r' <"$log" | grep -q "$1\$"; do
        grep -qi panic "$log" && fail "panic"
        kill -0 $pid 2>/dev/null || fail "QEMU ended"
        [ $i -lt 1200 ] || fail "missing: $1"
        sleep 0.1
        i=$((i + 1))
    done
}

# How many commands the card has had that match $1.
count() { grep -cE "sdcard_normal_command.*($1)\b" "$trace"; }

# Run the command $2, which may read $3 times and write $4 times, for the message $1.
turns=0
run() {
    turns=$((turns + 1))
    reads=$(count 'CMD17|CMD18') writes=$(count 'CMD24|CMD25')
    echo "$2; echo tu^rn $turns" >&3
    await "turn $turns"
    reads=$(($(count 'CMD17|CMD18') - reads)) writes=$(($(count 'CMD24|CMD25') - writes))
    [ $reads -le "$3" ] || fail "$1: $reads reads, and not $3 at most"
    [ $writes -le "$4" ] || fail "$1: $writes writes, and not $4 at most"
    said="${said:+$said, }$1 $reads and $writes"
}

: >"$log"
: >"$trace"
said=
args=$(cargo xtask qemu-args --arch aarch64 --machine raspi4b --no-windows 2>/dev/null) || fail "no arguments"
mkdir "$dir/files"
head -c 270000 /dev/zero | tr '\0' x >"$dir/files/program"
cargo xtask mkfs --part fs "$dir/card" 16M "$dir/files" >/dev/null 2>&1 || fail "no image"
mkfifo "$dir/keys"
# shellcheck disable=SC2086
qemu-system-aarch64 $args -drive "if=sd,format=raw,file=$dir/card" -display none -monitor none \
    -kernel target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz -D "$trace" \
    -trace sdcard_normal_command <"$dir/keys" >"$log" 2>&1 &
pid=$!
exec 3>"$dir/keys"
await "init: starting rc"
run "the first command" "sed 200q /rc/bin/powertest >/tmp/file" 60 16
# Its 66 blocks, the pointers to them, and what leads to it.
run "a program" "cat /n/disk/program >/tmp/copy" 72 6
run "the same again" "cat /n/disk/program >/tmp/copy" 0 2
run "a new file" "cp /tmp/file \$home/file" 8 12
run "a file over it" "cp /tmp/file \$home/file" 0 22
kill $pid
wait $pid 2>/dev/null
pid=
echo "reads-check: ok, reads and writes: $said"
