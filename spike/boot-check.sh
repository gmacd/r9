#!/bin/sh
# Boot the aarch64 kernel under QEMU and check the console output.
# usage: boot-check.sh <machine> ...   (raspi4b | raspi4b-sd | virt | virt-8g | virt-core |
# virt-diskfs | virt-modules | virt-texts | virt-tail | virt-typed)
# Several machines given run side by side.  Each one's output is printed whole when all have ended, and
# one that fails, is killed or hangs fails the check.
# virt is the virt boots run one after another, since the whole selftest does not fit the time limit in
# one boot: virt-core, virt-diskfs, virt-modules, virt-texts and virt-tail each run a slice of the
# selftest, and virt-typed the USB checks and what is typed.  The others do all of theirs in one boot,
# so what the selftest leaves behind is found there.
# raspi4b-sd has an SD card, which is as the first disk of virt-8g.
# The machines start without the windows, as the checks need the whole screen, but for virt-8g, which
# has no screen: there the window system says so.
# virt-8g has two disks, new for each boot; the others have none.  sd0 is 16 MiB of zeros,
# whose first and last sectors begin with a line that says which they are.  sd1 is a file
# system that `cargo xtask mkfs` makes, in which `cargo xtask fsck` must find nothing wrong
# when the machine has stopped.
# Passes when every line of spike/boot-expect/<machine>.txt appears, in order,
# and no panic is printed, within the time limit.  The lines have the escapes of
# printf's %b, such as \0010 for a backspace.  One that starts with "!" is a text
# that must not appear between the line before it and the one after it, and one that starts
# with "!!" is a text that must not appear at all.
# The log of a boot that fails is kept in target/boot-check.  A kernel without the selftest is
# refused before it is booted.
# If spike/boot-expect/<machine>.in exists, it says what to type.  Each line is
# a text to wait for on the console, a "|", and the keys to type once it has
# been printed, with the escapes of printf's %b, such as \0003 for ^C.  The text
# is the end of a line, whose newline is waited for too, so that the echo of the
# keys does not land inside it.  QEMU on a busy host can let go of a key so late that it is
# repeated, which spoils a line.  So where the text has a "~" before it, the keys are typed
# again, after a ^C, when what the next line waits for has not come in 20 seconds.  With a "+"
# it is without the ^C, which would hide that a key ^C did nothing.
# On virt the console also plugs and unplugs the keyboard: a line "usb: unplug ..." takes it
# out, and "usb: plug ... full" or "... high" puts one of that speed in.  "usb: keys a ret"
# presses keys, "usb: hold a" one for longer, and "usb: mouse_move 1 1" or "usb: mouse_button 1"
# is for the mouse.  "usb: hub in" plugs in two hubs, one behind the other, with a keyboard, and
# "usb: hub out" takes all of that out.  Both come a second after the last key: QEMU has the
# newest keyboard let go of a key, whichever it was pressed on.
set -u
machine=${1:?machine}
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
. spike/room.sh
if [ "$machine" = virt ]; then
    # The virt boots, one after another: side by side they fail on a busy host, as the gate
    # found, and the whole selftest does not fit the time limit in one boot.
    failed=
    logs=
    if [ -n "${KEEP_LOG:-}" ]; then
        logs=$(mktemp -d)
        trap 'rm -rf "$logs"' EXIT
    fi
    for part in virt-core virt-diskfs virt-modules virt-texts virt-tail virt-typed; do
        if [ -n "$logs" ]; then
            KEEP_LOG="$logs/$part.log" "$root/spike/boot-check.sh" "$part" || failed="$failed $part"
        else
            "$root/spike/boot-check.sh" "$part" || failed="$failed $part"
        fi
    done
    if [ -n "$logs" ]; then
        cat "$logs"/*.log >"$KEEP_LOG"
        rm -rf "$logs"
        trap - EXIT
    fi
    [ -z "$failed" ] || echo "boot-check: failed:$failed"
    [ -z "$failed" ]
    exit
fi
if [ $# -gt 1 ]; then
    # shellcheck disable=SC2046
    set -- $(printf '%s\n' "$@" | sed 's/^virt$/virt-core virt-diskfs virt-modules virt-texts virt-tail virt-typed/')
    parts=$(mktemp -d)
    jobs=
    trap 'rm -rf "$parts"' EXIT
    trap 'kill $jobs 2>/dev/null; wait; exit 1' HUP INT TERM
    for part; do
        KEEP_LOG="${KEEP_LOG:+$parts/$part.log}" "$root/spike/boot-check.sh" "$part" >"$parts/$part" 2>&1 &
        jobs="$jobs $!"
    done
    failed=
    for job in $jobs; do
        wait "$job" || failed="$failed $1"
        echo "-- $1"
        cat "$parts/$1"
        shift
    done
    [ -n "${KEEP_LOG:-}" ] && cat "$parts"/*.log >"$KEEP_LOG"
    [ -z "$failed" ] || echo "boot-check: failed:$failed"
    [ -z "$failed" ]
    exit
fi
expect="$root/spike/boot-expect/$machine.txt"
# raspi4b takes twice as long as virt, and longer on a busy host.
case "$machine" in
raspi4b*) limit=${BOOT_TIMEOUT:-240} ;;
*) limit=${BOOT_TIMEOUT:-90} ;;
esac
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"

case "$machine" in
raspi4b | raspi4b-sd | virt-core | virt-diskfs | virt-modules | virt-texts | virt-tail | virt-typed | virt-8g) ;;
*)
    echo "boot-check: unknown machine $machine" >&2; exit 2 ;;
esac

# `cargo xtask image` and card-check.sh leave a kernel without the selftest, which no machine passes with.
[ -f "$kernel" ] || { echo "boot-check: no kernel: run cargo xtask dist --arch aarch64" >&2; exit 1; }
if ! gzip -dc "$kernel" | grep -aqF bin/selftest; then
    echo "boot-check: the kernel in target has no selftest: run cargo xtask dist --arch aarch64" >&2
    exit 1
fi

# Print QEMU's arguments for a machine and the options after it. On a loaded
# macOS host the tool has stuck in the dynamic loader before running, so it gets
# 60 seconds and three tries.
qemu_args() {
    try=0
    while [ $try -lt 3 ]; do
        try=$((try + 1))
        out=$(mktemp)
        cargo xtask qemu-args --arch aarch64 --machine "$@" >"$out" &
        job=$!
        ticks=0
        while kill -0 $job 2>/dev/null && [ $ticks -lt 120 ]; do
            sleep 0.5; ticks=$((ticks + 1))
        done
        if kill -0 $job 2>/dev/null; then
            pkill -P $job 2>/dev/null; kill $job 2>/dev/null; wait $job 2>/dev/null
            echo "boot-check: qemu-args stuck, try $try" >&2
            rm -f "$out"
            continue
        fi
        if wait $job; then cat "$out"; rm -f "$out"; return 0; fi
        rm -f "$out"; return 1
    done
    return 1
}

# Make the disk image $1, a sparse file.
make_disk() {
    dd if=/dev/zero of="$1" bs=512 seek=32768 count=0 2>/dev/null &&
        printf 'r9 disk: first sector\n' | dd of="$1" bs=512 conv=notrunc 2>/dev/null &&
        printf 'r9 disk: last sector\n' | dd of="$1" bs=512 seek=32767 conv=notrunc 2>/dev/null
}

# virt-8g is the machine without a screen and USB, and with disks.
log=
disk=
files=
tree=
fifo=
pid=
followers=
trap 'kill -9 $pid $followers 2>/dev/null; rm -rf "$log" "$disk" "$files" "$tree" "${fifo%/*}"' EXIT
trap 'exit 1' HUP INT TERM
log=$(mktemp)
if [ "$machine" = virt-8g ]; then
    disk=$(mktemp)
    files=$(mktemp)
    tree=$(mktemp -d)
    make_disk "$disk" || { echo "boot-check: no disk image" >&2; exit 1; }
    mkdir "$tree/sub" && echo "made by the host" >"$tree/hello" && seq 5000 >"$tree/sub/numbers" &&
        cargo xtask mkfs "$files" 16M "$tree" >/dev/null 2>&1 ||
        { echo "boot-check: no file system image" >&2; exit 1; }
    args=$(qemu_args virt --disk @disk@) || exit 1
    set -- $(echo "$args" | sed 's/-m 1G/-m 8G/; s/-device ramfb//; s/-device qemu-xhci -device usb-kbd,id=kbd -device usb-mouse//')
    file=$(printf '%s' "$disk" | sed 's/,/,,/g')
    for arg; do
        shift
        case "$arg" in
        *@disk@*) arg="${arg%%@disk@*}$file${arg#*@disk@}" ;;
        esac
        set -- "$@" "$arg"
    done
    file=$(printf '%s' "$files" | sed 's/,/,,/g')
    # The device that QEMU is given last is the first in its device tree.
    set -- -drive "if=none,file=$file,format=raw,id=d1" -device virtio-blk-device,drive=d1 "$@"
elif [ "$machine" = raspi4b-sd ]; then
    disk=$(mktemp)
    make_disk "$disk" || { echo "boot-check: no disk image" >&2; exit 1; }
    args=$(qemu_args raspi4b --no-windows) || exit 1
    set -- $args -drive "if=sd,file=$(printf '%s' "$disk" | sed 's/,/,,/g'),format=raw"
else
    args=$(qemu_args "${machine%-*}" --no-windows) || exit 1
    set -- $args
fi

input="$root/spike/boot-expect/$machine.in"
# How often to look, five times a second, before keys are typed again.
AGAIN=100
fifo=$(mktemp -d)/keys
mkfifo "$fifo"
monitor=none
if [ "$machine" = virt-typed ]; then
    mkfifo "$fifo.in" "$fifo.out"
    # Opened to read as well, so that neither side waits for the other to open its end.
    exec 4<>"$fifo.in" 5<>"$fifo.out"
    monitor="pipe:$fifo"
fi
qemu-system-aarch64 "$@" -display none -monitor "$monitor" -kernel "$kernel" <"$fifo" >"$log" 2>&1 &
pid=$!
exec 3>"$fifo"

cr=$(printf '\r')

# Do on QEMU's monitor what the console asks for, line by line, as soon as it does.
plug_as_told() {
    while IFS= read -r line; do
        line=${line%"$cr"}
        # The shell's prompt comes first when the command was typed before it.
        while [ "$line" != "${line#"% "}" ]; do line=${line#"% "}; done
        case "$line" in
        "usb: unplug "*) echo "device_del kbd" >&4 ;;
        "usb: plug "*full*) echo "device_add usb-kbd,id=kbd,usb_version=1" >&4 ;;
        "usb: plug "*high*) echo "device_add usb-kbd,id=kbd" >&4 ;;
        "usb: hub in")
            echo "device_add usb-hub,id=hub,port=3" >&4
            echo "device_add usb-hub,id=hub2,port=3.2" >&4
            echo "device_add usb-kbd,id=kbd2,port=3.2.1" >&4 ;;
        "usb: hub out") echo "device_del hub" >&4 ;;
        "usb: hold "*) echo "sendkey ${line#usb: hold } 1500" >&4 ;;
        "usb: keys "*) for key in ${line#usb: keys }; do echo "sendkey $key 40"; sleep 0.1; done >&4 ;;
        "usb: mouse_"*) echo "${line#usb: }" >&4 ;;
        esac
    done
}
if [ "$machine" = virt-typed ]; then
    mkfifo "$fifo.log"
    tail -n +1 --pid=$pid -f "$log" >"$fifo.log" 2>/dev/null &
    followers=$!
    plug_as_told <"$fifo.log" &
    followers="$followers $!"
    cat <&5 >/dev/null &
    followers="$followers $!"
fi
step=1
next=$(sed -n 1p "$input" 2>/dev/null)
last=$(tail -n 1 "$expect")
again=
typed=0
i=0
# QEMU can end while keys are typed.
trap '' PIPE
ended=
while [ $i -lt $((limit * 5)) ]; do
    if grep -q -e "panic" -e "selftest: failed" "$log" || grep -qF -e "$last" "$log"; then break; fi
    kill -0 $pid 2>/dev/null || { ended=yes; break; }
    wanted=${next%%|*}
    if [ -n "$next" ] && grep -qF -e "${wanted#[~+]}$cr" "$log"; then
        printf '%b' "${next#*|}" >&3
        again=
        first=
        case "$wanted" in
        "~"*) again=${next#*|}; first='\0003' ;;
        "+"*) again=${next#*|} ;;
        esac
        typed=$i
        step=$((step + 1))
        next=$(sed -n "${step}p" "$input")
    elif [ -n "$again" ] && [ $((i - typed)) -eq $AGAIN ]; then
        echo "boot-check $machine: typed again: $again"
        printf '%b' "$first" >&3
    elif [ -n "$again" ] && [ $((i - typed)) -gt $AGAIN ]; then
        printf '%b' "$again" >&3
        typed=$i
    fi
    sleep 0.2
    i=$((i + 1))
done
trap - PIPE
# It may have printed the last line and ended since that was looked for.
if grep -qF -e "$last" "$log"; then ended=; fi
# The stack comes after the message of a panic.
if grep -q "panic" "$log"; then sleep 1; fi
kill $pid 2>/dev/null
# One that is stopped or stuck doesn't end by that.
ticks=0
while kill -0 $pid 2>/dev/null && [ $ticks -lt 50 ]; do sleep 0.1; ticks=$((ticks + 1)); done
kill -9 $pid 2>/dev/null
wait $pid 2>/dev/null
pid=
exec 3>&-
if [ -n "$followers" ]; then
    kill $followers 2>/dev/null
    wait $followers 2>/dev/null
    followers=
    exec 4>&- 5>&-
fi
rm -r "${fifo%/*}"

status=0
if [ -n "$ended" ]; then
    echo "boot-check $machine: QEMU ended by itself"; status=1
fi
if grep -q -i "panic" "$log"; then
    echo "boot-check $machine: panic"; status=1
fi
pos=0
checked=0
absent=
while IFS= read -r want || [ -n "$want" ]; do
    [ -z "$want" ] && continue
    want=$(printf '%b' "$want")
    case "$want" in
    !!*)
        if grep -qF -e "${want#!!}" "$log"; then
            echo "boot-check $machine: must not appear: ${want#!!}"; status=1; break
        fi
        continue ;;
    !*)
        absent=${want#!}; continue ;;
    esac
    checked=$((checked + 1))
    n=$(tail -n +$((pos + 1)) "$log" | grep -nF -e "$want" | head -n 1 | cut -d: -f1)
    if [ -z "$n" ]; then
        echo "boot-check $machine: missing: $want"; status=1; break
    fi
    if [ -n "$absent" ] &&
        tail -n +$((pos + 1)) "$log" | head -n "$n" | grep -qF -e "$absent"; then
        echo "boot-check $machine: must not appear before $want: $absent"; status=1; break
    fi
    absent=
    pos=$((pos + n))
done < "$expect"
if [ $checked -eq 0 ] && [ $status -eq 0 ]; then
    echo "boot-check $machine: nothing expected"; status=1
fi
if [ -n "$files" ] && ! found=$(cargo xtask fsck "$files" 2>&1); then
    echo "boot-check $machine: the file system is not whole: $found"; status=1
fi
if [ $status -ne 0 ]; then
    if ! { seq 20000 >"$log.more"; } 2>/dev/null; then
        echo "boot-check $machine: no room beside $log, so the console's log may be cut short"
    fi
    rm -f "$log.more"
    kept="$root/target/boot-check/$machine-$(date +%Y%m%d-%H%M%S)-$$.log"
    mkdir -p "${kept%/*}" && cp "$log" "$kept" && echo "boot-check $machine: log kept in $kept"
    echo "---- console ----"; cat "$log"
else
    echo "boot-check $machine: ok"
fi
[ -n "${KEEP_LOG:-}" ] && cp "$log" "$KEEP_LOG"
rm -f "$log"
exit $status
