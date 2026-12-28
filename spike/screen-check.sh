#!/bin/sh
# Boot the aarch64 kernel on a QEMU machine, wait until `screentest` has drawn,
# and compare a screenshot with the pattern it should draw.
# usage: screen-check.sh [machine]   (raspi4b | virt)
set -u
machine=${1:-raspi4b}
case "$machine" in
raspi4b) width=640 height=480 ;;
virt) width=1024 height=768 ;;
*)
    echo "screen-check $machine: unknown machine $machine" >&2; exit 2 ;;
esac
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
dir=$(mktemp -d)
limit=${BOOT_TIMEOUT:-30}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
args=$(cargo xtask qemu-args --arch aarch64 --machine "$machine") || exit 1
set -- $(echo "$args" | sed "s|-serial stdio|-serial file:$dir/log|")

mkfifo "$dir/monitor"
qemu-system-aarch64 "$@" -display none -monitor stdio -kernel "$kernel" \
    <"$dir/monitor" >"$dir/qemu" 2>&1 &
pid=$!
exec 3>"$dir/monitor"

# Wait until the command given succeeds.
wait_for() {
    i=0
    while [ $i -lt $((limit * 5)) ]; do
        "$@" 2>/dev/null && return 0
        sleep 0.2
        i=$((i + 1))
    done
    return 1
}

# The pattern as the pixels of a PPM file, one line of "r g b" per pixel.
pattern() {
    awk -v w=$width -v h=$height 'BEGIN {
        split("255 0 0,0 255 0,0 0 255,255 255 255,255 255 0,0 255 255,255 0 255,128 128 128", bars, ",")
        for (y = 0; y < h; y++) for (x = 0; x < w; x++) {
            grey = int(x * 256 / w)
            if (x == 0 || y == 0 || x == w - 1 || y == h - 1) print "255 255 255"
            else if (y < h * 3 / 4) print bars[int(x * 8 / w) + 1]
            else print grey, grey, grey
        }
    }'
}

status=1
if ! wait_for grep -qF 'screentest: drew '${width}x$height "$dir/log"; then
    echo "screen-check $machine: nothing was drawn"
else
    echo "screendump $dir/shot.ppm" >&3
    # The header is P6, the sizes and the largest value, on three lines.
    header=$(printf 'P6\n%d %d\n255\n' $width $height | wc -c)
    size=$((header + width * height * 3))
    full() { [ "$(wc -c <"$dir/shot.ppm")" -eq $size ]; }
    if ! wait_for full; then
        echo "screen-check $machine: no screenshot of ${width}x$height"
    else
        tail -c +$((header + 1)) "$dir/shot.ppm" | od -An -v -tu1 -w3 2>/dev/null | awk '{print $1, $2, $3}' >"$dir/got"
        [ -s "$dir/got" ] || tail -c +$((header + 1)) "$dir/shot.ppm" | od -An -v -tu1 |
            tr -s ' \n' '\n\n' | grep . | paste -d ' ' - - - >"$dir/got"
        pattern >"$dir/want"
        if cmp "$dir/got" "$dir/want"; then
            status=0
        else
            echo "screen-check $machine: the picture is not the pattern"
        fi
    fi
fi
kill $pid 2>/dev/null
wait $pid 2>/dev/null
exec 3>&-
if [ $status -ne 0 ]; then
    echo "---- console ----"; cat "$dir/log"
    [ -n "${KEEP_SHOT:-}" ] && cp "$dir/shot.ppm" "$KEEP_SHOT"
else
    echo "screen-check $machine: ok"
fi
rm -rf "$dir"
exit $status
