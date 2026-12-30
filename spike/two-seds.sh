#!/bin/sh
# Put a second `sed` into the next image, for `sedspeed` on the board (decision 67).
# usage: two-seds.sh [remove]
# `sednonleaf` has frame pointers only in functions that call others.  It goes to user/archive/bin,
# which git should not get: `two-seds.sh remove` takes it away again.
set -eu
cd "$(dirname "$0")/.."
out=user/archive/bin
rm -f "$out/sednonleaf"
if [ "${1:-}" = remove ]; then
    rmdir "$out" 2>/dev/null || :
    exit
fi
target=aarch64-unknown-none
cargo build --manifest-path user/Cargo.toml --bin sed --target-dir target/two-seds --target $target \
    -Z build-std=core,alloc --config "build.rustflags='-Clink-args=-T$PWD/user/lib/user.ld \
    -Clink-args=-zmax-page-size=4096 -Zunstable-options -Cforce-frame-pointers=non-leaf'"
mkdir -p "$out"
cp target/two-seds/$target/debug/sed "$out/sednonleaf"
echo "two-seds: $out/sednonleaf is made; now build the image"
