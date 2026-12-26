#!/bin/sh
# Fetch published archives into private staging directories before installing.
set -eu
mkdir -p .deps
tmp=$(mktemp -d .deps/fetch.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
fetch() {
    curl -fLsS --retry 2 --max-time 120 "$1" -o "$tmp/archive"
    if command -v sha256sum >/dev/null; then
        echo "$2  $tmp/archive" | sha256sum -c -
    else
        echo "$2  $tmp/archive" | shasum -a 256 -c -
    fi
    mkdir "$tmp/tree"
    tar -xzf "$tmp/archive" --strip-components=1 -C "$tmp/tree"
    mv "$tmp/tree" "$3"
}
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) platform=macos-arm64; hash=091832577ed3eccd357395756d76bea63859cd9fcd77a3559fc39e4c1b98d762 ;;
    Linux-x86_64) platform=linux-x86_64; hash=acff204e77a8aed6d09e4a92ccdf52bd7aafaae494f4089532c0235fb0b1ed75 ;;
    Linux-aarch64) platform=linux-arm64; hash=4caf9cb40478720d46978c80b26232d49f337488854b02538d1d757ac7106585 ;;
    *) echo 'No pinned Shen/JIT archive for this system' >&2; exit 1 ;;
esac
if [ ! -d .deps/jit ]; then
    fetch "https://github.com/tizoc/shen-jit/releases/download/v0.23/shen-jit-0.23-$platform.tar.gz" "$hash" .deps/jit
fi
if [ ! -d .deps/kernel ]; then
    fetch https://github.com/Shen-Language/shen-sources/releases/download/shen-43.9/ShenOSKernel-43.9.tar.gz \
        c1f15da146c3b32e901925eacfba957dc7a2ba9908e1a4cc258a4d9e7374f63d .deps/kernel
fi
