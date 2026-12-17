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
    Darwin-arm64) platform=macos-arm64; hash=56c33d304b8b105a43663a8c1a6b2df69178b974c78989ac2d2b84bf358f8b81 ;;
    Linux-x86_64) platform=linux-x86_64; hash=29ebcba011f394d48a5640593c1560c660963eb6d5d4c34b07f126dc2566040f ;;
    Linux-aarch64) platform=linux-arm64; hash=3fb40c986b8457ca655ffe9083f91388006ec600a35ea1487c38f8ef984f106f ;;
    *) echo 'No pinned Shen/JIT archive for this system' >&2; exit 1 ;;
esac
if [ ! -d .deps/jit ]; then
    fetch "https://github.com/tizoc/shen-jit/releases/download/v0.21/shen-jit-0.21-$platform.tar.gz" "$hash" .deps/jit
fi
if [ ! -d .deps/kernel ]; then
    fetch https://github.com/Shen-Language/shen-sources/releases/download/shen-43.9/ShenOSKernel-43.9.tar.gz \
        c1f15da146c3b32e901925eacfba957dc7a2ba9908e1a4cc258a4d9e7374f63d .deps/kernel
fi
