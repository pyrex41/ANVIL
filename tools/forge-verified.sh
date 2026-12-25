#!/usr/bin/env bash
# Phase 4 proof-gated closed-binary emission:
#   1. Untrusted ANVIL emits a proof-carrying bundle (spec.kl, residual.kl, entry.kl, certificate.json).
#   2. Buri verifies digest integrity (anvil-check) and, with BURI_PROVE=1 by default
#      (set BURI_PROVE=0 for check-only mode without HOL4), HOL4 K14 equivalence (anvil-prove).
#   3. A fresh shen-jit-stlib process loads ONLY residual.kl + entry.kl (never ANVIL/THORN)
#      and calls shen-jit.save-closed to emit the standalone native binary.
set -euo pipefail

if [[ $# -lt 4 ]]; then
  echo "usage: forge-verified.sh SOURCE ENTRY OUT BUNDLE_DIR [FN ...]" >&2
  exit 2
fi

SOURCE=$1
ENTRY=$2
OUT=$3
BUNDLE=$4
shift 4

ROOT=$(cd "$(dirname "$0")/.." && pwd)
ANVIL_BIN="${ANVIL_BIN:-$ROOT/build/anvil}"
BURI_DIR="${BURI_DIR:-$ROOT/../buri}"
JIT_DIR="${JIT_DIR:-$ROOT/.deps/jit}"
STLIB="${STLIB:-$JIT_DIR/shen-jit-stlib}"

mkdir -p "$BUNDLE"

# 1. Emit untrusted bundle (no native binary emitted by ANVIL).
"$ANVIL_BIN" forge --buri-bundle "$BUNDLE" "$SOURCE" -e "$ENTRY" -o /dev/null "$@"

# 2. Proof gate in Buri (abort immediately on any failure).
make -C "$BURI_DIR" anvil-check ANVIL_BUNDLE="$BUNDLE"
if [[ "${BURI_PROVE:-1}" == "1" ]]; then
  make -C "$BURI_DIR" anvil-prove ANVIL_BUNDLE="$BUNDLE"
fi

# 3. Fresh shen-jit-stlib closed-binary emission over verified residual.kl + entry.kl only.
"$STLIB" eval \
  -e "(map (fn eval-kl) (read-file \"$BUNDLE/residual.kl\"))" \
  -e "(map (fn eval-kl) (read-file \"$BUNDLE/entry.kl\"))" \
  -e "(shen-jit.save-closed \"$OUT\" $ENTRY [[] []])" >/dev/null

echo "[ANVIL] Emitted verified closed binary: $OUT"
