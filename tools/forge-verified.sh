#!/usr/bin/env bash
# Phase 4 proof-gated closed-binary / closed-library emission:
#   1. Untrusted ANVIL emits a proof-carrying bundle (spec.kl, residual.kl, entry.kl, certificate.json).
#   2. Buri verifies digest integrity (anvil-check) and, with BURI_PROVE=1 by default
#      (set BURI_PROVE=0 for check-only mode without HOL4), HOL4 K14 equivalence (anvil-prove).
#   3. A fresh shen-jit-stlib process loads ONLY residual.kl + entry.kl (never ANVIL/THORN)
#      and calls either shen-jit.save-closed (default executable) or shen-jit's
#      tools/shen0/save-library.shen + runtime.shen --closed-library (--shared).
set -euo pipefail

usage() {
  echo "usage: forge-verified.sh [--assume-laws] [--shared|--shen0-lib] SOURCE ENTRY OUT BUNDLE_DIR [FN ...]" >&2
  exit 2
}

# Laws are used only behind a check of the inputs, unless --assume-laws comes first.
LAWS=()
if [[ $# -ge 1 && "$1" == "--assume-laws" ]]; then
  LAWS=(--assume-laws)
  shift
fi

SHARED=0
SHEN0_LIB=0
if [[ $# -ge 1 && "$1" == "--shared" ]]; then
  SHARED=1
  shift
elif [[ $# -ge 1 && "$1" == "--shen0-lib" ]]; then
  SHEN0_LIB=1
  shift
fi

if [[ $# -lt 4 ]]; then
  usage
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
"$ANVIL_BIN" forge ${LAWS[@]+"${LAWS[@]}"} --buri-bundle "$BUNDLE" "$SOURCE" -e "$ENTRY" -o /dev/null "$@"

# 2. Proof gate in Buri (abort immediately on any failure).
make -C "$BURI_DIR" anvil-check ANVIL_BUNDLE="$BUNDLE"
if [[ "${BURI_PROVE:-1}" == "1" ]]; then
  make -C "$BURI_DIR" anvil-prove ANVIL_BUNDLE="$BUNDLE"
fi

# 3a. --shen0-lib mode: zero-VM, zero-GC native .dylib/.so via direct KLambda -> .shen0 lowering.
if [[ "$SHEN0_LIB" -eq 1 ]]; then
  FALLBACK_JIT_REPO="${SHEN_JIT_REPO:-$ROOT/../shen-jit}"
  if [[ -f "$JIT_DIR/tools/shen0/shared.shen" ]]; then
    SHEN_JIT_ROOT="$JIT_DIR"
  elif [[ -f "$FALLBACK_JIT_REPO/tools/shen0/shared.shen" ]]; then
    SHEN_JIT_ROOT="$FALLBACK_JIT_REPO"
  else
    echo "[ANVIL] --shen0-lib requires tools/shen0/shared.shen (set SHEN_JIT_REPO)" >&2
    exit 1
  fi
  os=$(uname -s); arch=$(uname -m)
  case "${os}:${arch}" in
    Darwin:arm64) TARGET="macos-arm64"; PLATFORM="macos" ;;
    Linux:aarch64|Linux:arm64) TARGET="linux-arm64"; PLATFORM="linux" ;;
    Linux:x86_64|Linux:amd64) TARGET="linux-x86-64"; PLATFORM="linux" ;;
    *) echo "[ANVIL] Unsupported platform for --shen0-lib: ${os}/${arch}" >&2; exit 1 ;;
  esac
  TARGET="${SHEN0_TARGET:-$TARGET}"
  OUT_ABS=$(python3 -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$OUT")
  OUT_DIR=$(dirname "$OUT_ABS")
  OUT_BASE=$(basename "$OUT_ABS")
  OUT_STEM="${OUT_BASE%.*}"
  HEADER_ABS="$OUT_DIR/$OUT_STEM.h"
  mkdir -p "$OUT_DIR"
  S0_WORK=$(mktemp -d "${TMPDIR:-/tmp}/anvil-shen0.XXXXXX")
  trap 'rm -rf "$S0_WORK"' EXIT
  "$ANVIL_BIN" lower-shen0 "$BUNDLE/residual.kl" "$S0_WORK/module.shen0" "$PLATFORM" "$@"
  cp "$S0_WORK/module.shen0" "$BUNDLE/module.shen0"
  (
    cd "$SHEN_JIT_ROOT"
    unset SHEN_JIT_IMAGE
    SHEN_JIT_PATH=lib "$STLIB" script tools/shen0/shared.shen --smt "$TARGET" "$S0_WORK/module.shen0" "$OUT_ABS" >/dev/null
  )
  if [[ "$TARGET" == "macos-arm64" ]] && command -v codesign >/dev/null 2>&1; then
    codesign -s - -f "$OUT_ABS" >/dev/null 2>&1
  fi
  python3 - "$S0_WORK/module.shen0" "$HEADER_ABS" <<'PYH'
import re, sys
src = open(sys.argv[1], "r", encoding="utf-8").read()
exports = re.findall(r'\(c-export\s+"([A-Za-z_][A-Za-z0-9_]*)"\s+([A-Za-z0-9_.-]+)\)', src)
lines = ["#pragma once", "#include <stdint.h>", "#ifdef __cplusplus", 'extern "C" {', "#endif"]
for cname, wname in exports:
    m = re.search(rf'\(define\s+{re.escape(wname)}\s+\{{([^}}]+)\}}', src)
    arity = m.group(1).count("-->") if m else 1
    params = ", ".join(f"int64_t a{i}" for i in range(arity))
    lines.append(f"int64_t {cname}({params});")
lines += ["#ifdef __cplusplus", "}", "#endif", ""]
open(sys.argv[2], "w", encoding="utf-8").write("\n".join(lines))
PYH
  CODE_HASH_FILE="$OUT.code.sha256"
  if [[ "$TARGET" == *arm64* && -f "$BURI_DIR/scripts/extract-arm64-code.py" ]]; then
    text_sha=$(python3 -B "$BURI_DIR/scripts/extract-arm64-code.py" "$OUT_ABS" | \
      python3 -c 'import json, sys; print(json.load(sys.stdin)["text_sha256"])')
    printf '%s  %s\n' "$text_sha" "$OUT" > "$CODE_HASH_FILE"
  else
    shasum -a 256 "$OUT_ABS" > "$CODE_HASH_FILE"
  fi
  # Optional/default HOL4 K14 proof over the actual emitted ARM64 bytes when BURI_PROVE=1 and factor_fold is exported.
  if [[ "${BURI_PROVE:-1}" == "1" && "$TARGET" == *arm64* && -f "$BURI_DIR/atlas/integration/AnvilBinaryVerifyScript.sml" ]]; then
    if python3 -B "$BURI_DIR/scripts/extract-arm64-code.py" "$OUT_ABS" --symbol anvil_fn_factor_fold --emit-sexp "$S0_WORK/factor_fold.arm64.kl" >/dev/null 2>&1; then
      cp "$BURI_DIR/atlas/integration/AnvilBinaryVerifyScript.sml" "$S0_WORK/"
      HOL_BIN="${HOL4_ROOT:-$BURI_DIR/.tools/hol4-k14}/bin"
      (cd "$S0_WORK" && "$HOL_BIN/Holmake" -I "$BURI_DIR/hol4/shen0" -I "$BURI_DIR/_build/anvil/base" --no_prereqs -j1 AnvilBinaryVerifyTheory.uo) >/dev/null
      (cd "$S0_WORK" && { printf 'val _ = loadPath := "%s/hol4/shen0" :: "%s/_build/anvil/base" :: !loadPath;\n' "$BURI_DIR" "$BURI_DIR"; cat "$BURI_DIR/atlas/integration/anvil_binary_audit.sml"; } | "$HOL_BIN/hol" | grep -qx "ANVIL_BINARY_VERIFY_OK")
      echo "[ANVIL] Verified emitted ARM64 binary bytes in HOL4 K14"
    fi
  fi
  echo "[ANVIL] Emitted zero-runtime Shen/0 library: $OUT"
  exit 0
fi

# 3. Default mode: closed standalone executable.
if [[ "$SHARED" -eq 0 ]]; then
  "$STLIB" eval \
    -e "(map (fn eval-kl) (read-file \"$BUNDLE/residual.kl\"))" \
    -e "(map (fn eval-kl) (read-file \"$BUNDLE/entry.kl\"))" \
    -e "(shen-jit.save-closed \"$OUT\" $ENTRY [[] []])" >/dev/null

  echo "[ANVIL] Emitted verified closed binary: $OUT"
  exit 0
fi

# --shared mode: closed C-callable shared library (.dylib/.so) + .h header.
abs_path() {
  python3 -c 'import os, sys; print(os.path.abspath(sys.argv[1]))' "$1"
}

sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1"
  else
    sha256sum "$1"
  fi
}

sha256_stream() {
  local label=$1
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 | awk -v f="$label" '{print $1 "  " f}'
  else
    sha256sum | awk -v f="$label" '{print $1 "  " f}'
  fi
}

detect_shen0_target() {
  if [[ -n "${SHEN0_TARGET:-}" ]]; then
    printf '%s\n' "$SHEN0_TARGET"
    return
  fi
  local os arch
  os=$(uname -s)
  arch=$(uname -m)
  case "${os}:${arch}" in
    Darwin:arm64) printf 'macos-arm64\n' ;;
    Linux:aarch64|Linux:arm64) printf 'linux-arm64\n' ;;
    Linux:x86_64|Linux:amd64) printf 'linux-x86-64\n' ;;
    *)
      echo "[ANVIL] Unsupported platform for --shared: ${os}/${arch} (set SHEN0_TARGET)" >&2
      return 1
      ;;
  esac
}

FALLBACK_JIT_REPO="${SHEN_JIT_REPO:-$ROOT/../shen-jit}"
if [[ -f "$JIT_DIR/tools/shen0/save-library.shen" ]]; then
  SHEN_JIT_ROOT="$JIT_DIR"
elif [[ -f "$FALLBACK_JIT_REPO/tools/shen0/save-library.shen" ]]; then
  SHEN_JIT_ROOT="$FALLBACK_JIT_REPO"
else
  echo "[ANVIL] --shared requires tools/shen0/save-library.shen (checked '$JIT_DIR' and '$FALLBACK_JIT_REPO'; set SHEN_JIT_REPO)" >&2
  exit 1
fi

SAVE_LIB_SCRIPT="$SHEN_JIT_ROOT/tools/shen0/save-library.shen"
RUNTIME_SCRIPT="$SHEN_JIT_ROOT/tools/shen0/runtime.shen"
if [[ ! -f "$RUNTIME_SCRIPT" ]]; then
  echo "[ANVIL] --shared requires tools/shen0/runtime.shen under '$SHEN_JIT_ROOT'" >&2
  exit 1
fi

TARGET=$(detect_shen0_target)
BUNDLE_ABS=$(abs_path "$BUNDLE")
OUT_ABS=$(abs_path "$OUT")
OUT_DIR=$(dirname "$OUT_ABS")
OUT_BASE=$(basename "$OUT_ABS")
OUT_STEM="${OUT_BASE%.*}"
if [[ -z "$OUT_STEM" || "$OUT_STEM" == "$OUT_BASE" ]]; then
  OUT_STEM="$OUT_BASE"
fi
HEADER_ABS="$OUT_DIR/$OUT_STEM.h"
mkdir -p "$OUT_DIR"

WORK=$(mktemp -d "${TMPDIR:-/tmp}/anvil-shared.XXXXXX")
trap 'rm -rf "$WORK"' EXIT

LIBRARY=$(python3 - "$OUT_STEM" "${LIBRARY_NAME:-}" <<'PY'
import re, sys

stem, override = sys.argv[1], sys.argv[2]
if override:
    name = override
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise SystemExit(f"[ANVIL] invalid LIBRARY_NAME: {name!r}")
else:
    raw = stem
    if raw.startswith("lib") and len(raw) > 3 and raw[3].isalpha():
        raw = raw[3:]
    name = re.sub(r"[^A-Za-z0-9_]", "_", raw)
    if not name or not name[0].isalpha():
        name = f"lib_{name}" if name else "anvil_lib"
print(name)
PY
)

python3 - "$BUNDLE_ABS/residual.kl" "$BUNDLE_ABS/entry.kl" "$WORK/load.shen" "$WORK/exports" <<'PY'
import json, re, sys

residual_path, entry_path, load_path, exports_path = sys.argv[1:]

def tokenize(src):
    tokens = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
        elif c == "\\":
            while i < n and src[i] != "\n":
                i += 1
        elif c == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            tokens.append(src[i:j])
            i = j
        elif c in "()":
            tokens.append(c)
            i += 1
        else:
            j = i
            while j < n and not src[j].isspace() and src[j] not in '()"\\':
                j += 1
            tokens.append(src[i:j])
            i = j
    return tokens

def parse_all(tokens):
    pos = 0
    def parse_one():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            items = []
            while pos < len(tokens) and tokens[pos] != ")":
                items.append(parse_one())
            if pos >= len(tokens):
                raise ValueError("unterminated list in residual.kl")
            pos += 1
            return items
        if tok == ")":
            raise ValueError("unexpected ')' in residual.kl")
        return tok
    forms = []
    while pos < len(tokens):
        forms.append(parse_one())
    return forms

def sanitize_export_name(sym, used):
    name = re.sub(r"[^A-Za-z0-9_]", "_", sym)
    if not name or not name[0].isalpha() or name in ("open", "close"):
        name = f"fn_{name}" if name else "fn"
    base = name
    idx = 2
    while name in used:
        name = f"{base}_{idx}"
        idx += 1
    used.add(name)
    return name

src = open(residual_path, "r", encoding="utf-8").read()
forms = parse_all(tokenize(src))

exports = []
used = set()
seen_syms = set()
for form in forms:
    if isinstance(form, list) and len(form) >= 4 and form[0] == "defun":
        sym = form[1]
        params = form[2]
        if not isinstance(sym, str) or not isinstance(params, list):
            continue
        if sym in seen_syms:
            continue
        seen_syms.add(sym)
        arity = len(params)
        if arity > 4:
            print(f"[ANVIL] Skipping C export for {sym} (arity {arity} > 4)", file=sys.stderr)
            continue
        c_name = sanitize_export_name(sym, used)
        args = " ".join(["fixnum"] * arity)
        exports.append(f'("{c_name}" {sym} ({args}) fixnum)')

if not exports:
    raise SystemExit(f"[ANVIL] No exportable (arity 0..4) defuns found in {residual_path}")

def shen_str(p):
    return json.dumps(p)

load_shen = (
    f"(map (fn eval-kl) (read-file {shen_str(residual_path)}))\n"
    f"(map (fn eval-kl) (read-file {shen_str(entry_path)}))\n"
    f"(map (/. Form\n"
    f"       (if (and (cons? Form) (= (hd Form) defun))\n"
    f"           (eval-kl [shen.store-arity (nth 2 Form) (length (nth 3 Form))])\n"
    f"           ok))\n"
    f"     (read-file {shen_str(residual_path)}))\n"
)
open(load_path, "w", encoding="utf-8").write(load_shen)
open(exports_path, "w", encoding="utf-8").write("\n".join(exports) + "\n")
PY

unset SHEN_JIT_IMAGE
"$STLIB" script "$SAVE_LIB_SCRIPT" \
  "$LIBRARY" "$WORK/load.shen" "$WORK/exports" \
  "$WORK/program" "$HEADER_ABS" "$WORK/wrappers.shen0" >/dev/null

python3 - "$WORK/program" "$WORK/image.id" <<'PY'
import struct, sys

data = open(sys.argv[1], "rb").read()
if len(data) < 16:
    raise SystemExit("[ANVIL] saved program is too short")
size, zero, magic1, magic2 = struct.unpack_from("<IIII", data, len(data) - 16)
if zero != 0 or magic1 != 1346914899 or magic2 != 1145980205 or size < 136 or size > len(data):
    raise SystemExit("[ANVIL] invalid saved program trailer")
snap = data[len(data) - size:]
if snap[:4] != b"SJHI":
    raise SystemExit("[ANVIL] missing SJHI header in saved program snapshot")
img_id = snap[8:24].decode("ascii")
open(sys.argv[2], "w", encoding="ascii").write(img_id)
PY

(
  cd "$SHEN_JIT_ROOT"
  unset SHEN_JIT_IMAGE
  SHEN_JIT_PATH=lib "$STLIB" script tools/shen0/runtime.shen \
    --unsafe --smt --closed-library "$TARGET" "$WORK/image.id" \
    "$WORK/program" "$WORK/wrappers.shen0" "$OUT_ABS" >/dev/null
)

if [[ "$TARGET" == "macos-arm64" ]] && command -v codesign >/dev/null 2>&1; then
  codesign -s - -f "$OUT_ABS" >/dev/null 2>&1
fi

CODE_HASH_FILE="$OUT.code.sha256"
if [[ "$TARGET" == *arm64* && -f "$BURI_DIR/scripts/extract-arm64-code.py" ]]; then
  text_sha=$(python3 -B "$BURI_DIR/scripts/extract-arm64-code.py" "$OUT_ABS" | \
    python3 -c 'import json, sys; print(json.load(sys.stdin)["text_sha256"])')
  printf '%s  %s\n' "$text_sha" "$OUT" > "$CODE_HASH_FILE"
else
  sha256_file "$OUT" > "$CODE_HASH_FILE"
fi

echo "[ANVIL] Emitted verified shared library: $OUT"
