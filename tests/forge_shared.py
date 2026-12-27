"""Test proof-gated closed shared-library emission via tools/forge-verified.sh --shared."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FORGE = ROOT / "tools/forge-verified.sh"
FACTOR = ROOT / "examples/factor.shen"


def lib_ext():
    if sys.platform == "darwin":
        return ".dylib"
    if sys.platform.startswith("linux"):
        return ".so"
    raise SystemExit(f"unsupported platform: {sys.platform}")


def find_shen_jit_root():
    jit_dir = os.environ.get("JIT_DIR")
    if jit_dir and (Path(jit_dir) / "tools/shen0/save-library.shen").is_file():
        return Path(jit_dir)
    fallback = Path(os.environ.get("SHEN_JIT_REPO", ROOT.parent / "shen-jit"))
    if (fallback / "tools/shen0/save-library.shen").is_file():
        return fallback
    return None


def main():
    with tempfile.TemporaryDirectory(prefix="anvil-shared-") as tmp:
        work = Path(tmp)
        bundle = work / "bundle"
        ext = lib_ext()
        out_lib = work / f"libfactor{ext}"
        out_hdr = work / "libfactor.h"
        out_sha = Path(f"{out_lib}.code.sha256")

        env = os.environ.copy()
        env["BURI_PROVE"] = "0"

        shen_jit_root = find_shen_jit_root()
        if shen_jit_root is None:
            proc = subprocess.run(
                ["bash", str(FORGE), "--shared", str(FACTOR), "app-main",
                 str(out_lib), str(bundle), "factor-expr", "factor-comm", "factor-fold"],
                cwd=ROOT, env=env, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120,
            )
            assert proc.returncode != 0, proc.stdout
            assert "save-library.shen" in proc.stdout, proc.stdout
            print("PASS forge_shared: clean error when save-library.shen is unavailable")
            return

        proc = subprocess.run(
            ["bash", str(FORGE), "--shared", str(FACTOR), "app-main",
             str(out_lib), str(bundle), "factor-expr", "factor-comm", "factor-fold"],
            cwd=ROOT, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120,
        )
        assert proc.returncode == 0, f"forge-verified.sh --shared failed ({proc.returncode}):\n{proc.stdout}"
        assert f"[ANVIL] Emitted verified shared library: {out_lib}" in proc.stdout, proc.stdout

        assert out_lib.is_file() and out_lib.stat().st_size > 0, f"missing {out_lib}"
        assert out_hdr.is_file() and out_hdr.stat().st_size > 0, f"missing {out_hdr}"
        assert out_sha.is_file(), f"missing {out_sha}"

        hdr_text = out_hdr.read_text(encoding="utf-8")
        for sym in ("factor_open", "factor_close", "factor_factor_fold", "factor_factor_expr", "factor_factor_comm"):
            assert sym in hdr_text, f"missing {sym} in header:\n{hdr_text}"

        recorded_hash = out_sha.read_text(encoding="utf-8").strip().split()[0]
        actual_hash = hashlib.sha256(out_lib.read_bytes()).hexdigest()
        buri_extractor = Path(os.environ.get("BURI_DIR", ROOT.parent / "buri")) / "scripts/extract-arm64-code.py"
        is_arm64 = platform.machine().lower() in ("arm64", "aarch64")
        use_arm64_extractor = is_arm64 and buri_extractor.is_file()

        # Flip 1 bit in a copy and confirm checksum verification rejects it.
        tampered = work / f"tampered{ext}"
        raw = bytearray(out_lib.read_bytes())
        if use_arm64_extractor:
            vproc = subprocess.run(
                [sys.executable, "-B", str(buri_extractor), str(out_lib),
                 "--verify-sha256", recorded_hash],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            assert vproc.returncode == 0, f"extract-arm64-code.py failed: {vproc.stderr}"
            info = json.loads(vproc.stdout)
            raw[info["text_offset"] + info["text_size"] // 2] ^= 0x01
            tampered.write_bytes(raw)
            tproc = subprocess.run(
                [sys.executable, "-B", str(buri_extractor), str(tampered),
                 "--verify-sha256", recorded_hash],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=False,
            )
            assert tproc.returncode != 0 and "text_sha256 mismatch" in tproc.stderr, (
                tproc.returncode, tproc.stderr
            )
        else:
            assert recorded_hash == actual_hash, (recorded_hash, actual_hash)
            raw[len(raw) // 2] ^= 0x01
            tampered.write_bytes(raw)
            tampered_hash = hashlib.sha256(tampered.read_bytes()).hexdigest()
            assert tampered_hash != recorded_hash, "1-bit flip went undetected!"

        # Call exported functions via ctypes on the native host.
        if (sys.platform == "darwin" and platform.machine() == "arm64") or sys.platform.startswith("linux"):
            lib = ctypes.CDLL(str(out_lib))
            lib.factor_open.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
            lib.factor_open.restype = ctypes.c_size_t
            lib.factor_close.argtypes = [ctypes.c_void_p]
            lib.factor_close.restype = ctypes.c_size_t
            lib.factor_factor_fold.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)]
            lib.factor_factor_fold.restype = ctypes.c_size_t
            lib.factor_factor_expr.argtypes = [
                ctypes.c_void_p, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)
            ]
            lib.factor_factor_expr.restype = ctypes.c_size_t
            lib.factor_factor_comm.argtypes = [
                ctypes.c_void_p, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)
            ]
            lib.factor_factor_comm.restype = ctypes.c_size_t

            rt = ctypes.c_void_p()
            rc = lib.factor_open(ctypes.byref(rt))
            assert rc == 0, f"factor_open returned {rc}"
            try:
                out = ctypes.c_int64()
                assert lib.factor_factor_fold(rt, 9, ctypes.byref(out)) == 0 and out.value == 45, out.value
                assert lib.factor_factor_expr(rt, 7, 3, 4, ctypes.byref(out)) == 0 and out.value == 49, out.value
                assert lib.factor_factor_comm(rt, 7, 3, 4, ctypes.byref(out)) == 0 and out.value == 49, out.value
            finally:
                assert lib.factor_close(rt) == 0

        # Also verify missing save-library.shen fails cleanly with an actionable error.
        missing_env = env.copy()
        missing_env["JIT_DIR"] = str(work / "no-jit")
        missing_env["STLIB"] = env.get("STLIB") or str(Path(env.get("JIT_DIR", ROOT / ".deps/jit")) / "shen-jit-stlib")
        missing_env["SHEN_JIT_REPO"] = str(work / "no-shen-jit")
        fail_proc = subprocess.run(
            ["bash", str(FORGE), "--shared", str(FACTOR), "app-main",
             str(work / f"missing{ext}"), str(work / "missing-bundle"),
             "factor-expr", "factor-comm", "factor-fold"],
            cwd=ROOT, env=missing_env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120,
        )
        assert fail_proc.returncode != 0, fail_proc.stdout
        assert "save-library.shen" in fail_proc.stdout, fail_proc.stdout

        print(f"PASS forge_shared: {out_lib.name} + {out_hdr.name} + sha256 + 1-bit flip + ctypes + missing-tool error")


if __name__ == "__main__":
    main()
