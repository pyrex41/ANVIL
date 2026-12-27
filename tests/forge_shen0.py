#!/usr/bin/env python3
"""Tests for Slice II.2: direct KLambda -> Shen/0 c-export lowering and zero-runtime .dylib emission."""
import ctypes
import os
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORGE_SH = ROOT / "tools/forge-verified.sh"
ANVIL_BIN = ROOT / "build/anvil"


def run_cmd(args, env=None, check=True):
    merged = os.environ.copy()
    if env:
        merged.update(env)
    return subprocess.run(args, capture_output=True, text=True, env=merged, check=check)


def main() -> int:
    if sys.platform != "darwin":
        print("SKIP tests/forge_shen0.py (darwin-arm64 dylib check)")
        return 0

    with tempfile.TemporaryDirectory(prefix="anvil-shen0-test-") as td:
        work = Path(td)

        # 1. examples/factor.shen -> zero-runtime .dylib
        factor_lib = work / "libfactor.dylib"
        factor_bundle = work / "factor-bundle"
        r = run_cmd(
            ["bash", str(FORGE_SH), "--shen0-lib", str(ROOT / "examples/factor.shen"),
             "app-main", str(factor_lib), str(factor_bundle),
             "factor-expr", "factor-comm", "factor-fold"],
            env={"BURI_PROVE": "0"},
        )
        assert factor_lib.is_file(), r.stderr
        assert (work / "libfactor.h").is_file()
        assert (work / "libfactor.dylib.code.sha256").is_file()
        assert factor_lib.stat().st_size <= 65536, f"dylib too large: {factor_lib.stat().st_size}"

        # Confirm zero shen-jit / VM / GC symbols or snapshot payload
        nm = run_cmd(["nm", "-gU", str(factor_lib)]).stdout
        exported = [line.split()[-1] for line in nm.strip().splitlines() if line.strip()]
        assert sorted(exported) == ["_factor_comm", "_factor_expr", "_factor_fold"], f"unexpected exports: {exported}"
        raw = factor_lib.read_bytes()
        assert b"SJHI" not in raw, "found SJHI snapshot magic in zero-runtime dylib"
        assert b"shen-jit" not in raw.lower(), "found shen-jit payload marker in zero-runtime dylib"

        # Check outputs via ctypes
        lib = ctypes.CDLL(str(factor_lib))
        for fn, args_t in (
            ("factor_expr", [ctypes.c_int64] * 3),
            ("factor_comm", [ctypes.c_int64] * 3),
            ("factor_fold", [ctypes.c_int64]),
        ):
            f = getattr(lib, fn)
            f.argtypes = args_t
            f.restype = ctypes.c_int64

        for x in (-1000, -7, 0, 1, 9, 123456):
            assert lib.factor_fold(x) == 5 * x
        for a, b, c in ((7, 3, 4), (-5, 11, -3), (0, 99, 100), (1000, 200, 300)):
            assert lib.factor_expr(a, b, c) == a * (b + c)
            assert lib.factor_comm(a, b, c) == a * (b + c)

        # Check overflow trap (BRK #0 -> SIGTRAP / negative return code)
        trap = subprocess.run(
            [sys.executable, "-c",
             f"import ctypes; l = ctypes.CDLL({str(factor_lib)!r}); "
             "f = l.factor_fold; f.argtypes = [ctypes.c_int64]; f.restype = ctypes.c_int64; "
             "print(f(1 << 62))"],
            capture_output=True, text=True,
        )
        assert trap.returncode != 0, f"expected overflow trap, got stdout={trap.stdout!r}"
        print(f"PASS factor.dylib overflow trap (rc={trap.returncode})")

        # 2. Tail-recursive loop spec -> zero-runtime .dylib
        loop_kl = work / "loop.kl"
        loop_kl.write_text("(defun sum-acc (n acc) (if (<= n 0) acc (sum-acc (- n 1) (+ acc n))))\n")
        loop_s0 = work / "loop.shen0"
        loop_lib = work / "libloop.dylib"
        run_cmd([str(ANVIL_BIN), "lower-shen0", str(loop_kl), str(loop_s0), "macos", "sum-acc"])
        jit_root = ROOT / ".deps/jit"
        if not (jit_root / "tools/shen0/shared.shen").is_file():
            jit_root = ROOT.parent / "shen-jit"
        env = os.environ.copy()
        env.pop("SHEN_JIT_IMAGE", None)
        env["SHEN_JIT_PATH"] = "lib"
        subprocess.run(
            [str(ROOT / ".deps/jit/shen-jit-stlib"), "script", "tools/shen0/shared.shen",
             "--smt", "macos-arm64", str(loop_s0), str(loop_lib)],
            cwd=str(jit_root), env=env, check=True, capture_output=True, text=True,
        )
        run_cmd(["codesign", "-s", "-", "-f", str(loop_lib)])
        ll = ctypes.CDLL(str(loop_lib))
        ll.sum_acc.argtypes = [ctypes.c_int64, ctypes.c_int64]
        ll.sum_acc.restype = ctypes.c_int64
        for n in (0, 1, 10, 100, 10000):
            assert ll.sum_acc(n, 0) == n * (n + 1) // 2
        print("PASS tail-recursive sum_acc loop .dylib")

        # 3. Reject heap-allocating form cleanly
        bad_kl = work / "bad.kl"
        bad_kl.write_text("(defun mkpair (x y) (cons x y))\n")
        bad_s0 = work / "bad.shen0"
        bad = run_cmd([str(ANVIL_BIN), "lower-shen0", str(bad_kl), str(bad_s0), "macos", "mkpair"], check=False)
        assert bad.returncode != 0
        assert "--shared" in (bad.stdout + bad.stderr), bad.stdout + bad.stderr
        print("PASS heap-allocating form rejected with --shared hint")

    print("ALL FORGE SHEN0 TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
