#!/usr/bin/env python3
"""End-to-end tests for Pillar III domain compilers (wire_filter, policy_engine, bytecode_vm)."""
import ctypes
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ANVIL_BIN = ROOT / "build/anvil"
JIT_DIR = ROOT / ".deps/jit"
STLIB = JIT_DIR / "shen-jit-stlib"


def build_dylib(kl_text: str, exports: list[str], work: Path, stem: str) -> Path:
    kl_path = work / f"{stem}.kl"
    s0_path = work / f"{stem}.shen0"
    dylib = work / f"lib{stem}.dylib"
    kl_path.write_text(kl_text, encoding="utf-8")
    subprocess.run(
        [str(ANVIL_BIN), "lower-shen0", str(kl_path), str(s0_path), "macos", *exports],
        check=True, capture_output=True, text=True,
    )
    jit_root = JIT_DIR if (JIT_DIR / "tools/shen0/shared.shen").is_file() else ROOT.parent / "shen-jit"
    env = os.environ.copy()
    env.pop("SHEN_JIT_IMAGE", None)
    env["SHEN_JIT_PATH"] = "lib"
    subprocess.run(
        [str(STLIB), "script", "tools/shen0/shared.shen", "--smt", "macos-arm64", str(s0_path), str(dylib)],
        cwd=str(jit_root), env=env, check=True, capture_output=True, text=True,
    )
    subprocess.run(["codesign", "-s", "-", "-f", str(dylib)], check=True, capture_output=True, text=True)
    # Confirm zero VM / GC payload
    assert dylib.stat().st_size <= 65536
    assert b"SJHI" not in dylib.read_bytes()
    return dylib


def ref_wire_allow(proto, src, dst, plen, flags):
    if proto == 6:
        return 1 if (443 <= dst <= 8443 and plen <= 1460 and flags >= 2) else 0
    if proto == 17:
        return 1 if (dst == 53 and plen <= 512) else 0
    return 0


def ref_net_invoice(units, base, rebate, risk):
    if units >= 1000:
        gross = units * (base - 3)
    elif units >= 100:
        gross = units * (base - 1)
    else:
        gross = units * base
    disc = gross - rebate
    if disc < 0:
        return 0
    fee = int(disc * risk / 100)  # trunc toward 0 matching i64.checked-quot
    return disc + fee


def ref_vm_run(n, op, stride, acc):
    for _ in range(max(0, n)):
        if op == 1:
            acc = acc + stride
        elif op == 2:
            acc = acc * stride
        else:
            acc = acc - stride
    return acc


def main() -> int:
    if sys.platform != "darwin":
        print("SKIP tests/domains.py (darwin-arm64 dylib check)")
        return 0
    rng = random.Random(42)
    with tempfile.TemporaryDirectory(prefix="anvil-domains-") as td:
        work = Path(td)

        # Slice III.1: wire_filter (10,000 differential frames)
        wf_kl = """
(defun filter-allow (Proto SrcPort DstPort PayloadLen Flags)
  (if (= Proto 6)
      (if (and (>= DstPort 443) (<= DstPort 8443))
          (if (and (<= PayloadLen 1460) (>= Flags 2)) 1 0)
          0)
      (if (= Proto 17)
          (if (and (= DstPort 53) (<= PayloadLen 512)) 1 0)
          0)))
(defun filter-score (Proto SrcPort DstPort PayloadLen Flags)
  (+ (* (filter-allow Proto SrcPort DstPort PayloadLen Flags) 100)
     (if (> SrcPort 1024) 10 0)))
"""
        wf_lib = ctypes.CDLL(str(build_dylib(wf_kl, ["filter-allow", "filter-score"], work, "wire_filter")))
        for fn in ("filter_allow", "filter_score"):
            f = getattr(wf_lib, fn)
            f.argtypes = [ctypes.c_int64] * 5
            f.restype = ctypes.c_int64
        for _ in range(10000):
            p = rng.choice([1, 6, 17, 58])
            sp = rng.randint(0, 65535)
            dp = rng.choice([22, 53, 80, 443, 8080, 8443, 9000, rng.randint(0, 65535)])
            pl = rng.randint(0, 2000)
            fl = rng.randint(0, 8)
            exp = ref_wire_allow(p, sp, dp, pl, fl)
            assert wf_lib.filter_allow(p, sp, dp, pl, fl) == exp
            assert wf_lib.filter_score(p, sp, dp, pl, fl) == exp * 100 + (10 if sp > 1024 else 0)
        print("PASS Slice III.1 wire_filter (10,000 frames verified via ctypes)")

        # Slice III.2: policy_engine (1,000 differential invoices)
        pe_kl = """
(defun tier-price (Units BasePrice)
  (if (>= Units 1000) (* Units (- BasePrice 3))
      (if (>= Units 100) (* Units (- BasePrice 1))
          (* Units BasePrice))))
(defun net-invoice (Units BasePrice Rebate RiskPct)
  (let Gross (tier-price Units BasePrice)
    (let Discounted (- Gross Rebate)
      (if (< Discounted 0) 0
          (+ Discounted (shen-jit.quotient (* Discounted RiskPct) 100))))))
"""
        pe_lib = ctypes.CDLL(str(build_dylib(pe_kl, ["tier-price", "net-invoice"], work, "policy_engine")))
        pe_lib.net_invoice.argtypes = [ctypes.c_int64] * 4
        pe_lib.net_invoice.restype = ctypes.c_int64
        for _ in range(1000):
            u = rng.randint(0, 2500)
            bp = rng.randint(5, 50)
            rb = rng.randint(0, 5000)
            rk = rng.randint(0, 25)
            assert pe_lib.net_invoice(u, bp, rb, rk) == ref_net_invoice(u, bp, rb, rk)
        print("PASS Slice III.2 policy_engine (1,000 invoices verified via ctypes)")

        # Slice III.3: bytecode_vm (looping accumulator VM)
        vm_kl = """
(defun vm-step (Op Stride Acc)
  (if (= Op 1) (+ Acc Stride)
      (if (= Op 2) (* Acc Stride)
          (- Acc Stride))))
(defun vm-run (N Op Stride Acc)
  (if (<= N 0) Acc
      (vm-run (- N 1) Op Stride (vm-step Op Stride Acc))))
"""
        vm_lib = ctypes.CDLL(str(build_dylib(vm_kl, ["vm-run"], work, "bytecode_vm")))
        vm_lib.vm_run.argtypes = [ctypes.c_int64] * 4
        vm_lib.vm_run.restype = ctypes.c_int64
        for n, op, stride, acc in (
            (0, 1, 5, 10), (1000, 1, 3, 7), (10, 2, 2, 3), (500, 3, 2, 1000), (2000, 1, 1, 0)
        ):
            assert vm_lib.vm_run(n, op, stride, acc) == ref_vm_run(n, op, stride, acc)
        print("PASS Slice III.3 bytecode_vm (looping VM verified via ctypes)")

    print("ALL PILLAR III DOMAIN TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
