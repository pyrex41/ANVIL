#!/usr/bin/env python3
"""Phase 6: 1-to-Many Candidate Frontier & Evolutionary Registry for ANVIL + Buri + Shen/JIT.

Maintains a persistent per-spec.kl candidate store where multiple residual_i.kl
implementations compete under the same Buri trust boundary, tracking:
  - Tri-state verification lifecycle: falsified | proof_pending | proven
  - Cost profiles: binary_bytes, median wall_ms, and SHEN_JIT_STATS=1 counters
  - Pareto frontier over non-falsified candidates
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import time


def sha256_prefixed(data: bytes) -> str:
    return f"sha256:{hashlib.sha256(data).hexdigest()}"


def parse_jit_stats(stderr_text: str) -> dict:
    stats = {}
    for key, pat in (
        ("collections", r"collections[:=]\s*(\d+)"),
        ("code_objects", r"code[_ ]objects[:=]\s*(\d+)"),
        ("peak_heap_kb", r"peak[_ ]heap[_ ]kb[:=]\s*(\d+)"),
        ("native_code_kb", r"native[_ ]code[_ ]kb[:=]\s*(\d+)"),
    ):
        m = re.search(pat, stderr_text, re.IGNORECASE)
        if m:
            stats[key] = int(m.group(1))
    return stats


def emit_closed_binary(stlib: Path, res_kl: Path, entry_kl: Path, entry: str, out_bin: Path) -> None:
    if out_bin.exists():
        out_bin.unlink()
    cmd = [
        str(stlib), "eval",
        "-e", f'(map (fn eval-kl) (read-file "{res_kl}"))',
        "-e", f'(map (fn eval-kl) (read-file "{entry_kl}"))',
        "-e", f'(shen-jit.save-closed "{out_bin}" {entry} [[] []])',
    ]
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if res.returncode != 0 or not out_bin.is_file():
        raise RuntimeError(f"save-closed failed for {res_kl}:\n{res.stdout}")


def measure_binary(binary: Path, rounds: int) -> tuple[str, dict]:
    times_ms = []
    stdout_ref = None
    for _ in range(rounds):
        t0 = time.perf_counter()
        res = subprocess.run([str(binary)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        dt = (time.perf_counter() - t0) * 1000.0
        if res.returncode != 0:
            raise RuntimeError(f"binary {binary} exited {res.returncode}: {res.stderr}")
        if stdout_ref is None:
            stdout_ref = res.stdout
        times_ms.append(dt)
    env = dict(os.environ, SHEN_JIT_STATS="1")
    stat_run = subprocess.run([str(binary)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    profile = {
        "binary_bytes": binary.stat().st_size,
        "wall_ms_median": round(statistics.median(times_ms), 3),
        "rounds": rounds,
        "jit_stats": parse_jit_stats(stat_run.stderr),
    }
    return stdout_ref or "", profile


def pareto_frontier(candidates: list[dict]) -> list[str]:
    eligible = [c for c in candidates if c["state"] in ("proof_pending", "proven") and c.get("profile")]
    frontier = []
    for a in eligible:
        pa = a["profile"]
        dominated = False
        for b in eligible:
            if a["id"] == b["id"]:
                continue
            pb = b["profile"]
            if (pb["binary_bytes"] <= pa["binary_bytes"]
                    and pb["wall_ms_median"] <= pa["wall_ms_median"]
                    and (pb["binary_bytes"] < pa["binary_bytes"]
                         or pb["wall_ms_median"] < pa["wall_ms_median"])):
                dominated = True
                break
        if not dominated:
            frontier.append(a["id"])
    return frontier


def main() -> int:
    ap = argparse.ArgumentParser(description="1-to-many ANVIL/Buri/Shen-JIT candidate frontier runner.")
    ap.add_argument("source", type=Path)
    ap.add_argument("-e", "--entry", required=True)
    ap.add_argument("--store", type=Path, required=True)
    ap.add_argument("--candidate", action="append", default=[],
                    help="Extra candidate residual.kl as NAME=PATH")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--prove", action="store_true", help="Also run HOL4 K14 anvil-prove in Buri")
    ap.add_argument("targets", nargs="*")
    args = ap.parse_args()

    root = Path(__file__).resolve().parents[1]
    anvil_bin = Path(os.environ.get("ANVIL_BIN", root / "build/anvil"))
    buri_dir = Path(os.environ.get("BURI_DIR", root.parent / "buri"))
    jit_dir = Path(os.environ.get("JIT_DIR", root / ".deps/jit"))
    stlib = Path(os.environ.get("STLIB", jit_dir / "shen-jit-stlib"))

    # 1. Emit primary ANVIL bundle to obtain canonical spec.kl + entry.kl + forged residual.kl.
    base_bundle = args.store / "_base_bundle"
    base_bundle.mkdir(parents=True, exist_ok=True)
    forge_cmd = [str(anvil_bin), "forge", "--buri-bundle", str(base_bundle),
                 str(args.source), "-e", args.entry, "-o", "/dev/null", *args.targets]
    res = subprocess.run(forge_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if res.returncode != 0:
        print(res.stdout, file=sys.stderr)
        return res.returncode

    spec_bytes = (base_bundle / "spec.kl").read_bytes()
    entry_bytes = (base_bundle / "entry.kl").read_bytes()
    base_cert = json.loads((base_bundle / "certificate.json").read_text(encoding="utf-8"))
    spec_digest = sha256_prefixed(spec_bytes)
    spec_key = hashlib.sha256(spec_bytes).hexdigest()[:16]

    spec_dir = args.store / spec_key
    spec_dir.mkdir(parents=True, exist_ok=True)
    (spec_dir / "spec.kl").write_bytes(spec_bytes)
    (spec_dir / "entry.kl").write_bytes(entry_bytes)

    # Build reference baseline binary from spec.kl to fast-filter broken candidates.
    ref_bin = spec_dir / "spec_ref_bin"
    emit_closed_binary(stlib, spec_dir / "spec.kl", spec_dir / "entry.kl", args.entry, ref_bin)
    ref_out, _ = measure_binary(ref_bin, 1)

    candidate_inputs = [
        ("anvil-forged", (base_bundle / "residual.kl").read_bytes()),
        ("spec-baseline", spec_bytes),
    ]
    for item in args.candidate:
        name, path_str = item.split("=", 1)
        candidate_inputs.append((name, Path(path_str).read_bytes()))

    records = []
    for name, res_bytes in candidate_inputs:
        cdir = spec_dir / "candidates" / name
        cdir.mkdir(parents=True, exist_ok=True)
        (cdir / "spec.kl").write_bytes(spec_bytes)
        (cdir / "residual.kl").write_bytes(res_bytes)
        (cdir / "entry.kl").write_bytes(entry_bytes)
        cert = dict(base_cert)
        cert["residual_kl_digest"] = sha256_prefixed(res_bytes)
        (cdir / "certificate.json").write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")

        rec = {
            "id": name,
            "residual_kl_digest": cert["residual_kl_digest"],
            "state": "proof_pending",
            "reason": None,
            "profile": None,
        }

        # Gate 1: Buri pre-proof integrity + Phase 5 RV64GC subset check.
        chk = subprocess.run(["make", "-C", str(buri_dir), "anvil-check", f"ANVIL_BUNDLE={cdir}"],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if chk.returncode != 0:
            rec["state"] = "falsified"
            rec["reason"] = chk.stdout.strip()
            records.append(rec)
            continue

        # Gate 2: Fresh shen-jit closed binary + fast differential filter against spec.kl.
        cbin = cdir / "app"
        try:
            emit_closed_binary(stlib, cdir / "residual.kl", cdir / "entry.kl", args.entry, cbin)
            cout, profile = measure_binary(cbin, args.rounds)
        except RuntimeError as exc:
            rec["state"] = "falsified"
            rec["reason"] = str(exc)
            records.append(rec)
            continue

        if cout != ref_out:
            rec["state"] = "falsified"
            rec["reason"] = f"output mismatch: expected {ref_out!r}, got {cout!r}"
            records.append(rec)
            continue

        rec["profile"] = profile

        # Gate 3 (optional): HOL4 K14 proof discharge.
        if args.prove:
            prv = subprocess.run(["make", "-C", str(buri_dir), "anvil-prove", f"ANVIL_BUNDLE={cdir}"],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if prv.returncode == 0:
                rec["state"] = "proven"
            else:
                rec["state"] = "falsified"
                rec["reason"] = prv.stdout.strip()[-400:]

        records.append(rec)

    registry = {
        "spec_kl_digest": spec_digest,
        "entry": args.entry,
        "candidates": records,
        "pareto_frontier": pareto_frontier(records),
    }
    reg_path = spec_dir / "registry.json"
    reg_path.write_text(json.dumps(registry, indent=2) + "\n", encoding="utf-8")
    print(f"[ANVIL] Wrote frontier registry {reg_path} (frontier={registry['pareto_frontier']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
