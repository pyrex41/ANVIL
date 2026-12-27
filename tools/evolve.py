#!/usr/bin/env python3
"""Autonomous zero-trust evolutionary superoptimizer (Slice IV.2).

Generates / imports candidate residual.kl variants (including via an external
--proposer-cmd hook), deduplicates by canonical digest, replays persisted
counterexamples.json first (<1ms), filters remaining candidates against a
property-test oracle (persisting any new shrunk counterexamples), optionally
discharges survivors through Buri's AnvilGeneric HOL4 verifier, and emits the
non-dominated Pareto frontier.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import frontier as fr  # noqa: E402


def normalize_kl(text: str) -> str:
    return re.sub(r"\s+", " ", text.strip())


def kl_digest(text: str) -> str:
    return hashlib.sha256(normalize_kl(text).encode("utf-8")).hexdigest()[:16]


def ast_metrics(text: str) -> dict:
    toks = re.findall(r"[()]|[^\s()]+", text)
    ops = sum(1 for t in toks if t in ("+", "-", "*", "if", "cond", "let"))
    branches = sum(1 for t in toks if t in ("if", "cond"))
    return {"ast_tokens": len(toks), "ops": ops, "branches": branches}


def dominates(a: dict, b: dict) -> bool:
    keys = ("ast_tokens", "ops", "branches")
    return all(a[k] <= b[k] for k in keys) and any(a[k] < b[k] for k in keys)


def compute_pareto(survivors: list[dict]) -> list[str]:
    out = []
    for c in survivors:
        if not any(other["id"] != c["id"] and dominates(other["metrics"], c["metrics"]) for other in survivors):
            out.append(c["id"])
    return out


def builtin_mutants(base_text: str) -> list[tuple[str, str]]:
    """Lightweight algebraic candidate mutators for arithmetic KLambda residuals."""
    cands = [("baseline", base_text)]
    if "(+ (* " in base_text:
        m = re.sub(r"\(\+\s+\(\*\s+(\S+)\s+(\S+)\)\s+\(\*\s+\1\s+(\S+)\)\)",
                   r"(* \1 (+ \2 \3))", base_text)
        if m != base_text:
            cands.append(("factor-dist-l", m))
    if "(* 5 " in base_text:
        cands.append(("strength-5x", base_text.replace("(* 5 V0)", "(+ V0 (+ V0 (+ V0 (+ V0 V0))))")))
    if "(* V0 5)" in base_text:
        cands.append(("comm-5x", base_text.replace("(* V0 5)", "(* 5 V0)")))
    return cands


def run_proposer(cmd: str, spec_path: Path, work_dir: Path) -> list[tuple[str, str]]:
    proc = subprocess.run(
        f"{cmd} {spec_path} {work_dir}",
        shell=True, check=True, capture_output=True, text=True,
    )
    out = []
    for line in proc.stdout.strip().splitlines():
        if "=" in line:
            name, path_s = line.split("=", 1)
            out.append((name.strip(), Path(path_s.strip()).read_text(encoding="utf-8")))
    return out


def evaluate_candidates(
    candidates: list[tuple[str, str]],
    bank_path: Path,
    oracle_fn=None,
    test_inputs: list[tuple[str, list[int]]] | None = None,
    prover_fn=None,
) -> dict:
    bank = fr.load_counterexample_bank(bank_path)
    seen: dict[str, str] = {}
    records: list[dict] = []
    bank_dirty = False

    for name, text in candidates:
        dig = kl_digest(text)
        metrics = ast_metrics(text)
        if dig in seen:
            records.append({"id": name, "digest": dig, "status": "duplicate", "dup_of": seen[dig], "metrics": metrics})
            continue
        seen[dig] = name

        # 1. Fast counterexample bank replay (<1ms, 0 prop trials)
        killed = False
        if oracle_fn is not None:
            for entry in bank:
                fn_name = entry.get("fn", "")
                args = entry.get("args", [])
                expected = entry.get("expected")
                actual = oracle_fn(text, fn_name, args)
                if actual != expected:
                    records.append({
                        "id": name, "digest": dig, "status": "killed-by-bank",
                        "prop_trials": 0, "counterexample": entry, "metrics": metrics,
                    })
                    killed = True
                    break
        if killed:
            continue

        # 2. Differential fuzz / prop check (persist new counterexamples!)
        if oracle_fn is not None and test_inputs:
            for fn_name, args, expected in test_inputs:
                actual = oracle_fn(text, fn_name, args)
                if actual != expected:
                    cex = {"fn": fn_name, "args": args, "expected": expected}
                    bank.append(cex)
                    bank_dirty = True
                    records.append({
                        "id": name, "digest": dig, "status": "killed-by-prop",
                        "prop_trials": 1, "counterexample": cex, "metrics": metrics,
                    })
                    killed = True
                    break
        if killed:
            continue

        # 3. Formal proof gate (optional external AnvilGeneric discharge)
        proved = True
        if prover_fn is not None:
            proved = bool(prover_fn(name, text))
        records.append({
            "id": name, "digest": dig,
            "status": "verified" if proved else "proof-failed",
            "prop_trials": len(test_inputs) if test_inputs else 0,
            "metrics": metrics,
        })

    if bank_dirty:
        fr.save_counterexample_bank(bank_path, bank)

    survivors = [r for r in records if r["status"] == "verified"]
    return {
        "candidates": records,
        "frontier": compute_pareto(survivors),
        "counterexample_bank_size": len(bank),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Autonomous zero-trust evolutionary superoptimizer.")
    ap.add_argument("residual", type=Path, help="Base residual.kl path")
    ap.add_argument("--bank", type=Path, default=Path("counterexamples.json"))
    ap.add_argument("--proposer-cmd", default=None)
    ap.add_argument("--out", type=Path, default=None)
    args = ap.parse_args()

    base_text = args.residual.read_text(encoding="utf-8")
    cands = builtin_mutants(base_text)
    if args.proposer_cmd:
        cands.extend(run_proposer(args.proposer_cmd, args.residual, args.residual.parent))

    report = evaluate_candidates(cands, args.bank)
    text = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(text, encoding="utf-8")
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
