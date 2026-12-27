#!/usr/bin/env python3
"""Tests for Slice IV.2: tools/evolve.py multi-mutator, counterexample bank, and Pareto frontier."""
import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import evolve  # noqa: E402


def mock_eval(text: str, fn: str, args: list[int]) -> int:
    x = args[0]
    if "BUG_PLUS1" in text:
        return 5 * x + 1
    if "BUG_NEG" in text:
        return -5 * x
    return 5 * x


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="anvil-evolve-test-") as td:
        bank = Path(td) / "counterexamples.json"
        inputs = [("factor-fold", [x], 5 * x) for x in (0, 1, 2, -3, 7)]
        cands = [
            ("baseline", "(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))"),
            ("factored", "(defun factor-fold (V0) (* 5 V0))"),
            ("dup-factored", "(defun factor-fold (V0)   (* 5   V0))"),
            ("shift-add", "(defun factor-fold (V0) (+ V0 (+ V0 (+ V0 (+ V0 V0)))))"),
            ("unsound-plus1", "(defun factor-fold (V0) (+ (* 5 V0) 1)) ;; BUG_PLUS1"),
            ("unsound-neg", "(defun factor-fold (V0) (* -5 V0)) ;; BUG_NEG"),
        ]

        # Round 1: kills unsound mutants via prop and persists counterexamples.json
        rep1 = evolve.evaluate_candidates(cands, bank, oracle_fn=mock_eval, test_inputs=inputs)
        statuses1 = {r["id"]: r["status"] for r in rep1["candidates"]}
        assert statuses1["unsound-plus1"] == "killed-by-prop"
        assert statuses1["unsound-neg"] == "killed-by-prop"
        assert statuses1["dup-factored"] == "duplicate"
        assert "factored" in rep1["frontier"], rep1
        assert bank.is_file()
        saved = json.loads(bank.read_text())
        assert len(saved) >= 1

        # Round 2: repeat unsound mutant dies IMMEDIATELY in counterexample bank (0 prop trials!)
        rep2 = evolve.evaluate_candidates(
            [("unsound-plus1-repeat", "(defun factor-fold (V0) (+ (* 5 V0) 1)) ;; BUG_PLUS1"),
             ("factored", "(defun factor-fold (V0) (* 5 V0))")],
            bank, oracle_fn=mock_eval, test_inputs=inputs,
        )
        r_bad = [r for r in rep2["candidates"] if r["id"] == "unsound-plus1-repeat"][0]
        assert r_bad["status"] == "killed-by-bank" and r_bad["prop_trials"] == 0, r_bad
        print("PASS repeat unsound mutant killed in 0 prop trials by counterexamples.json")

        # Multi-candidate non-dominated Pareto frontier test
        p = evolve.compute_pareto([
            {"id": "small-branchy", "metrics": {"ast_tokens": 5, "ops": 3, "branches": 1}},
            {"id": "larger-branchfree", "metrics": {"ast_tokens": 7, "ops": 2, "branches": 0}},
            {"id": "dominated", "metrics": {"ast_tokens": 10, "ops": 5, "branches": 2}},
        ])
        assert sorted(p) == ["larger-branchfree", "small-branchy"], p
        print("PASS multi-candidate Pareto frontier:", p)

    print("ALL EVOLVE TESTS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
