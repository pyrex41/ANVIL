#!/usr/bin/env python3
"""Tests for lib/prop.shen differential falsification & shrinking in tools/frontier.py."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

import frontier  # noqa: E402


def run_frontier(*args: str | Path, env_extra: dict[str, str] | None = None) -> str:
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    cmd = [sys.executable, "-B", str(ROOT / "tools/frontier.py"), *(str(a) for a in args)]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)
    if proc.returncode != 0:
        raise AssertionError(f"frontier.py failed ({proc.returncode}):\n{proc.stdout}")
    return proc.stdout


def main() -> int:
    factor_src = ROOT / "examples/factor.shen"
    jit_dir = Path(os.environ.get("JIT_DIR", ROOT / ".deps/jit"))
    stlib = Path(os.environ.get("STLIB", jit_dir / "shen-jit-stlib"))
    prop_path = jit_dir / "lib/prop.shen"
    assert prop_path.is_file(), f"expected lib/prop.shen at {prop_path}"

    with tempfile.TemporaryDirectory(prefix="anvil-frontier-prop-") as tmp:
        work = Path(tmp)

        # Broken candidate 1: factor-expr returns (+ V0 1) instead of (+ (* V0 V1) (* V0 V2)).
        broken_plus1 = work / "broken-plus1.kl"
        broken_plus1.write_text(
            "(defun factor-expr (V0 V1 V2) (+ V0 1))\n"
            "(defun factor-comm (V0 V1 V2) (+ (* V1 V0) (* V2 V0)))\n"
            "(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))\n",
            encoding="utf-8",
        )

        # Broken candidate 2: agrees with entry.kl's (7, 3, 4) but fails when V0 > 50!
        # Only property-based falsification catches this (entry-binary differential check passes).
        broken_gt50 = work / "broken-gt50.kl"
        broken_gt50.write_text(
            "(defun factor-expr (V0 V1 V2) (cond ((> V0 50) 0) (true (+ (* V0 V1) (* V0 V2)))))\n"
            "(defun factor-comm (V0 V1 V2) (+ (* V1 V0) (* V2 V0)))\n"
            "(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))\n",
            encoding="utf-8",
        )

        # Test 1: Run frontier.py on examples/factor.shen without --prove.
        store1 = work / "store1"
        run_frontier(
            factor_src, "-e", "app-main", "--store", store1,
            "--candidate", f"broken-plus1={broken_plus1}",
            "--candidate", f"broken-gt50={broken_gt50}",
            "--rounds", "1",
            "factor-expr", "factor-comm", "factor-fold",
        )
        reg_files = list(store1.glob("*/registry.json"))
        assert len(reg_files) == 1, f"expected 1 registry.json, got {reg_files}"
        reg = json.loads(reg_files[0].read_text(encoding="utf-8"))
        by_id = {c["id"]: c for c in reg["candidates"]}

        for good_id in ("anvil-forged", "spec-baseline"):
            assert by_id[good_id]["state"] == "proof_pending", f"{good_id}: {by_id[good_id]}"
            assert by_id[good_id]["counterexample"] is None, f"{good_id}: {by_id[good_id]}"
            assert by_id[good_id]["profile"] is not None, f"{good_id}: {by_id[good_id]}"
        assert reg["candidate_frontier"], reg
        assert set(reg["candidate_frontier"]).issubset({"anvil-forged", "spec-baseline"}), reg

        for bad_id, expected_target in (("broken-plus1", "factor-expr"), ("broken-gt50", "factor-expr")):
            rec = by_id[bad_id]
            assert rec["state"] == "falsified", f"expected {bad_id} falsified: {rec}"
            cex = rec["counterexample"]
            assert isinstance(cex, dict), f"expected counterexample dict for {bad_id}: {rec}"
            assert cex["target"] == expected_target, f"wrong target for {bad_id}: {cex}"
            assert isinstance(cex["args"], list) and len(cex["args"]) == 3, f"bad args for {bad_id}: {cex}"
            assert all(isinstance(x, int) and abs(x) <= 100 for x in cex["args"]), (
                f"expected small shrunk integer counterexample for {bad_id}: {cex}"
            )
            assert "FAIL " in cex["raw"] and "shrunk" in cex["raw"], f"bad raw format for {bad_id}: {cex}"
            assert bad_id not in reg["pareto_frontier"], f"{bad_id} leaked into pareto_frontier: {reg}"
            assert bad_id not in reg["candidate_frontier"], f"{bad_id} leaked into candidate_frontier: {reg}"
            print(f"[PASS] {bad_id}: target={cex['target']} shrunk={cex['args']} raw={cex['raw']}")

        # Specifically check shrinking produced exact minimal counterexamples.
        assert by_id["broken-plus1"]["counterexample"]["args"] == [0, 0, 0], by_id["broken-plus1"]["counterexample"]
        assert by_id["broken-gt50"]["counterexample"]["args"][0] == 51, by_id["broken-gt50"]["counterexample"]

        # Test 2: Mock BURI_DIR with --prove to verify anvil-prove is NOT invoked for falsified candidates.
        mock_buri = work / "mock-buri"
        mock_buri.mkdir()
        prove_log = work / "prove.log"
        check_log = work / "check.log"
        (mock_buri / "Makefile").write_text(
            "anvil-check:\n"
            f"\t@echo $(notdir $(ANVIL_BUNDLE)) >> {check_log}\n"
            "anvil-prove:\n"
            f"\t@echo $(notdir $(ANVIL_BUNDLE)) >> {prove_log}\n",
            encoding="utf-8",
        )
        store2 = work / "store2"
        run_frontier(
            factor_src, "-e", "app-main", "--store", store2,
            "--candidate", f"broken-plus1={broken_plus1}",
            "--candidate", f"broken-gt50={broken_gt50}",
            "--rounds", "1",
            "--prove",
            "factor-expr", "factor-comm", "factor-fold",
            env_extra={"BURI_DIR": str(mock_buri)},
        )
        reg2 = json.loads(next(store2.glob("*/registry.json")).read_text(encoding="utf-8"))
        by_id2 = {c["id"]: c for c in reg2["candidates"]}
        proved = [line.strip() for line in prove_log.read_text(encoding="utf-8").splitlines() if line.strip()]
        assert "anvil-forged" in proved and "spec-baseline" in proved, f"expected valid candidates proved: {proved}"
        assert "broken-plus1" not in proved, f"anvil-prove was called for broken-plus1! log={proved}"
        assert "broken-gt50" not in proved, f"anvil-prove was called for broken-gt50! log={proved}"
        assert by_id2["anvil-forged"]["state"] == "proven"
        assert by_id2["spec-baseline"]["state"] == "proven"
        assert by_id2["broken-plus1"]["state"] == "falsified"
        assert by_id2["broken-gt50"]["state"] == "falsified"
        print(f"[PASS] --prove skipped falsified candidates; proved={proved}")

        # Test 3: --prop-trials 0 disables prop filtering (broken-gt50 passes entry binary check).
        store3 = work / "store3"
        run_frontier(
            factor_src, "-e", "app-main", "--store", store3,
            "--candidate", f"broken-gt50={broken_gt50}",
            "--prop-trials", "0",
            "--rounds", "1",
            "factor-expr", "factor-comm", "factor-fold",
        )
        reg3 = json.loads(next(store3.glob("*/registry.json")).read_text(encoding="utf-8"))
        by_id3 = {c["id"]: c for c in reg3["candidates"]}
        assert by_id3["broken-gt50"]["state"] == "proof_pending", by_id3["broken-gt50"]
        assert by_id3["broken-gt50"]["counterexample"] is None, by_id3["broken-gt50"]
        print("[PASS] --prop-trials 0 disables prop falsification")

        # Test 4: ADT/list function throwing on plain ints falls back cleanly (returns None).
        adt_spec = work / "adt_spec.kl"
        adt_cand = work / "adt_cand.kl"
        adt_spec.write_text(
            "(defun fast-sum (V0) (cond ((= V0 ()) 0) (true (+ (hd V0) (fast-sum (tl V0))))))\n",
            encoding="utf-8",
        )
        adt_cand.write_text(
            "(defun fast-sum (V0) (cond ((= V0 ()) 0) (true (+ (hd V0) (fast-sum (tl V0))))))\n",
            encoding="utf-8",
        )
        assert frontier.prop_falsify(stlib, adt_spec, adt_cand, 50) is None
        print("[PASS] ADT/list target skipped cleanly without false rejection")

        # Test 5: Candidate-only runtime error (division by zero) is falsified & shrunk.
        div_spec = work / "div_spec.kl"
        div_cand = work / "div_cand.kl"
        div_spec.write_text("(defun safe-id (V0) V0)\n", encoding="utf-8")
        div_cand.write_text("(defun safe-id (V0) (/ (* V0 V0) V0))\n", encoding="utf-8")
        cex_div = frontier.prop_falsify(stlib, div_spec, div_cand, 50)
        assert cex_div is not None and cex_div["target"] == "safe-id" and cex_div["args"] == [0], cex_div
        print(f"[PASS] cand-only error caught and shrunk: {cex_div}")

        # Test 6: Candidate raising "integer overflow" is falsified & shrunk (no bypass).
        ovf_cand = work / "broken-overflow.kl"
        ovf_cand.write_text(
            '(defun factor-expr (V0 V1 V2) (simple-error "integer overflow"))\n'
            "(defun factor-comm (V0 V1 V2) (+ (* V1 V0) (* V2 V0)))\n"
            "(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))\n",
            encoding="utf-8",
        )
        store4 = work / "store4"
        run_frontier(
            factor_src, "-e", "app-main", "--store", store4,
            "--candidate", f"broken-overflow={ovf_cand}",
            "--rounds", "1",
            "factor-expr", "factor-comm", "factor-fold",
        )
        reg4 = json.loads(next(store4.glob("*/registry.json")).read_text(encoding="utf-8"))
        by_id4 = {c["id"]: c for c in reg4["candidates"]}
        assert by_id4["broken-overflow"]["state"] == "falsified", by_id4["broken-overflow"]
        ovf_cex = by_id4["broken-overflow"]["counterexample"]
        assert isinstance(ovf_cex, dict) and ovf_cex["target"] == "factor-expr", by_id4["broken-overflow"]
        assert ovf_cex["args"] == [0, 0, 0], ovf_cex
        assert "broken-overflow" not in reg4["pareto_frontier"], reg4
        print(f"[PASS] broken-overflow falsified and shrunk: {ovf_cex}")

        # Test 7: rename_kl_forms renames (fn foo) even when shadowed by (lambda foo ...).
        fn_forms = frontier.parse_kl_forms("(defun foo (X) (lambda foo ((fn foo) 1)))")
        renamed, rmap = frontier.rename_kl_forms(fn_forms, "anvil-spec-")
        assert rmap == {"foo": "anvil-spec-foo"}, rmap
        rendered = frontier.format_kl_form(renamed[0])
        assert rendered == "(defun anvil-spec-foo (X) (lambda foo ((fn anvil-spec-foo) 1)))", rendered
        print(f"[PASS] rename_kl_forms preserved global (fn foo) under lambda shadowing: {rendered}")

        # Test 8: Shen/KL strings do NOT backslash-escape closing quotes.
        bs_tokens = frontier._tokenize_kl('(defun s () "foo\\")')
        assert bs_tokens == ["(", "defun", "s", "(", ")", '"foo\\"', ")"], bs_tokens
        bs_forms = frontier.parse_kl_forms('(defun s () "foo\\")')
        assert frontier.format_kl_form(bs_forms[0]) == '(defun s () "foo\\")', bs_forms
        print(f"[PASS] backslash-terminated Shen string tokenized cleanly: {bs_tokens}")

    print("[PASS] All tests/frontier_prop.py checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
