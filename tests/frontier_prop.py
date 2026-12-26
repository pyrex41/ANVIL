#!/usr/bin/env python3
"""Tests for lib/prop.shen differential falsification & shrinking in tools/frontier.py."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest import mock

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

        # Test 9: Deduplicate candidates by residual_kl_digest (skip anvil-check, prop_falsify, emit/bench, anvil-prove).
        dup_forged = work / "dup-forged.kl"
        dup_forged.write_bytes((store1 / "_base_bundle" / "residual.kl").read_bytes())
        dup_broken = work / "dup-broken.kl"
        dup_broken.write_bytes(broken_plus1.read_bytes())

        prove_log_dedup = work / "prove_dedup.log"
        check_log_dedup = work / "check_dedup.log"
        mock_buri_dedup = work / "mock-buri-dedup"
        mock_buri_dedup.mkdir()
        (mock_buri_dedup / "Makefile").write_text(
            "anvil-check:\n"
            f"\t@echo $(notdir $(ANVIL_BUNDLE)) >> {check_log_dedup}\n"
            "anvil-prove:\n"
            f"\t@echo $(notdir $(ANVIL_BUNDLE)) >> {prove_log_dedup}\n",
            encoding="utf-8",
        )
        store_dedup = work / "store_dedup"
        run_frontier(
            factor_src, "-e", "app-main", "--store", store_dedup,
            "--candidate", f"dup-forged={dup_forged}",
            "--candidate", f"broken-plus1={broken_plus1}",
            "--candidate", f"dup-broken={dup_broken}",
            "--rounds", "1",
            "--prove",
            "factor-expr", "factor-comm", "factor-fold",
            env_extra={"BURI_DIR": str(mock_buri_dedup)},
        )
        reg_d = json.loads(next(store_dedup.glob("*/registry.json")).read_text(encoding="utf-8"))
        by_id_d = {c["id"]: c for c in reg_d["candidates"]}
        proved_d = [line.strip() for line in prove_log_dedup.read_text(encoding="utf-8").splitlines() if line.strip()]
        checked_d = [line.strip() for line in check_log_dedup.read_text(encoding="utf-8").splitlines() if line.strip()]

        assert by_id_d["anvil-forged"]["dedup_of"] is None, by_id_d["anvil-forged"]
        assert by_id_d["dup-forged"]["dedup_of"] == "anvil-forged", by_id_d["dup-forged"]
        assert by_id_d["dup-forged"]["state"] == by_id_d["anvil-forged"]["state"] == "proven", by_id_d["dup-forged"]
        assert by_id_d["dup-forged"]["profile"] == by_id_d["anvil-forged"]["profile"], (
            by_id_d["dup-forged"], by_id_d["anvil-forged"]
        )
        assert proved_d.count("anvil-forged") == 1, f"expected anvil-forged proved once: {proved_d}"
        assert "dup-forged" not in proved_d, f"anvil-prove invoked for dup-forged! log={proved_d}"
        assert "dup-forged" not in checked_d, f"anvil-check invoked for dup-forged! log={checked_d}"

        assert by_id_d["broken-plus1"]["dedup_of"] is None, by_id_d["broken-plus1"]
        assert by_id_d["dup-broken"]["dedup_of"] == "broken-plus1", by_id_d["dup-broken"]
        assert by_id_d["dup-broken"]["state"] == "falsified", by_id_d["dup-broken"]
        assert by_id_d["dup-broken"]["counterexample"] == by_id_d["broken-plus1"]["counterexample"], (
            by_id_d["dup-broken"], by_id_d["broken-plus1"]
        )
        assert by_id_d["dup-broken"]["reason"] == by_id_d["broken-plus1"]["reason"], (
            by_id_d["dup-broken"], by_id_d["broken-plus1"]
        )
        assert "dup-broken" not in proved_d, f"anvil-prove invoked for dup-broken! log={proved_d}"
        assert "dup-broken" not in checked_d, f"anvil-check invoked for dup-broken! log={checked_d}"
        assert "dup-broken" not in reg_d["pareto_frontier"], reg_d
        assert "dup-broken" not in reg_d["candidate_frontier"], reg_d

        # Directly verify prop_falsify is skipped for duplicate candidates (both valid and falsified).
        prop_called: list[str] = []
        orig_prop_falsify = frontier.prop_falsify

        def spy_prop_falsify(stlib_arg, spec_arg, res_arg, trials_arg, target_names=None, timeout=30):
            prop_called.append(Path(res_arg).parent.name)
            return orig_prop_falsify(stlib_arg, spec_arg, res_arg, trials_arg, target_names=target_names, timeout=timeout)

        store_dedup_spy = work / "store_dedup_spy"
        argv = [
            "frontier.py",
            str(factor_src), "-e", "app-main", "--store", str(store_dedup_spy),
            "--candidate", f"dup-forged={dup_forged}",
            "--candidate", f"broken-plus1={broken_plus1}",
            "--candidate", f"dup-broken={dup_broken}",
            "--rounds", "1",
            "--prove",
            "factor-expr", "factor-comm", "factor-fold",
        ]
        with mock.patch.dict(os.environ, {"BURI_DIR": str(mock_buri_dedup)}), \
             mock.patch.object(sys, "argv", argv), \
             mock.patch.object(frontier, "prop_falsify", side_effect=spy_prop_falsify):
            assert frontier.main() == 0
        assert "anvil-forged" in prop_called and "broken-plus1" in prop_called, prop_called
        assert "dup-forged" not in prop_called, f"prop_falsify invoked for dup-forged: {prop_called}"
        assert "dup-broken" not in prop_called, f"prop_falsify invoked for dup-broken: {prop_called}"
        print(f"[PASS] dedup skipped checks/prop/prove; proved={proved_d} prop_called={prop_called}")

    print("[PASS] All tests/frontier_prop.py checks passed.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
