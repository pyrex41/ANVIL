"""End-to-end tests for ANVIL: KBC equational solving, prop shrinking, and Futamura forging."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*cmd, cwd, success=True, timeout=60):
    result = subprocess.run(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=timeout)
    if (result.returncode == 0) != success:
        raise SystemExit(f"{cmd} exited {result.returncode}:\n{result.stdout}")
    return result.stdout


with tempfile.TemporaryDirectory(prefix="anvil-test-") as tmp:
    work = Path(tmp)
    cli = shutil.copy(ROOT / "build/anvil", work / "anvil")

    # 1. Solve both unmodified groups.shen theorems via bounded KBC completion.
    groups = ROOT / ".deps/kernel/lib/thorn/Problems/groups.shen"
    out = run(cli, "solve", groups, cwd=work)
    if "is unproved" in out:
        raise SystemExit(f"groups.shen still had an unproved theorem:\n{out}")
    trues = [line.strip() for line in out.splitlines() if line.strip() == "true"]
    if len(trues) < 2:
        raise SystemExit(f"expected both groups.shen theorems proved true, got:\n{out}")

    # 2. Catch a deliberately broken law via -m prop shrinking before proof search.
    broken = work / "broken.shen"
    broken.write_text(
        "(define bad-rev [] -> [] [X | Xs] -> [X | Xs])\n"
        "(anvil.fuzz-law bad-rev-law [[xs [list int]]] [[bad-rev xs] = [reverse xs]] 1 100)\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", broken, cwd=work, success=False)
    if "[ANVIL] Falsified bad-rev-law" not in out or "Shrunk counterexample:" not in out:
        raise SystemExit(f"expected prop counterexample shrinking, got:\n{out}")
    bad_bin = work / "should-not-exist"
    run(cli, "forge", "--closed", broken, "-e", "app-main", "-o", bad_bin, cwd=work, success=False)
    if bad_bin.exists():
        raise SystemExit("forge created a binary despite failed verification")

    # 3. Verify & forge packet.shen (--closed) and inspect eliminated KLambda.
    packet_src = shutil.copy(ROOT / "examples/packet.shen", work / "packet.shen")
    packet_bin = work / "packet-app"
    out = run(cli, "forge", "--closed", "--print-kl", packet_src,
              "-e", "app-main", "-o", packet_bin, "handle-frame", cwd=work)
    for marker in ("[ANVIL] Verified rev-append", "[ANVIL] Verified rev-involutive",
                   "[ANVIL] Supercompiled handle-frame"):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in packet forge output:\n{out}")
    kl_lines = [l for l in out.splitlines() if l.startswith("[ANVIL] KL handle-frame:")]
    if len(kl_lines) != 1 or "[hd " not in kl_lines[0] or "rev" in kl_lines[0] or "error" in kl_lines[0]:
        raise SystemExit(f"unexpected handle-frame residual KL:\n{out}")

    # 4. Forge futamura.shen (--closed) and inspect straight-line + looping 1st Futamura KL.
    fut_src = shutil.copy(ROOT / "examples/futamura.shen", work / "futamura.shen")
    fut_bin = work / "futamura-app"
    out = run(cli, "forge", "--closed", "--print-kl", fut_src,
              "-e", "app-main", "-o", fut_bin, "fast-pipeline", "run-loop", cwd=work)
    for marker in ("[ANVIL] Verified scale-zero",
                   "[ANVIL] Supercompiled fast-pipeline (0 residual helpers)",
                   "[ANVIL] Supercompiled run-loop (1 residual helpers)"):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in futamura forge output:\n{out}")
    fast_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL fast-pipeline:")), "")
    loop_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL run-loop:")), "")
    if (not fast_kl or "run-prog" in fast_kl or "lookup" in fast_kl or "scale-add" in fast_kl):
        raise SystemExit(f"fast-pipeline was not fully specialized:\n{fast_kl}")
    if (not loop_kl or "exec-loop_spec" not in loop_kl or "[exec-loop " in loop_kl):
        raise SystemExit(f"run-loop was not folded into a residual loop:\n{loop_kl}")

    # 5. Forge factor.shen (--closed) and verify native -m egraph factoring & folding.
    factor_src = shutil.copy(ROOT / "examples/factor.shen", work / "factor.shen")
    factor_bin = work / "factor-app"
    out = run(cli, "forge", "--closed", "--print-kl", factor_src,
              "-e", "app-main", "-o", factor_bin,
              "factor-expr", "factor-comm", "factor-fold", cwd=work)
    for marker in ("[ANVIL] Verified mul-dist",
                   "[ANVIL] Supercompiled factor-expr (0 residual helpers)",
                   "[ANVIL] Supercompiled factor-comm (0 residual helpers)",
                   "[ANVIL] Supercompiled factor-fold (0 residual helpers)"):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in factor forge output:\n{out}")
    expr_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL factor-expr:")), "")
    comm_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL factor-comm:")), "")
    fold_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL factor-fold:")), "")
    if expr_kl.count("[* ") != 1 or expr_kl.count("[+ ") != 1:
        raise SystemExit(f"factor-expr was not factored to one mul and one add:\n{expr_kl}")
    if comm_kl.count("[* ") != 1 or comm_kl.count("[+ ") != 1:
        raise SystemExit(f"factor-comm was not factored via comm+dist:\n{comm_kl}")
    if fold_kl.count("[* ") != 1 or "[+ " in fold_kl or " 5 " not in f"{fold_kl} ":
        raise SystemExit(f"factor-fold was not factored and folded to (* 5 x):\n{fold_kl}")

    # 6. Incremental Peano induction proof transcript (add-assoc.shen).
    out = run(cli, "prove", ROOT / "examples/add-assoc.shen", cwd=work)
    if "Wrote add-associative-proof.txt" not in out:
        raise SystemExit(f"add-assoc did not emit transcript:\n{out}")
    add_prf = (work / "add-associative-proof.txt").read_text()
    for marker in ("ASSOCIATIVITY OF ADDITION", "BASE CASE: n = 0.",
                   "INDUCTIVE STEP.", "CONCLUSION BY MATHEMATICAL INDUCTION.",
                   "> rewriteA", "> hyp"):
        if marker not in add_prf:
            raise SystemExit(f"missing {marker!r} in add-associative-proof.txt")

    # 7. Incremental explicit-equality case-splitting transcript (geo169-slice.shen).
    out = run(cli, "prove", ROOT / "examples/geo169-slice.shen", cwd=work)
    if "Wrote geo169-slice-proof.txt" not in out or "equality = true" in out:
        raise SystemExit(f"unexpected geo169-slice output:\n{out}")
    geo_prf = (work / "geo169-slice-proof.txt").read_text()
    for marker in ("Use the kernel equality notation with general rewriting disabled",
                   "Two common points force point coincidence or line coincidence.",
                   "Close both alternatives of this geometric case.",
                   "> hyp"):
        if marker not in geo_prf:
            raise SystemExit(f"missing {marker!r} in geo169-slice-proof.txt")

    # 8. Automated e-graph congruence + case-splitting planner -> Tarver (datatype plan) -> THORN20.
    out = run(cli, "prove", ROOT / "examples/auto-geo169.shen", cwd=work)
    if ("Wrote auto-geo169-proof.txt" not in out or "equality = true" in out
            or "needed for proof DAG." not in out
            or "[ANVIL] Tarver (datatype plan) typecheck passed." not in out):
        raise SystemExit(f"unexpected auto-geo169 output:\n{out}")
    dag_line = next(l for l in out.splitlines() if "needed for proof DAG." in l)
    parts = dag_line.replace(";", "").split()
    explored, needed = int(parts[2]), int(parts[4])
    if not (explored > needed > 0):
        raise SystemExit(f"expected backward DAG pruning (explored > needed > 0), got: {dag_line}")
    auto_prf = (work / "auto-geo169-proof.txt").read_text()
    for marker in ("Automated ANVIL E-Graph + Case-Split Planner -> THORN Verifier",
                   "Derived consequence ",
                   "Case split from disjunctive axiom.",
                   "Close both alternatives of this case split."):
        if marker not in auto_prf:
            raise SystemExit(f"missing {marker!r} in auto-geo169-proof.txt")

    # 9. Edge-case hardening: reject partial defverified, guard egraph-rule-safe?,
    #    and specialize a deep 150-instruction static DSL program without running out of fuel.
    partial_src = work / "partial.shen"
    partial_src.write_text(
        "(defverified only-empty [] -> 0)\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", partial_src, cwd=work, success=False)
    if "Partial defverified only-empty" not in out:
        raise SystemExit(f"expected partial defverified rejection, got:\n{out}")

    egraph_guard_src = work / "egraph-guard.shen"
    egraph_guard_src.write_text(
        "(if (and (anvil.egraph-rule-safe? [* 0 (intern \"?x\")] 0)\n"
        "         (not (anvil.egraph-rule-safe? 0 [* 0 (intern \"?x\")]))\n"
        "         (not (anvil.egraph-rule-safe? [zero] [* 0 (intern \"?x\")]))\n"
        "         (not (anvil.egraph-rule-safe? [zero] 0))\n"
        "         (not (anvil.egraph-rule-safe? [(intern \"?f\") (intern \"?x\")] (intern \"?x\"))))\n"
        "    ok\n"
        "    (error \"egraph-rule-safe? guard failed\"))\n"
        "(define app-main -> (output \"ok~%\"))\n"
    )
    run(cli, "verify", egraph_guard_src, cwd=work)

    deep_prog = " ".join(["[add 1]"] * 150)
    deep_src = work / "deep-dsl.shen"
    deep_src.write_text(
        "(anvil.allow-unfold [run-deep])\n"
        "(define run-deep\n"
        "  [] Acc -> Acc\n"
        "  [[add K] | Rest] Acc -> (run-deep Rest (+ Acc K)))\n"
        f"(define deep-150 X -> (run-deep [{deep_prog}] X))\n"
        "(define app-main -> (output \"~S~%\" (deep-150 7)))\n"
    )
    deep_bin = work / "deep-app"
    out = run(cli, "forge", "--closed", "--print-kl", deep_src,
              "-e", "app-main", "-o", deep_bin, "deep-150", cwd=work)
    deep_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL deep-150:")), "")
    if ("[ANVIL] Supercompiled deep-150 (0 residual helpers)" not in out
            or not deep_kl or "run-deep" in deep_kl):
        raise SystemExit(f"deep-150 was not fully specialized:\n{out}")
    deep_src.unlink()

    # 10. Move 1: Call-graph auto-discovery (zero trailing target names on CLI).
    packet_auto_bin = work / "packet-auto"
    out = run(cli, "forge", "--closed", "--print-kl", packet_src,
              "-e", "app-main", "-o", packet_auto_bin, cwd=work)
    auto_kl = [l for l in out.splitlines() if l.startswith("[ANVIL] KL handle-frame:")]
    if (len(auto_kl) != 1 or "[hd " not in auto_kl[0]
            or "rev" in auto_kl[0] or "error" in auto_kl[0]):
        raise SystemExit(f"auto-discovered handle-frame KL was unexpected:\n{out}")

    # 11. Move 3: defdata tree induction, mirror elimination (auto-discovered), and partial rejection.
    tree_src = shutil.copy(ROOT / "examples/tree.shen", work / "tree.shen")
    tree_bin = work / "tree-app"
    out = run(cli, "forge", "--closed", "--print-kl", tree_src,
              "-e", "app-main", "-o", tree_bin, cwd=work)
    for marker in ("[ANVIL] Verified mirror-involutive",
                   "[ANVIL] Verified sum-mirror-invariant",
                   "[ANVIL] Supercompiled fast-sum (0 residual helpers)"):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in tree forge output:\n{out}")
    fast_sum_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL fast-sum:")), "")
    if not fast_sum_kl or "mirror" in fast_sum_kl or "[tree-sum " not in fast_sum_kl:
        raise SystemExit(f"fast-sum did not eliminate mirror:\n{fast_sum_kl}")
    tree_src.unlink()

    partial_tree = work / "partial-tree.shen"
    partial_tree.write_text(
        "(defdata tree [leaf int] [node tree tree])\n"
        "(defverified bad-mirror [leaf X] -> [leaf X])\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", partial_tree, cwd=work, success=False)
    if "missing constructor node for datatype tree" not in out:
        raise SystemExit(f"expected missing constructor node diagnostic, got:\n{out}")

    # 12. Move 2 + Sprint 1: Mixed group-theory + relational Horn search via `anvil solve --cache`
    #     with a branching dead-end diamond so failure caching registers hits > 0.
    mixed_src = work / "mixed-maude.shen"
    mixed_src.write_text(
        "(set thorn.*depth* 8)\n"
        "(kb->\n"
        "  [[all x [[plus e x] = x]]\n"
        "   [all x [[plus x e] = x]]\n"
        "   [all x [[plus [inv x] x] = e]]\n"
        "   [all x [[plus x [inv x]] = e]]\n"
        "   [all x [all y [all z [[plus [plus x y] z] = [plus x [plus y z]]]]]]\n"
        "   [[p d1] => [p [plus e a]]]\n"
        "   [[p d2] => [p [plus e a]]]\n"
        "   [[p m1] => [p d1]]\n"
        "   [[p m1] => [p d2]]\n"
        "   [[p m2] => [p m1]]\n"
        "   [[p m3] => [p m1]]\n"
        "   [[p m4] => [p m2]]\n"
        "   [[p m4] => [p m3]]\n"
        "   [[p m5] => [p m4]]\n"
        "   [[p b] => [p [plus e a]]]\n"
        "   [[p c] => [p [inv [inv b]]]]\n"
        "   [[p d] => [p [plus [inv k] [plus k c]]]]\n"
        "   [[p f1] => [p d]]\n"
        "   [[p f2] => [p f1]]\n"
        "   [[p goal] => [p f2]]\n"
        "   [p [plus e goal]]])\n"
        "(if (<-kb [p [plus a [plus [inv k] k]]])\n"
        "    (output \"mixed-proved rewrite=~S hits=~S~%\" (value thorn.*rewrite?*) (value anvil.memo.hits))\n"
        "    (error \"mixed maude+memo query failed\"))\n"
    )
    out = run(cli, "solve", "--cache", mixed_src, cwd=work)
    if "mixed-proved rewrite=false hits=" not in out:
        raise SystemExit(f"expected mixed maude+memo proof with rewrite=false, got:\n{out}")
    hits_line = next(l for l in out.splitlines() if l.startswith("mixed-proved "))
    hits_val = int(hits_line.split("hits=")[1].strip())
    if hits_val <= 0:
        raise SystemExit(f"expected anvil.memo.hits > 0 on mixed maude+memo DAG, got:\n{out}")

    # 13. Sprint 1: False defdata law rejection & mutual-recursion / fn-callback discovery.
    false_tree = work / "false-tree.shen"
    false_tree.write_text(
        "(defdata tree [leaf int] [node tree tree])\n"
        "(defverified mirror\n"
        "  [leaf X] -> [leaf X]\n"
        "  [node L R] -> [node (mirror R) (mirror L)])\n"
        "(anvil.verify-law bad-mirror-id [all t [[mirror t] = t]] [])\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", false_tree, cwd=work, success=False)
    if "Verification failed for bad-mirror-id" not in out:
        raise SystemExit(f"expected false tree law rejection, got:\n{out}")

    fn_cb_src = work / "fn-cb.shen"
    fn_cb_src.write_text(
        "(define cb-double X -> (+ X X))\n"
        "(define ping 0 -> 0 N -> (pong (- N 1)))\n"
        "(define pong 0 -> 0 N -> (ping (- N 1)))\n"
        "(define run-cb Xs -> (let M (map (fn cb-double) Xs) (+ (hd M) (ping 2))))\n"
        "(define app-main -> (output \"~S~%\" (run-cb [3 4])))\n"
        "(let Disc (anvil.discover-targets app-main)\n"
        "  (if (and (element? cb-double Disc) (element? ping Disc) (element? pong Disc) (element? run-cb Disc))\n"
        "      ok\n"
        "      (error \"missing fn-callback or mutual-recursion targets: ~S\" Disc)))\n"
    )
    run(cli, "verify", fn_cb_src, cwd=work)

    # 14. Sprint 2: Guarded laws, mutual datatype induction, --manifest, and --profile.
    guarded_src = work / "guarded-mutual.shen"
    guarded_src.write_text(
        "(defverified scale-add 0 X -> X N X -> (+ N X))\n"
        "(anvil.verify-law scale-guarded\n"
        "  [all x [all y [[x = 0] => [[scale-add x y] = y]]]] [])\n"
        "(defdata-mutual\n"
        "  [expr [lit int] [neg expr] [wrap stmt]]\n"
        "  [stmt [noop] [eval-e expr]])\n"
        "(defverified expr-id\n"
        "  [lit X]  -> [lit X]\n"
        "  [neg E]  -> [neg (expr-id E)]\n"
        "  [wrap S] -> [wrap (stmt-id S)])\n"
        "(defverified stmt-id\n"
        "  noop       -> noop\n"
        "  [eval-e E] -> [eval-e (expr-id E)])\n"
        "(anvil.verify-mutual-laws ast-id\n"
        "  [[e expr [[expr-id e] = e]]\n"
        "   [s stmt [[stmt-id s] = s]]] [])\n"
        "(define app-main -> (output \"ok~%\"))\n"
    )
    out = run(cli, "verify", "--profile", guarded_src, cwd=work)
    for marker in ("[ANVIL] Verified scale-guarded",
                   "[ANVIL] Verified ast-id (mutual induction)",
                   "[ANVIL] Profile (ms):"):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in guarded/mutual output:\n{out}")

    manifest_path = work / "packet-manifest.json"
    packet_prof_bin = work / "packet-prof"
    out = run(cli, "forge", "--closed", "--profile", "--manifest", manifest_path,
              packet_src, "-e", "app-main", "-o", packet_prof_bin, cwd=work)
    if "[ANVIL] Profile (ms):" not in out or "[ANVIL] Wrote manifest" not in out:
        raise SystemExit(f"missing profile or manifest output:\n{out}")
    manifest = json.loads(manifest_path.read_text())
    expected_sha = "sha256:" + hashlib.sha256(packet_src.read_bytes()).hexdigest()
    if (manifest["mode"] != "forge"
            or manifest["anvil_version"] != "0.3.0"
            or not manifest["shen_version"]
            or manifest["source_digest"] != expected_sha
            or manifest["closed"] is not True
            or "rev" not in manifest["defverified"]
            or "rev-involutive" not in manifest["verified_laws"]
            or len(manifest["fuzz_checks"]) < 1
            or "total" not in manifest["profile_ms"]):
        raise SystemExit(f"unexpected manifest contents: {manifest}")

    # 15. Independent manifest verification + tamper/claim-forgery detection,
    #     negative mutual-law, where-guard shadowing, and -m prop property suite.
    out = run(cli, "verify", "--check-manifest", manifest_path, cwd=work)
    if "[ANVIL] Manifest verified:" not in out:
        raise SystemExit(f"expected manifest verification pass, got:\n{out}")

    forged_manifest = work / "forged-manifest.json"
    forged_data = dict(manifest)
    forged_data["verified_laws"] = list(manifest["verified_laws"]) + ["fake-unproved-law"]
    forged_manifest.write_text(json.dumps(forged_data, indent=2) + "\n")
    out = run(cli, "verify", "--check-manifest", forged_manifest, cwd=work, success=False)
    if "Manifest claim mismatch: verified_law fake-unproved-law" not in out:
        raise SystemExit(f"expected manifest claim-forgery rejection, got:\n{out}")

    tampered_src = work / "packet-tampered.shen"
    shutil.copy(packet_src, tampered_src)
    tampered_manifest = work / "tampered-manifest.json"
    run(cli, "verify", "--manifest", tampered_manifest, tampered_src, cwd=work)
    tampered_src.write_text(tampered_src.read_text() + "\n\\ tampered\n")
    out = run(cli, "verify", "--check-manifest", tampered_manifest, cwd=work, success=False)
    if "Manifest source digest mismatch" not in out:
        raise SystemExit(f"expected manifest tamper rejection, got:\n{out}")

    bad_mutual = work / "bad-mutual.shen"
    bad_mutual.write_text(
        "(defdata-mutual\n"
        "  [expr [lit int] [neg expr] [wrap stmt]]\n"
        "  [stmt [noop] [eval-e expr]])\n"
        "(defverified expr-bad\n"
        "  [lit X]  -> [lit (+ X 1)]\n"
        "  [neg E]  -> [neg (expr-bad E)]\n"
        "  [wrap S] -> [wrap (stmt-bad S)])\n"
        "(defverified stmt-bad\n"
        "  noop       -> noop\n"
        "  [eval-e E] -> [eval-e (expr-bad E)])\n"
        "(anvil.verify-mutual-laws bad-ast-id\n"
        "  [[e expr [[expr-bad e] = e]]\n"
        "   [s stmt [[stmt-bad s] = s]]] [])\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", bad_mutual, cwd=work, success=False)
    if "Mutual verification failed for bad-ast-id" not in out:
        raise SystemExit(f"expected false mutual-law rejection, got:\n{out}")

    where_src = work / "where-guard.shen"
    where_src.write_text(
        "(defverified clamp\n"
        "  X -> 0 where (< X 0)\n"
        "  X -> X)\n"
        "(anvil.verify-law bad-clamp-zero [all x [[clamp x] = 0]] [])\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", where_src, cwd=work, success=False)
    if "Verification failed for bad-clamp-zero" not in out:
        raise SystemExit(f"expected where-guarded clause not admitted unconditionally, got:\n{out}")

    where_fallback = work / "where-fallback.shen"
    where_fallback.write_text(
        "(defverified clamp2\n"
        "  X -> 0 where (< X 0)\n"
        "  X -> X)\n"
        "(anvil.verify-law bad-clamp-id [all x [[clamp2 x] = x]] [])\n"
        "(define app-main -> (output \"unreachable~%\"))\n"
    )
    out = run(cli, "verify", where_fallback, cwd=work, success=False)
    if "Verification failed for bad-clamp-id" not in out:
        raise SystemExit(f"expected shadowed fallback after where-guard rejected, got:\n{out}")

    out = run(ROOT / "build/prover", "eval", "-l", ROOT / "tests/anvil-props.shen", cwd=work)
    if "All ANVIL -m prop properties passed" not in out:
        raise SystemExit(f"ANVIL -m prop property suite failed:\n{out}")

    # 16. Generalized KB planner (non-geometry theory) -> typed Tarver (datatype plan) + negative plan check.
    gen_plan_src = work / "general-plan.shen"
    gen_plan_src.write_text(
        "(define graph-kb ->\n"
        "  [[all x [x = x]]\n"
        "   [all x [all y [[x = y] => [y = x]]]]\n"
        "   [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]]\n"
        "   [all x [all y [all c [[[x = y] & [color y c]] => [color x c]]]]]\n"
        "   [all u [all w [[edge u w] => [[u = w] v [color u red]]]]]\n"
        "   [[[color a red] & [color b red]] => [bad a]]\n"
        "   [[a = b] => [bad a]]\n"
        "   [edge a b]\n"
        "   [color b red]])\n"
        "(plan.begin \"Generalized Graph-Coloring Tarver Plan\" false 8 (graph-kb))\n"
        "(anvil.auto-plan-kb 2 [] (graph-kb) [bad a])\n"
        "(plan.save-transcript \"graph-plan-proof.txt\")\n"
        "(output \"Wrote graph-plan-proof.txt~%\")\n"
    )
    out = run(cli, "prove", gen_plan_src, cwd=work)
    if ("Wrote graph-plan-proof.txt" not in out
            or "[ANVIL] Tarver (datatype plan) typecheck passed." not in out
            or "equality = true" in out):
        raise SystemExit(f"generalized Tarver plan failed:\n{out}")
    graph_prf = (work / "graph-plan-proof.txt").read_text()
    if "Case split from disjunctive axiom." not in graph_prf or "> hyp" not in graph_prf:
        raise SystemExit(f"unexpected graph-plan-proof.txt:\n{graph_prf}")

    bad_plan_src = work / "bad-tarver-plan.shen"
    bad_plan_src.write_text(
        "(let BadAST (plan.build-tarver-plan [[a = b]] [a = c]\n"
        "              [[\"smuggle\" [[a = c]] [a = c]]])\n"
        "  (plan.typecheck-tarver-plan BadAST))\n"
    )
    out = run(cli, "prove", bad_plan_src, cwd=work, success=False)
    if "failed Tarver (datatype plan) typecheck" not in out:
        raise SystemExit(f"expected Tarver (datatype plan) to reject smuggled axiom, got:\n{out}")

    # Remove compiler and sources to confirm all forged binaries are truly standalone closed executables.
    cli.unlink()
    packet_src.unlink()
    fut_src.unlink()
    factor_src.unlink()

    pkt_out = run(packet_bin, cwd=work).strip()
    if pkt_out != "42":
        raise SystemExit(f"expected packet-app output '42', got {pkt_out!r}")
    pkt_auto_out = run(packet_auto_bin, cwd=work).strip()
    if pkt_auto_out != "42":
        raise SystemExit(f"expected packet-auto output '42', got {pkt_auto_out!r}")
    tree_out = run(tree_bin, cwd=work).strip()
    if tree_out != "15":
        raise SystemExit(f"expected tree-app output '15', got {tree_out!r}")
    fut_out = run(fut_bin, cwd=work).strip()
    if fut_out != "pipeline=42 loop=24":
        raise SystemExit(f"expected futamura-app output 'pipeline=42 loop=24', got {fut_out!r}")
    fac_out = run(factor_bin, cwd=work).strip()
    if fac_out != "expr=49 comm=49 fold=45":
        raise SystemExit(f"expected factor-app output 'expr=49 comm=49 fold=45', got {fac_out!r}")
    deep_out = run(deep_bin, cwd=work).strip()
    if deep_out != "157":
        raise SystemExit(f"expected deep-app output '157', got {deep_out!r}")

print("ANVIL KBC, prop shrinking, egraph extraction, proof planning, and closed binaries passed")
