"""End-to-end tests for ANVIL: KBC equational solving, prop shrinking, and Futamura forging."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*cmd, cwd, success=True, timeout=60, env=None):
    result = subprocess.run(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=timeout, env=env)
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
    out = run(cli, "forge", "--assume-laws", "--closed", "--print-kl", packet_src,
              "-e", "app-main", "-o", packet_bin, "handle-frame", cwd=work)
    if "[ANVIL] Not proved: handle-frame (" not in out:
        raise SystemExit(f"the proof does not use laws, yet handle-frame is not reported:\n{out}")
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
                   "[ANVIL] Supercompiled run-loop (1 residual helpers)",
                   "[ANVIL] Proved fast-pipeline: same results and effects as before (assumes ",
                   "[ANVIL] Proved run-loop: same results and effects as before (assumes "):
        if marker not in out:
            raise SystemExit(f"missing {marker!r} in futamura forge output:\n{out}")
    fast_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL fast-pipeline:")), "")
    loop_kl = next((l for l in out.splitlines() if l.startswith("[ANVIL] KL run-loop:")), "")
    if (not fast_kl or "run-prog" in fast_kl or "lookup" in fast_kl or "scale-add" in fast_kl):
        raise SystemExit(f"fast-pipeline was not fully specialized:\n{fast_kl}")
    if (not loop_kl or "exec-loop_spec" not in loop_kl or "[exec-loop " in loop_kl):
        raise SystemExit(f"run-loop was not folded into a residual loop:\n{loop_kl}")

    # 4a. Proofs can be required or skipped. Without them nothing is saved.
    for flags, fns, made in ((["--require-proofs"], ["fast-pipeline", "run-loop"], True),
                             (["--require-proofs"], ["fast-pipeline", "exec-loop"], False),
                             (["--no-proofs"], ["exec-loop"], True)):
        target = work / "proofs-app"
        out = run(cli, "forge", "--closed", *flags, "--manifest", work / "proofs.json", fut_src,
                  "-e", "app-main", "-o", target, *fns, cwd=work, success=made)
        if target.exists() != made:
            raise SystemExit(f"{flags} {fns}: saved a program: {not made}\n{out}")
        if not made and "of the specialised functions not proved: exec-loop" not in out:
            raise SystemExit(f"--require-proofs does not say what is missing:\n{out}")
        if made:
            proofs = json.loads((work / "proofs.json").read_text())["proofs"]
            want = [] if "--no-proofs" in flags else [[f, "proved"] for f in fns]
            if [[p["fn"], p["status"]] for p in proofs] != want:
                raise SystemExit(f"{flags} {fns}: unexpected proofs in the manifest: {proofs}")
            (work / "proofs.json").unlink()
            target.unlink()

    # 4b. Specialising must not drop, repeat or reorder effects and errors.
    effects = (ROOT / "tests/effects.shen").read_text()
    plain = "\n".join(l for l in effects.splitlines() if not l.startswith("(anvil.allow-unfold"))
    (work / "effects.shen").write_text(effects)
    (work / "effects-plain.shen").write_text(plain)
    targets = ["by-cond"] + [f"p{i}" for i in range(1, 21)] + [f"q{i}" for i in range(1, 8)]
    out = run(cli, "forge", "--closed", "effects.shen", "-e", "app-main", "-o", "effects-app",
              *targets, cwd=work)
    if "Supercompiled p13 (1 residual helpers)" not in out:
        raise SystemExit(f"effects.shen no longer exercises folding:\n{out}")
    run(cli, "forge", "--closed", "effects-plain.shen", "-e", "app-main", "-o", "effects-plain-app",
        "app-main", cwd=work)
    before = run(work / "effects-plain-app", cwd=work)
    after = run(work / "effects-app", cwd=work)
    if "Supercompiled q7 (1 residual helpers)" not in out or 'q7 "a" is' not in before:
        raise SystemExit(f"q7 no longer tests which error comes first:\n{out}\n{before}")
    if before != after or "<1><10><1><13><1><16>p12 -15" not in before:
        raise SystemExit(f"specialising changed effects:\n{before}\nbecame\n{after}")

    # 5. Forge factor.shen (--closed) and verify native -m egraph factoring & folding.
    factor_src = shutil.copy(ROOT / "examples/factor.shen", work / "factor.shen")
    factor_bin = work / "factor-app"
    out = run(cli, "forge", "--assume-laws", "--closed", "--print-kl", factor_src,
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
    #    and specialize a deep static DSL program of 150 instructions, and of 600, without
    #    running out of fuel. The short one is proved; the long one reaches a time limit.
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

    for size, seconds, report in (
            (150, "30", "Proved {}: same results"),
            (600, "1", "Not proved: {} (not finished in 1 seconds")):
        name = f"deep-{size}"
        deep_prog = " ".join(["[add 1]"] * size)
        deep_src = work / "deep-dsl.shen"
        deep_src.write_text(
            "(anvil.allow-unfold [run-deep])\n"
            "(define run-deep\n"
            "  [] Acc -> Acc\n"
            "  [[add K] | Rest] Acc -> (run-deep Rest (+ Acc K)))\n"
            f"(define {name} X -> (run-deep [{deep_prog}] X))\n"
            f"(define app-main -> (output \"~S~%\" ({name} 7)))\n"
        )
        deep_bin = work / name
        out = run(cli, "forge", "--closed", "--print-kl", "--proof-seconds", seconds, deep_src,
                  "-e", "app-main", "-o", deep_bin, name, cwd=work)
        deep_kl = next((l for l in out.splitlines() if l.startswith(f"[ANVIL] KL {name}:")), "")
        if (f"[ANVIL] Supercompiled {name} (0 residual helpers)" not in out
                or not deep_kl or "run-deep" in deep_kl
                or "[ANVIL] " + report.format(name) not in out):
            raise SystemExit(f"{name} was not specialized or reported as expected:\n{out}")
        if run(deep_bin, cwd=work).strip() != str(size + 7):
            raise SystemExit(f"{name} gives a wrong answer")
        deep_src.unlink()

    # 10. Move 1: Call-graph auto-discovery (zero trailing target names on CLI).
    packet_auto_bin = work / "packet-auto"
    out = run(cli, "forge", "--assume-laws", "--closed", "--print-kl", packet_src,
              "-e", "app-main", "-o", packet_auto_bin, cwd=work)
    auto_kl = [l for l in out.splitlines() if l.startswith("[ANVIL] KL handle-frame:")]
    if (len(auto_kl) != 1 or "[hd " not in auto_kl[0]
            or "rev" in auto_kl[0] or "error" in auto_kl[0]):
        raise SystemExit(f"auto-discovered handle-frame KL was unexpected:\n{out}")

    # 11. Move 3: defdata tree induction, mirror elimination (auto-discovered), and partial rejection.
    tree_src = shutil.copy(ROOT / "examples/tree.shen", work / "tree.shen")
    tree_bin = work / "tree-app"
    out = run(cli, "forge", "--assume-laws", "--closed", "--print-kl", tree_src,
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
    out = run(cli, "forge", "--assume-laws", "--closed", "--profile", "--manifest", manifest_path,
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

    # 8. Buri proof-carrying bundle for factor.shen (cert-v3 pure S-expr, no certificate.json by default).
    def check_bundle_digests(bundle_dir, src_path, expect_legacy_json=False):
        spec_p = bundle_dir / "spec.kl"
        res_p = bundle_dir / "residual.kl"
        entry_p = bundle_dir / "entry.kl"
        cert_kl_p = bundle_dir / "cert.kl"
        cert_p = bundle_dir / "certificate.json"
        for p in (spec_p, res_p, entry_p, cert_kl_p):
            if not p.is_file():
                raise SystemExit(f"missing bundle file: {p}")
        if expect_legacy_json:
            if not cert_p.is_file():
                raise SystemExit(f"missing legacy certificate.json in {bundle_dir}")
        elif cert_p.exists():
            raise SystemExit(f"unexpected certificate.json without --legacy-json in {bundle_dir}")
        spec_b = spec_p.read_bytes()
        res_b = res_p.read_bytes()
        entry_b = entry_p.read_bytes()
        cert_kl_b = cert_kl_p.read_bytes()
        spec_t = spec_b.decode()
        res_t = res_b.decode()
        cert_kl_t = cert_kl_b.decode()
        if "[" in spec_t or "[" in res_t:
            raise SystemExit(f"expected parenthesized KLambda without '[' in {bundle_dir}:\nspec:\n{spec_t}\nres:\n{res_t}")
        if "[" in cert_kl_t or "]" in cert_kl_t:
            raise SystemExit(f"unexpected bracket in cert.kl in {bundle_dir}:\n{cert_kl_t}")
        expected_src = f"sha256:{hashlib.sha256(src_path.read_bytes()).hexdigest()}"
        expected_spec = f"sha256:{hashlib.sha256(spec_b).hexdigest()}"
        expected_res = f"sha256:{hashlib.sha256(res_b).hexdigest()}"
        expected_entry = f"sha256:{hashlib.sha256(entry_b).hexdigest()}"
        for marker in (
            "(cert-v3",
            "(meta",
            '(format "anvil-buri-bundle-3")',
            f'(source "{expected_src}")',
            f'(spec "{expected_spec}")',
            f'(residual "{expected_res}")',
            f'(entry "{expected_entry}")',
            "(targets",
            "(b-theory",
        ):
            if marker not in cert_kl_t:
                raise SystemExit(f"missing {marker!r} in {cert_kl_p}:\n{cert_kl_t}")
        cert = None
        if expect_legacy_json:
            cert = json.loads(cert_p.read_text())
            if cert.get("format") != "anvil-buri-bundle-1":
                raise SystemExit(f"unexpected legacy bundle format: {cert.get('format')!r}")
            if cert.get("spec_kl_digest") != expected_spec:
                raise SystemExit(f"spec_kl_digest mismatch: {cert.get('spec_kl_digest')!r}")
            if cert.get("residual_kl_digest") != expected_res:
                raise SystemExit(f"residual_kl_digest mismatch: {cert.get('residual_kl_digest')!r}")
            if cert.get("entry_kl_digest") != expected_entry:
                raise SystemExit(f"entry_kl_digest mismatch: {cert.get('entry_kl_digest')!r}")
            if cert.get("cert_kl_digest") != f"sha256:{hashlib.sha256(cert_kl_b).hexdigest()}":
                raise SystemExit(f"cert_kl_digest mismatch: {cert.get('cert_kl_digest')!r}")
            if cert.get("source_digest") != expected_src:
                raise SystemExit(f"source_digest mismatch: {cert.get('source_digest')!r} != {expected_src!r}")
        return spec_t, res_t, cert_kl_t, cert

    factor_bundle = work / "factor-bundle"
    factor_bundle.mkdir()
    out = run(cli, "forge", "--assume-laws", "--buri-bundle", factor_bundle, "--print-kl",
              factor_src, "-e", "app-main", "-o", "/dev/null",
              "factor-expr", "factor-comm", "factor-fold", cwd=work)
    if f"[ANVIL] Wrote Buri bundle {factor_bundle}" not in out:
        raise SystemExit(f"missing Buri bundle confirmation for factor.shen:\n{out}")
    spec_text, res_text, cert_kl_text, _ = check_bundle_digests(factor_bundle, factor_src)
    for fn in ("factor-expr", "factor-comm", "factor-fold"):
        if f"(defun {fn} (" not in spec_text or f"(defun {fn} (" not in res_text:
            raise SystemExit(f"missing {fn} in factor bundle:\nspec:\n{spec_text}\nres:\n{res_text}")
    if "(+ (* " not in spec_text or "(* " not in res_text or "5" not in res_text:
        raise SystemExit(f"unexpected factor bundle KLambda:\nspec:\n{spec_text}\nres:\n{res_text}")
    if "(defun factor-fold (V0) (+ (* V0 2) (* V0 3)))" not in spec_text:
        raise SystemExit(f"expected alpha-normalized factor-fold in spec.kl:\n{spec_text}")
    if "(defun factor-fold (V0) (* 5 V0))" not in res_text:
        raise SystemExit(f"expected alpha-normalized factor-fold in residual.kl:\n{res_text}")
    # Verify alpha-normalization determinism across runs (zero gensym drift).
    factor_bundle_2 = work / "factor-bundle-2"
    factor_bundle_2.mkdir()
    run(cli, "forge", "--assume-laws", "--buri-bundle", factor_bundle_2,
        factor_src, "-e", "app-main", "-o", "/dev/null",
        "factor-expr", "factor-comm", "factor-fold", cwd=work)
    if (factor_bundle / "spec.kl").read_bytes() != (factor_bundle_2 / "spec.kl").read_bytes():
        raise SystemExit("spec.kl bytes differed across identical runs (alpha-norm non-determinism)")
    if (factor_bundle / "residual.kl").read_bytes() != (factor_bundle_2 / "residual.kl").read_bytes():
        raise SystemExit("residual.kl bytes differed across identical runs (alpha-norm non-determinism)")
    if (factor_bundle / "cert.kl").read_bytes() != (factor_bundle_2 / "cert.kl").read_bytes():
        raise SystemExit("cert.kl bytes differed across identical runs (alpha-norm non-determinism)")
    for marker in ("(cert-v3", "(datatypes", "(laws", "(law mul-dist ",
                   "(targets", "(target factor-expr", "(target factor-comm",
                   "(target factor-fold", "(hop sc ", "(hop egraph ",
                   "(egraph-rewrites (rw ", "(ac ", "+", "*"):
        if marker not in cert_kl_text:
            raise SystemExit(f"missing {marker!r} in factor cert.kl:\n{cert_kl_text}")

    # Verify --legacy-json opt-in still emits matching certificate.json.
    factor_legacy_bundle = work / "factor-legacy-bundle"
    factor_legacy_bundle.mkdir()
    run(cli, "forge", "--assume-laws", "--buri-bundle", factor_legacy_bundle, "--legacy-json",
        factor_src, "-e", "app-main", "-o", "/dev/null",
        "factor-expr", "factor-comm", "factor-fold", cwd=work)
    _, _, _, cert = check_bundle_digests(factor_legacy_bundle, factor_src, expect_legacy_json=True)
    b_ac = cert.get("b_theory", {}).get("ac", [])
    if "+" not in b_ac or "*" not in b_ac:
        raise SystemExit(f"expected + and * in b_theory.ac, got {b_ac!r}")
    law_names = [law.get("name") for law in cert.get("verified_laws", [])]
    if "mul-dist" not in law_names:
        raise SystemExit(f"expected mul-dist in verified_laws, got {law_names!r}")
    targets = cert.get("targets", [])
    target_map = {t.get("fn"): t for t in targets}
    if set(target_map) != {"factor-expr", "factor-comm", "factor-fold"}:
        raise SystemExit(f"unexpected factor targets: {targets!r}")
    if not all(t.get("changed") for t in targets):
        raise SystemExit(f"expected all factor targets changed: {targets!r}")
    if not target_map["factor-fold"].get("egraph_rewrites"):
        raise SystemExit(f"expected non-empty egraph_rewrites for factor-fold: {target_map['factor-fold']!r}")

    # 9. Buri proof-carrying bundle for packet.shen (handle-frame, callee closure + cert-v3).
    packet_bundle = work / "packet-bundle"
    packet_bundle.mkdir()
    out = run(cli, "forge", "--assume-laws", "--buri-bundle", packet_bundle,
              packet_src, "-e", "app-main", "-o", "/dev/null", "handle-frame", cwd=work)
    if f"[ANVIL] Wrote Buri bundle {packet_bundle}" not in out:
        raise SystemExit(f"missing Buri bundle confirmation for packet.shen:\n{out}")
    pkt_spec_text, pkt_res_text, pkt_cert_kl_text, _ = check_bundle_digests(packet_bundle, packet_src)
    if "(defun rev (" not in pkt_spec_text or "(defun handle-frame (" not in pkt_spec_text:
        raise SystemExit(f"expected rev and handle-frame in packet spec.kl:\n{pkt_spec_text}")
    if pkt_spec_text.index("(defun rev (") >= pkt_spec_text.index("(defun handle-frame ("):
        raise SystemExit(f"expected rev before handle-frame in packet spec.kl:\n{pkt_spec_text}")
    if "(defun handle-frame (" not in pkt_res_text or "(rev " in pkt_res_text:
        raise SystemExit(f"expected rev eliminated in packet residual.kl:\n{pkt_res_text}")
    for marker in ("(cert-v3", "(datatypes", "(laws", "(law rev-append ",
                   "(law rev-involutive ", "(targets", "(target handle-frame", "(hop sc "):
        if marker not in pkt_cert_kl_text:
            raise SystemExit(f"missing {marker!r} in packet cert.kl:\n{pkt_cert_kl_text}")

    # 10. Buri proof-carrying bundle for tree.shen (fast-sum, datatypes + callee closure + cert-v3).
    tree_bundle_src = shutil.copy(ROOT / "examples/tree.shen", work / "tree-bundle.shen")
    tree_bundle = work / "tree-bundle"
    tree_bundle.mkdir()
    out = run(cli, "forge", "--assume-laws", "--buri-bundle", tree_bundle,
              tree_bundle_src, "-e", "app-main", "-o", "/dev/null", "fast-sum", cwd=work)
    if f"[ANVIL] Wrote Buri bundle {tree_bundle}" not in out:
        raise SystemExit(f"missing Buri bundle confirmation for tree.shen:\n{out}")
    tree_spec_text, tree_res_text, tree_cert_kl_text, _ = check_bundle_digests(tree_bundle, tree_bundle_src)
    for callee in ("mirror", "tree-sum"):
        if f"(defun {callee} (" not in tree_spec_text:
            raise SystemExit(f"expected {callee} in tree spec.kl:\n{tree_spec_text}")
        if tree_spec_text.index(f"(defun {callee} (") >= tree_spec_text.index("(defun fast-sum ("):
            raise SystemExit(f"expected {callee} before fast-sum in tree spec.kl:\n{tree_spec_text}")
    if "mirror" in tree_res_text or "(tree-sum " not in tree_res_text:
        raise SystemExit(f"expected mirror eliminated in tree residual.kl:\n{tree_res_text}")
    for marker in ("(cert-v3", "(datatypes", "(datatype tree (leaf int) (node tree tree))",
                   "(laws", "(targets", "(target fast-sum"):
        if marker not in tree_cert_kl_text:
            raise SystemExit(f"missing {marker!r} in tree cert.kl:\n{tree_cert_kl_text}")

    # 11. Buri proof-carrying bundles for futamura.shen (fast-pipeline and run-loop).
    fast_bundle = work / "futamura-fast-bundle"
    fast_bundle.mkdir()
    out = run(cli, "forge", "--buri-bundle", fast_bundle,
              fut_src, "-e", "app-main", "-o", "/dev/null", "fast-pipeline", cwd=work)
    if f"[ANVIL] Wrote Buri bundle {fast_bundle}" not in out:
        raise SystemExit(f"missing Buri bundle confirmation for futamura fast-pipeline:\n{out}")
    fast_spec_text, fast_res_text, _, _ = check_bundle_digests(fast_bundle, fut_src)
    for callee in ("lookup", "scale-add", "run-prog", "fast-pipeline"):
        if f"(defun {callee} (" not in fast_spec_text:
            raise SystemExit(f"expected {callee} in fast-pipeline spec.kl:\n{fast_spec_text}")
    if "run-prog" in fast_res_text or "(defun fast-pipeline (" not in fast_res_text:
        raise SystemExit(f"expected run-prog eliminated in fast-pipeline residual.kl:\n{fast_res_text}")

    fut_bundle = work / "futamura-bundle"
    fut_bundle.mkdir()
    out = run(cli, "forge", "--buri-bundle", fut_bundle,
              fut_src, "-e", "app-main", "-o", "/dev/null", "run-loop", cwd=work)
    if f"[ANVIL] Wrote Buri bundle {fut_bundle}" not in out:
        raise SystemExit(f"missing Buri bundle confirmation for futamura.shen:\n{out}")
    fut_spec_text, fut_res_text, fut_cert_kl_text, _ = check_bundle_digests(fut_bundle, fut_src)
    if "(defun exec-loop (" not in fut_spec_text or "(defun run-loop (" not in fut_spec_text:
        raise SystemExit(f"expected exec-loop and run-loop in futamura spec.kl:\n{fut_spec_text}")
    if fut_spec_text.index("(defun exec-loop (") >= fut_spec_text.index("(defun run-loop ("):
        raise SystemExit(f"expected exec-loop before run-loop in futamura spec.kl:\n{fut_spec_text}")
    if "exec-loop_spec" not in fut_res_text or "(defun run-loop (" not in fut_res_text:
        raise SystemExit(f"unexpected futamura residual.kl:\n{fut_res_text}")
    for marker in ("(cert-v3", "(datatypes", "(laws", "(law scale-zero ",
                   "(targets", "(target run-loop", "(hop sc ", "(sim (exec-loop "):
        if marker not in fut_cert_kl_text:
            raise SystemExit(f"missing {marker!r} in futamura cert.kl:\n{fut_cert_kl_text}")

    # 12. Phase 4: Proof-gated fresh shen-jit-stlib closed-binary emission via tools/forge-verified.sh.
    entry_path = factor_bundle / "entry.kl"
    if not entry_path.is_file():
        raise SystemExit(f"missing entry.kl in {factor_bundle}")
    entry_bytes = entry_path.read_bytes()
    if cert.get("entry_kl_digest") != f"sha256:{hashlib.sha256(entry_bytes).hexdigest()}":
        raise SystemExit(f"entry_kl_digest mismatch: {cert.get('entry_kl_digest')!r}")
    buri_dir = ROOT.parent / "buri"
    if buri_dir.is_dir():
        gated_bundle = work / "gated-factor-bundle"
        gated_bin = work / "gated-factor-app"
        has_hol4 = (buri_dir / ".tools/hol4-k14/bin/Holmake").is_file() or bool(shutil.which("Holmake"))
        factor_env = None if has_hol4 else {**os.environ, "BURI_PROVE": "0"}
        out = run("bash", ROOT / "tools/forge-verified.sh", "--assume-laws",
                  factor_src, "app-main", gated_bin, gated_bundle,
                  "factor-expr", "factor-comm", "factor-fold",
                  cwd=work, timeout=360, env=factor_env)
        if "PASS anvil-check" not in out or "[ANVIL] Emitted verified closed binary:" not in out:
            raise SystemExit(f"unexpected forge-verified.sh output:\n{out}")
        if has_hol4:
            for marker in ("PASS anvil_factor_expr", "PASS anvil_factor_comm",
                           "PASS anvil_factor_fold", "PASS changed residual rejected"):
                if marker not in out:
                    raise SystemExit(f"missing HOL4 proof marker {marker!r} in forge-verified.sh:\n{out}")
        gated_out = run(gated_bin, cwd=work).strip()
        if gated_out != "expr=49 comm=49 fold=45":
            raise SystemExit(f"expected gated-factor-app output 'expr=49 comm=49 fold=45', got {gated_out!r}")

        # Verify Phase 4 proof-gated closed emission on packet.shen (handle-frame).
        gated_packet_bundle = work / "gated-packet-bundle"
        gated_packet_bin = work / "gated-packet-app"
        out = run("bash", ROOT / "tools/forge-verified.sh", "--assume-laws",
                  packet_src, "app-main", gated_packet_bin, gated_packet_bundle,
                  "handle-frame", cwd=work, timeout=240, env=factor_env)
        if "PASS anvil-check" not in out or "[ANVIL] Emitted verified closed binary:" not in out:
            raise SystemExit(f"unexpected forge-verified.sh output for packet.shen:\n{out}")
        if has_hol4:
            for marker in ("PASS anvil_packet_handle_frame", "PASS changed residual rejected"):
                if marker not in out:
                    raise SystemExit(f"missing HOL4 proof marker {marker!r} in packet forge-verified.sh:\n{out}")
        gated_packet_out = run(gated_packet_bin, cwd=work).strip()
        if gated_packet_out != "42":
            raise SystemExit(f"expected gated-packet-app output '42', got {gated_packet_out!r}")

        # Verify Phase 4 proof-gated closed emission on tree.shen (fast-sum).
        gated_tree_bundle = work / "gated-tree-bundle"
        gated_tree_bin = work / "gated-tree-app"
        out = run("bash", ROOT / "tools/forge-verified.sh", "--assume-laws",
                  tree_bundle_src, "app-main", gated_tree_bin, gated_tree_bundle,
                  "fast-sum", cwd=work, timeout=600, env=factor_env)
        if "PASS anvil-check" not in out or "[ANVIL] Emitted verified closed binary:" not in out:
            raise SystemExit(f"unexpected forge-verified.sh output for tree.shen:\n{out}")
        if has_hol4:
            for marker in ("PASS anvil_tree_fast_sum", "PASS changed residual rejected (fast-sum)"):
                if marker not in out:
                    raise SystemExit(f"missing HOL4 proof marker {marker!r} in tree forge-verified.sh:\n{out}")
        gated_tree_out = run(gated_tree_bin, cwd=work).strip()
        if gated_tree_out != "15":
            raise SystemExit(f"expected gated-tree-app output '15', got {gated_tree_out!r}")

        # Verify Phase 4 proof-gated closed emission on futamura.shen (fast-pipeline, run-loop).
        gated_fut_bundle = work / "gated-fut-bundle"
        gated_fut_bin = work / "gated-fut-app"
        out = run("bash", ROOT / "tools/forge-verified.sh",
                  fut_src, "app-main", gated_fut_bin, gated_fut_bundle,
                  "fast-pipeline", "run-loop", cwd=work, timeout=300, env=factor_env)
        if "PASS anvil-check" not in out or "[ANVIL] Emitted verified closed binary:" not in out:
            raise SystemExit(f"unexpected forge-verified.sh output for futamura.shen:\n{out}")
        if has_hol4:
            for marker in ("PASS anvil_futamura_fast_pipeline",
                           "PASS anvil_futamura_run_loop",
                           "PASS changed residual rejected (fast-pipeline)",
                           "PASS changed residual rejected (run-loop)"):
                if marker not in out:
                    raise SystemExit(f"missing HOL4 proof marker {marker!r} in futamura forge-verified.sh:\n{out}")
        gated_fut_out = run(gated_fut_bin, cwd=work).strip()
        if gated_fut_out != "pipeline=42 loop=24":
            raise SystemExit(f"expected gated-fut-app output 'pipeline=42 loop=24', got {gated_fut_out!r}")

        # 13. Phase 6: 1-to-many candidate frontier registry (valid + baseline + falsified candidate).
        bad_cand = work / "bad-factor.kl"
        bad_cand.write_text(
            "(defun factor-expr (A B C) 0)\n"
            "(defun factor-comm (A B C) 0)\n"
            "(defun factor-fold (X) 0)\n"
        )
        frontier_store = work / "frontier-store"
        out = run("python3", "-B", ROOT / "tools/frontier.py", "--assume-laws",
                  factor_src, "-e", "app-main", "--store", frontier_store,
                  "--candidate", f"broken-zero={bad_cand}", "--rounds", "2",
                  "factor-expr", "factor-comm", "factor-fold", cwd=work)
        if "[ANVIL] Wrote frontier registry " not in out:
            raise SystemExit(f"unexpected frontier.py output:\n{out}")
        reg_files = list(frontier_store.glob("*/registry.json"))
        if len(reg_files) != 1:
            raise SystemExit(f"expected 1 registry.json in {frontier_store}, found {reg_files}")
        reg = json.loads(reg_files[0].read_text())
        by_id = {c["id"]: c for c in reg["candidates"]}
        if by_id["anvil-forged"]["state"] != "proof_pending" or not by_id["anvil-forged"]["profile"]:
            raise SystemExit(f"expected anvil-forged proof_pending with profile: {by_id['anvil-forged']}")
        if not by_id["anvil-forged"]["profile"].get("jit_stats"):
            raise SystemExit(f"expected non-empty jit_stats in profile: {by_id['anvil-forged']['profile']}")
        if by_id["spec-baseline"]["state"] != "proof_pending":
            raise SystemExit(f"expected spec-baseline proof_pending: {by_id['spec-baseline']}")
        if by_id["broken-zero"]["state"] != "falsified":
            raise SystemExit(f"expected broken-zero falsified: {by_id['broken-zero']}")
        if "broken-zero" in reg["pareto_frontier"] or not reg["pareto_frontier"]:
            raise SystemExit(f"unexpected pareto_frontier: {reg['pareto_frontier']}")
        if "proven_frontier" not in reg or "candidate_frontier" not in reg:
            raise SystemExit(f"missing proven_frontier/candidate_frontier in registry: {reg}")
        # Re-run frontier.py on the same store to confirm deterministic spec_key cache hit (still 1 registry.json).
        run("python3", "-B", ROOT / "tools/frontier.py", "--assume-laws",
            factor_src, "-e", "app-main", "--store", frontier_store,
            "--rounds", "2", "factor-expr", "factor-comm", "factor-fold", cwd=work)
        reg_files_after = list(frontier_store.glob("*/registry.json"))
        if len(reg_files_after) != 1:
            raise SystemExit(f"expected deterministic cache hit (1 registry.json), found {reg_files_after}")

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

print("ANVIL KBC, prop shrinking, egraph extraction, proof planning, and closed binaries passed")
