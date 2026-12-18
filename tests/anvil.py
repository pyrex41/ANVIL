"""End-to-end tests for ANVIL: KBC equational solving, prop shrinking, and Futamura forging."""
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

    # 8. Automated e-graph congruence + case-splitting planner with DAG pruning (auto-geo169.shen).
    out = run(cli, "prove", ROOT / "examples/auto-geo169.shen", cwd=work)
    if ("Wrote auto-geo169-proof.txt" not in out or "equality = true" in out
            or "needed for proof DAG." not in out):
        raise SystemExit(f"unexpected auto-geo169 output:\n{out}")
    dag_line = next(l for l in out.splitlines() if "needed for proof DAG." in l)
    parts = dag_line.replace(";", "").split()
    explored, needed = int(parts[2]), int(parts[4])
    if not (explored > needed > 0):
        raise SystemExit(f"expected backward DAG pruning (explored > needed > 0), got: {dag_line}")
    auto_prf = (work / "auto-geo169-proof.txt").read_text()
    for marker in ("Automated ANVIL E-Graph + Case-Split Planner -> THORN Verifier",
                   "Incidence consequence ",
                   "Two common points force point coincidence or line coincidence.",
                   "Close both alternatives of this geometric case."):
        if marker not in auto_prf:
            raise SystemExit(f"missing {marker!r} in auto-geo169-proof.txt")

    # Remove compiler and sources to confirm all forged binaries are truly standalone closed executables.
    cli.unlink()
    packet_src.unlink()
    fut_src.unlink()
    factor_src.unlink()

    pkt_out = run(packet_bin, cwd=work).strip()
    if pkt_out != "42":
        raise SystemExit(f"expected packet-app output '42', got {pkt_out!r}")
    fut_out = run(fut_bin, cwd=work).strip()
    if fut_out != "pipeline=42 loop=24":
        raise SystemExit(f"expected futamura-app output 'pipeline=42 loop=24', got {fut_out!r}")
    fac_out = run(factor_bin, cwd=work).strip()
    if fac_out != "expr=49 comm=49 fold=45":
        raise SystemExit(f"expected factor-app output 'expr=49 comm=49 fold=45', got {fac_out!r}")

print("ANVIL KBC, prop shrinking, egraph extraction, proof planning, and closed binaries passed")
