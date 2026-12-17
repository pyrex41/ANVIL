"""Bounded THORN property runs for shared Unix builds."""
from pathlib import Path
import subprocess
import sys
import tempfile

from independent import REPO


def run(*args, expected=0):
    cmd = [sys.executable, "-B", REPO / "tests/bench/thorn_generate.py", *sys.argv[1:], *args]
    result = subprocess.run(cmd, cwd=REPO, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=180)
    if result.returncode != expected:
        raise SystemExit(f"{cmd} exited {result.returncode}\n{result.stdout}")
    return result.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        # Even an unrelated prior run can have these filenames.
        (root / "work").mkdir()
        sentinels = [root / "p1.shen", root / "work/proof-original"]
        for path in sentinels:
            path.write_text("keep")
        error = run("--keep", root, "--trials", "1", expected=2)
        if "--keep requires" not in error or any(p.read_text() != "keep" for p in sentinels):
            raise SystemExit("generator reused an existing output directory")

        for name, flags in [("default", []), ("memory", ["--memory"]), ("graph", ["--graph"])]:
            out = root / name
            report = run("--keep", out, "--seed", "1", "--trials", "24", *flags)
            print(report.split("; problems in ")[0], flush=True)
            stats = (out / "stats.txt").read_text()
            if "hits=yes" not in stats:
                raise SystemExit(f"{name} missed the cache")
            if name == "memory" and "exhausted=1" not in stats:
                raise SystemExit("no Prolog exhaustion in the memory run")

        # Body-only and discarded predicates have no callable clauses.
        # All four modes must report the same error, even on replay.
        for case in ("body-only", "discarded"):
            out = root / case
            run("--replay", REPO / "tests" / f"{case}.shen", "--keep", out)
            if "undefined=1" not in (out / "stats.txt").read_text():
                raise SystemExit(f"{case} did not exercise an undefined predicate")

        # Replay a passing example, then make every prover agree on a wrong
        # expectation. Agreement alone must not satisfy the graph property.
        example = root / "graph/p1.shen"
        run("--replay", example, "--keep", root / "replay")
        missing = root / "missing.shen"
        missing.write_text('(kb-> [[[p a] => [p a]]])\n(if (= (<-kb [[p a] => [p a]]) true) ok fail)\n')
        error = run("--replay", missing, "--keep", root / "missing", expected=1)
        if "fn: p is undefined" not in error:
            raise SystemExit(f"graph replay accepted a missing predicate: {error}")
        wrong = root / "wrong.shen"
        wrong.write_text(example.read_text().replace(" true)", " false)", 1))
        error = run("--replay", wrong, "--keep", root / "negative", expected=1)
        if "wrong reachability" not in error:
            raise SystemExit(f"wrong verdict was not diagnosed: {error}")


if __name__ == "__main__":
    main()
