"""Test the installed command away from its sources and dependency tree."""
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def run(*cmd, success=True):
    result = subprocess.run(cmd, cwd=work, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=30)
    if (result.returncode == 0) != success:
        raise SystemExit(f"{cmd} exited {result.returncode}: {result.stdout}")
    return result.stdout


def verify(output):
    if "118 inferences," not in output or "true" not in output.splitlines():
        raise SystemExit(f"unexpected verdict: {output}")
    proof = (work / "prf.txt").read_bytes()
    (work / "prf.txt").unlink()
    if not proof:
        raise SystemExit("expected a proof")
    return proof


with tempfile.TemporaryDirectory(prefix="thorn cli ") as tmp:
    work = Path(tmp)
    cli = shutil.copy(ROOT / "build/shen-thorn", work)
    problem = work / "chain example.shen"
    shutil.copy(ROOT / "examples/chain.shen", problem)
    original = problem.read_bytes()
    run(cli, "--help")
    run(cli, "compile", problem, success=False)
    run(cli, "compile", problem, "-o", problem, success=False)
    if problem.read_bytes() != original:
        raise SystemExit("overwrote the input")
    expected = verify(run(cli, "prove", problem))
    if verify(run(cli, "prove", "--cache", problem)) != expected:
        raise SystemExit("cache changed the proof")
    programs = []
    for closed in ([], ["--closed"]):
        for cache in ([], ["--cache"]):
            program = work / f"solve {len(programs)}"
            run(cli, "compile", *closed, *cache, problem.name, "-o", program.name)
            if (work / "prf.txt").exists():
                raise SystemExit("compiler ran the query")
            run(cli, "compile", problem, "-o", program, success=False)
            programs.append(program)
    problem.unlink()
    Path(cli).unlink()
    for program in programs:
        if verify(run(program)) != expected:
            raise SystemExit(f"proof changed for {program}")

print("Standalone CLI, deferred queries and all four compiled modes passed")
