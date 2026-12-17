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


def verify(output, count=118):
    if f"{count} inferences," not in output or "true" not in output.splitlines():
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
    problems = ROOT / ".deps/kernel/lib/thorn/Problems"
    schubert = problems / "schubert.shen"
    source = schubert.read_text()
    trace = verify(run(cli, "prove", schubert), 5088693)
    if b"((animal X) <-- (fox X))" not in trace:
        raise SystemExit("missing fox rule in Steamroller proof")
    shallow = work / "shallow.shen"
    shallow.write_text(source.replace("(thorn.defaults)", "(thorn.defaults) (thorn.depth 3)"))
    out = run(cli, "prove", shallow)
    if ("42073 inferences," not in out or "is unproved" not in out
            or "false" not in out.splitlines() or (work / "prf.txt").read_bytes()):
        raise SystemExit(f"unexpected depth-three search: {out}")
    steamroller = work / "steamroller"
    run(cli, "compile", "--closed", schubert, "-o", steamroller)
    if verify(run(steamroller), 5088693) != trace:
        raise SystemExit("closed program changed the Steamroller proof")

    first = work / "first.shen"
    first.write_text("".join((problems / "pelletier.shen").read_text().splitlines(True)[:4]))
    verify(run(cli, "prove", first), 416)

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
