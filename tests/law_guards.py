#!/usr/bin/env python3
"""forge uses a law only behind a check of the inputs: compare specialised code with the original."""
import os
import random
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ANVIL = os.environ.get("ANVIL_BIN", str(ROOT / "build/anvil"))
NUMBERS = ["0", "1", "-1", "7", "-0.0", "0.5", "0.1", "-2.7", "3.0", "1e15", "1e200", "-1e200", "1e-200",
           "a", '"s"', "[]", "[1]", "true"]
for k in range(13, 54):
    NUMBERS += [str(s * 2**k + d) for s in (1, -1) for d in (-1, 0, 1)]
LISTS = ["[]", "[1]", "[1 2 3]", "[a [b c] d]", "[[] []]", "[0.1 | []]", "[[1 | 2] 3]", "[1 | 2]", "[1 2 | x]", "5"]

LAWS = """(anvil.declare [ac + *])
(defverified rev
  [] -> []
  [X | Xs] -> (append (rev Xs) [X]))
(anvil.verify-law rev-append
  [all xs [all ys [[rev [append xs ys]] = [append [rev ys] [rev xs]]]]] [])
(anvil.verify-law rev-involutive [all xs [[rev [rev xs]] = xs]] [])
"""


def expression(rng, depth):
    if depth == 0 or rng.random() < 0.1:
        return rng.choice(["X", "X", "Y", str(rng.randint(-9, 9))])
    return f"({rng.choice('++-*')} {expression(rng, depth - 1)} {expression(rng, depth - 1)})"


def program(seed):
    rng = random.Random(seed)
    fns, calls = [], []
    for i in range(40):
        body = expression(rng, rng.choice([3, 4, 5]))
        if i % 4 == 0:  # steps named one by one, as a specialised interpreter leaves them
            steps = [f"(let Z{j + 1} ({rng.choice('++-*')} Z{j} {rng.randint(1, 9)})" for j in range(18)]
            body = f"(let Z0 (+ X Y) {' '.join(steps)} Z18{')' * 19}"
        fns.append(f"(define num{i} X Y -> {body})")
        pairs = [(x, rng.choice(NUMBERS)) for x in NUMBERS] + [(rng.choice(NUMBERS), y) for y in NUMBERS]
        calls += [f"(show (freeze (num{i} {x} {y})))" for x, y in rng.sample(pairs, 25)]
    fns += ["(define back Xs -> (rev (rev Xs)))",
            "(define first Xs -> (let Ys (rev (rev Xs)) (if (= Ys Xs) (hd Ys) (error \"differ\"))))",
            "(define both Xs Ys -> [(hd (rev (rev Xs))) | (rev (rev Ys))])",
            "(define added Xs -> (append Xs []))",
            "(define maybe B Xs -> (if B (hd (rev (rev Xs))) 0))",
            "(define inner Xs -> (let Xs (tl Xs) (rev (rev Xs))))"]
    for x in LISTS:
        calls += [f"(show (freeze ({f} {x})))" for f in ("back", "first", "added", "maybe true", "maybe false", "inner")]
        calls += [f"(show (freeze (both {x} {y})))" for y in LISTS]
    groups = [calls[i:i + 20] for i in range(0, len(calls), 20)]
    return (LAWS + "\n".join(fns)
            + '\n(define show F -> (output "~S~%" (trap-error (thaw F) (/. E (error-to-string E)))))\n'
            + "\n".join(f"(define run{i} -> [{' '.join(g)}])" for i, g in enumerate(groups))
            + f"\n(define app-main -> [{' '.join(f'(run{i})' for i in range(len(groups)))}])\n")


def forge(source, out, *args, fns=()):
    done = subprocess.run([ANVIL, "forge", "--closed", "--no-proofs", *args, str(source), "-e", "app-main",
                           "-o", str(out), *fns], capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=300)
    if done.returncode:
        sys.exit(f"forge failed:\n{done.stdout}{done.stderr}")
    return done.stdout


def run(binary):
    return subprocess.run([str(binary)], capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=300).stdout.splitlines()


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        source = tmp / "laws.shen"
        checked = total = 0
        for seed in range(4):
            source.write_text(program(seed))
            forge(source, tmp / f"plain{seed}", fns=["show"])  # nothing else is specialised
            log = forge(source, tmp / f"fast{seed}")
            plain, fast = run(tmp / f"plain{seed}"), run(tmp / f"fast{seed}")
            bad = [(n, a, b) for n, (a, b) in enumerate(zip(plain, fast)) if a != b]
            if bad or len(plain) != len(fast) or len(plain) < 1000:
                sys.exit(f"seed {seed}: {len(bad)} of {len(plain)}/{len(fast)} answers differ, e.g. {bad[:3]}")
            names = [l.split()[1].rstrip(":") for l in log.splitlines() if "uses a law after checking" in l]
            if not {"back", "first", "both", "added"} <= set(names):
                sys.exit(f"list laws not used where they should be: {names}")
            if {"maybe", "inner"} & set(names):
                sys.exit(f"list laws used where the check does not pay or is not known: {names}")
            checked += sum(n.startswith("num") for n in names)
            total += len(plain)
        if checked < 20:
            sys.exit(f"only {checked} arithmetic functions used a law")

        # Equal numbers may be a whole number and a decimal, and then only one overflows.
        # A constant that overflows is left for the program to fail on.
        source.write_text("""(define squared X Y -> (if (= X Y) (* X X) no))
(define known X -> (if (= X 3037000500) (* X X) no))
(define constant -> (squared 3037000500 3037000500))
(define decimal -> (- (+ 3037000500 0.5) 0.5))
(define show F -> (output "~S~%" (trap-error (thaw F) (/. E (error-to-string E)))))
(define app-main -> [(show (freeze (squared 3037000500 (decimal)))) (show (freeze (squared (decimal) 3037000500)))
                     (show (freeze (known (decimal)))) (show (freeze (constant)))])
(anvil.allow-unfold [squared])
""")
        forge(source, tmp / "plain", fns=["show"])
        forge(source, tmp / "fast")
        if run(tmp / "plain") != run(tmp / "fast") or len(run(tmp / "plain")) != 4:
            sys.exit(f"equal numbers were mixed up: {run(tmp / 'plain')} and {run(tmp / 'fast')}")

        # The flag uses laws with no check, says so, and gives the other answer.
        source.write_text((ROOT / "examples/factor.shen").read_text().split("(define app-main")[0]
                          + '(define app-main -> (output "~S~%" (factor-expr 0.1 0.2 0.3)))\n')
        kept = forge(source, tmp / "kept", fns=["factor-expr"])
        if "checking the inputs would cost more" not in kept or run(tmp / "kept") != ["0.05000000000000001"]:
            sys.exit(f"factor-expr was not left alone:\n{kept}")
        assumed = forge(source, tmp / "assumed", "--assume-laws", fns=["factor-expr"])
        if "uses laws with no check" not in assumed or run(tmp / "assumed") == ["0.05000000000000001"]:
            sys.exit(f"--assume-laws did not use the law:\n{assumed}")
    print(f"law guards: {total} answers the same as the original, {checked} arithmetic functions rewritten behind a check")


if __name__ == "__main__":
    main()
