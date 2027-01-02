# Using ANVIL

Run these examples from the [checkout](../README.md#try-it) with `build` (or
`./result/bin` after `nix build`) on your PATH, or run inside `nix develop`.

## Nix flake outputs

`flake.nix` pins Shen/JIT v0.23 (`packages.<system>.shen-jit`), ShenOSKernel
43.9 (`packages.<system>.shen-kernel`), and the ANVIL executable
(`packages.<system>.anvil` / `default`) for `aarch64-darwin`, `x86_64-linux`,
and `aarch64-linux`:

```sh
nix build                     # produces ./result/bin/anvil and licenses
nix run . -- --help           # invokes ANVIL directly
nix flake check               # runs build, test-anvil, test-cli, and test-differential-smoke
nix develop                   # enters dev shell with make, python3, CC, JIT_DIR, KERNEL_DIR
```

Outside Nix, `make` falls back to `tools/deps.sh` to fetch and SHA-256 verify
the same pinned release archives into `.deps/`.

## Commands

```text
anvil prove [--cache] FILE
anvil compile [--closed] [--cache] FILE -o EXECUTABLE
anvil solve [--cache] FILE
anvil verify [--manifest FILE] [--profile] FILE | --check-manifest FILE
anvil forge [--closed] [--print-kl] [--profile] [--manifest FILE] [--buri-bundle DIR] [--no-proofs | --require-proofs] [--proof-seconds N] [--assume-laws] FILE -e ENTRY -o EXECUTABLE [FN ...]
```

`prove` and `compile` preserve stock THORN inference counts and proof traces.
`solve` enables ANVIL’s Maude-style `(B, E, R)` KBO normalizer and bounded
Knuth-Bendix completion ahead of THORN search (unlocking equational problems
such as `groups.shen`), and with `--cache` normalizes predicate arguments before
failure-cache lookup on mixed equational + relational problems.
`verify` runs `defdata`/`defdata-mutual` datatype registration, `defverified`
exhaustiveness and rule extraction, `-m prop` counterexample fuzzing, and
build-time equational, guarded, native `egraph`, inductive/mutual-inductive, and
THORN verification (`anvil.verify-law`, `anvil.verify-mutual-laws`). Pass
`--manifest FILE` to emit a JSON witness with source content digest and version
metadata, or `anvil verify --check-manifest FILE` to re-check source integrity
and re-verify the recorded source.
`forge` runs verification at build time, supercompiles the listed functions
(`FN ...`, or auto-discovered reachable user `defun`s in bottom-up call-graph
order when omitted) using proved laws, bidirectional `egraph` saturation with
cost-guided KLambda extraction, and 1st Futamura unfolding/folding, and saves
a standalone native executable starting at `ENTRY` (`--closed` tree-shakes
THORN and verification scaffolding out of the binary; `--print-kl` prints each
specialized function’s residual KLambda; `--profile` logs per-phase timings).
`forge` also tries to prove that each function it changed gives the same results
and effects as before, and reports which it could not. `--require-proofs` saves
nothing unless all are proved. See [forge-proofs.md](forge-proofs.md).
A law that is true only of some inputs is used behind a check of them, with the
original code as the fallback. `--assume-laws` leaves out the check. See
[laws.md](laws.md).

Only use trusted files. Both commands run Shen code. In particular,
`compile` runs the setup in your file, including `kb->`. It saves the
questions for later, along with any code that constructs them.

For compilation, put one or more `(<-kb Goal)` forms at the end of an
untyped Shen file, each at the top level. Choose a fresh output name.
Use `--closed` for a smaller executable when the database is fixed.
Omit it if there’s no database or if the program needs to evaluate
code or choose arbitrary functions by name at run time.

`--cache` lets the prover remember failed searches within a query.
A goal that fails at one depth may succeed when THORN tries again
with more room. The cache therefore records the remaining depth.
Building those keys takes time, so caching is off by default.

A successful exit means the command ran. Check the verdict and any
diagnostics. THORN can print an error and return `false`. This experimental
build assumes one database, standard THORN helpers, no nested searches
and sufficient Prolog memory. It raises the default timeout from 5 to
1,000,000 seconds for repeatable tests. Use stock THORN if deadlines matter.

## E-graph algebraic factoring (`examples/factor.shen`)

Verified equations (such as distributivity) and declared AC/comm/assoc
operators are registered bidirectionally in Shen/JIT’s native `egraph` module
without KBO looping. During `forge`, pure KLambda subexpressions are saturated
and extracted under a cost model (`anvil.kl-cost`) that penalizes allocations,
function calls, and multiplications:

```sh
anvil forge --closed --print-kl --assume-laws examples/factor.shen -e app-main -o factor-app factor-expr factor-comm factor-fold
./factor-app
```

`factor-expr` (`(+ (* A B) (* A C))`) and `factor-comm` (`(+ (* B A) (* C A))`)
extract to a single multiplication and addition, while `factor-fold`
(`(+ (* X 2) (* X 3))`) factors and constant-folds to `(* 5 X)`. Without `--assume-laws` these three are
left as they are: a check that the inputs are whole numbers would cost more than
the law saves (see [laws.md](laws.md)).

## Multi-step proof plans, Peano induction & automated case-splitting

`tools/anvil-plan.shen` and `tools/anvil-planner.shen` are built into `anvil`
for multi-stage THORN developments that chain proved lemmas into the running
database and collect cumulative `prf.txt` transcripts:

- **`plan.begin`, `plan.lemma`, `plan.induct-nat`, `plan.save-transcript`**:
  Drive incremental proofs and Peano induction while resetting
  `anvil.memo.loaded` between `kb->` reloads. When `plan.begin` is called with
  `Rewrite? = false`, formulas using `=` are desugared to `thorn.eq` before
  `kb->`/`<-kb` so general rewriting (`rewriteA+B`) stays disabled while
  `prf.txt` still prints `(X = Y)`.
- **`anvil.auto-prove-cases`**: Uses native `egraph` congruence closure and
  bounded disjunctive case-splitting to discover 1-hop symmetry, transitivity,
  congruence, and line-uniqueness lemmas, prunes unused branches via backward
  DAG reachability, and certifies every surviving lemma with `plan.lemma`.

```sh
anvil prove examples/add-assoc.shen       # writes add-associative-proof.txt
anvil prove examples/geo169-slice.shen    # writes geo169-slice-proof.txt
anvil prove examples/auto-geo169.shen     # writes auto-geo169-proof.txt
```

## Proof-gated closed binaries (`tools/forge-verified.sh`)

To keep ANVIL outside the trusted computing base, emit a bundle with
`--buri-bundle DIR` (directory must already exist) containing alpha-normalized
`spec.kl`, `residual.kl`, `entry.kl`, `cert.kl`, and `certificate.json`.
`tools/forge-verified.sh` wraps the whole gate:

```sh
tools/forge-verified.sh --assume-laws examples/factor.shen app-main build/factor-app build/factor-bundle \
  factor-expr factor-comm factor-fold
```

It emits the bundle without building a binary, runs Búri’s `make anvil-check`
and `make anvil-prove` (`BURI_PROVE=1` by default; set `BURI_PROVE=0` to skip
HOL4), and then launches a fresh `shen-jit-stlib` process loading only
`residual.kl` and `entry.kl` to call `shen-jit.save-closed`.

## Candidate frontier and `prop` shrinking (`tools/frontier.py`)

Instead of keeping only one `residual.kl`, `tools/frontier.py` manages a
content-addressed registry of candidate implementations for the same `spec.kl`:

```sh
python3 -B tools/frontier.py --assume-laws examples/factor.shen -e app-main \
  --store build/frontier --rounds 3 factor-expr factor-comm factor-fold
```

For each candidate (plus optional `--candidate NAME=PATH` extras and extracted
`variant-*.kl` profiles), it:

1. Deduplicates byte-identical `residual.kl` digests (`dedup_of`), skipping
   redundant checks, builds, benchmarks, and HOL4 runs.
2. Runs Búri’s `anvil-check` pre-proof integrity and KLambda allowlist gate.
3. Fast-filters candidates using Shen/JIT’s `lib/prop.shen` (`--prop-trials N`,
   default `50`; `0` disables), saving shrunk counterexamples on mismatch and
   skipping HOL4 for falsified candidates. Two-pass checking catches spurious
   `"integer overflow"` failures on bounded inputs (`[-10000, 10000]`) and falls
   back cleanly for ADT/list targets that throw on plain integers.
4. Builds and benchmarks closed binaries (`SHEN_JIT_STATS=1`), optionally runs
   `anvil-prove` (`--prove`), and updates the Pareto frontier in `registry.json`
   (excluding falsified candidates).

## Pure-Shen HOL kernel (`make test-hol`)

Run `nix develop --command make test-hol` to execute the 78 soundness and
regression checks for the standalone LCF kernel prototype in
`tools/hol-*.shen`. See [hol-kernel.md](hol-kernel.md) for its structure and
remaining axioms.

## Reading the proof

After running `anvil prove .deps/kernel/lib/thorn/Problems/schubert.shen`,
look for this line in `prf.txt`.

```text
||> ((animal X) <-- (fox X))
```

Read it from left to right as “X is an animal if X is a fox.”
The next question, marked `?`, asks whether a particular individual
is a fox. THORN gives that individual a name such as `c7170` because
the source says only that a fox exists.

Try the same problem with a depth limit of three.

```sh
problems=.deps/kernel/lib/thorn/Problems
sed 's/(thorn.defaults)/(thorn.defaults) (thorn.depth 3)/' "$problems/schubert.shen" > shallow.shen
anvil prove shallow.shen
```

THORN reports `is unproved` and prints `false` after 42,073 inferences.
The search stopped before it could find the proof.

## A shorter proof

The first problem in Shen’s `pelletier.shen` asks whether an implication
is equivalent to its contrapositive. If p implies q, does “not q” imply
“not p”, and vice versa?

```sh
head -n 4 .deps/kernel/lib/thorn/Problems/pelletier.shen > first.shen
anvil prove first.shen
```

You should see `true` after 416 inferences. Running just the first
query leaves its proof in `prf.txt` for you to read.

## When to compile

While you’re editing the rules, stick with `prove`. Compilation starts
to pay when you run the same problem several times. For instance,
Schubert’s Steamroller took 80 ms of CPU time from source on an Apple M5.
A closed build cost 50 ms, followed by 41 ms for the first run and
about 40 ms per run thereafter. In that test the second run paid for
the build. The [measurements](measurements.md) include all eight
problems, executable sizes and instructions for repeating the experiment.

## Checking the compiler

THORN already compiles rules into Prolog predicates. `anvil`
specializes some of that code. For example, it can skip building a call
that would immediately exceed the depth limit, while still counting
the inferences THORN would have made.

`make test` compares answers, inference counts and individual proofs
with stock THORN. It also generates small railway networks and checks
the answers independently by following the tracks **forward** from
the starting station. The tests need Python 3.9+ and a C compiler (for
`build/shen-process.so` in `test-properties`, which runs in `make test` and
GitHub Actions CI while `nix flake check` stays `stdenvNoCC` and runs a bounded
`test-differential-smoke` check).

The [design notes](design.md) explain when the compiler can take
these shortcuts. We haven’t proved that they preserve THORN’s behaviour
in every case. If you find a discrepancy, please include the smallest problem
you can reproduce, the command and the output.


## Master Plan CLI Additions (`cert-v3`, Shen/0, `--hol-check`, `evolve.py`)

```sh
# Emit cert-v3 pure S-expression bundle (no certificate.json unless --legacy-json is passed)
./build/anvil forge --assume-laws --buri-bundle DIR examples/factor.shen -e app-main -o /dev/null factor-expr factor-comm factor-fold
./build/anvil forge --assume-laws --buri-bundle DIR --legacy-json examples/factor.shen -e app-main -o /dev/null factor-expr factor-comm factor-fold

# In-process LCF HOL kernel check (axioms=[select infinity])
./build/anvil verify --hol-check examples/factor.shen

# Lower first-order scalar KLambda (1..6 i64 params, checked arithmetic) directly to .shen0
./build/anvil forge --emit-shen0 OUT.shen0 --buri-bundle DIR FILE -e ENTRY -o /dev/null [FN ...]
./build/anvil lower-shen0 IN.kl OUT.shen0 macos [FN ...]

# Zero-VM, zero-GC native ARM64 .dylib/.so + .h + .code.sha256 (gated by AnvilBinaryVerify when BURI_PROVE=1)
bash tools/forge-verified.sh --assume-laws --shen0-lib examples/factor.shen app-main OUT.dylib BUNDLE_DIR factor-expr factor-comm factor-fold

# Evolutionary superoptimizer with persistent counterexamples.json replay and Pareto selection
python3 tools/evolve.py residual.kl --bank counterexamples.json [--proposer-cmd CMD] [--out report.json]

# Additional verification suites
nix develop --command python3 -B tests/forge_shen0.py
nix develop --command python3 -B tests/domains.py
nix develop --command python3 -B tests/evolve_test.py
```
