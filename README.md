# ANVIL

An equational prover, build-time verifier, and KLambda supercompiler for [Shen](https://shenlanguage.org), built on [THORN](https://github.com/Shen-Language/shen-sources) and [Shen/JIT v0.23](https://github.com/tizoc/shen-jit).

ANVIL keeps full compatibility with stock THORN (`prove`, `compile`) and adds:

- **Equational completion** (`solve`) — AC/associative/commutative rewriting and bounded Knuth-Bendix completion for theories such as Shen’s `groups.shen`.
- **Build-time verification and supercompilation** (`verify`, `forge`) — `defdata`/`defverified` checks, `prop` counterexample shrinking, native `egraph` rewriting, and 1st Futamura specialization into standalone closed executables.
- **Proof-carrying bundles** (`--buri-bundle`, `tools/forge-verified.sh`) — emits raw KLambda (`spec.kl`, `residual.kl`, `entry.kl`, `cert.kl`) so [Búri](https://github.com/pyrex41/buri) can prove equivalence in HOL4 K14 before a fresh Shen/JIT process emits the closed binary.
- **Candidate frontier** (`tools/frontier.py`) — filters variants with `lib/prop.shen` shrinking, deduplicates identical KLambda digests, benchmarks closed binaries, and tracks the Pareto frontier.
- **Pure-Shen HOL kernel** (`make test-hol`) — a standalone, closure-sealed LCF kernel prototype with derived classical logic, conservative `int`/`rat`/`real`/`complex`, and kernel-checked e-graph, THORN, and linear arithmetic replay.

## Quick start

### With Nix (recommended)

[flake.nix](flake.nix) pins Shen/JIT v0.23 and ShenOSKernel 43.9 for macOS (arm64) and Linux (`x86_64`, `arm64`):

```sh
nix run github:pyrex41/ANVIL -- --help

git clone https://github.com/pyrex41/ANVIL.git
cd ANVIL
nix build          # builds ./result/bin/anvil
nix flake check    # runs build, test-anvil, test-cli, and smoke differential checks
nix develop        # shell with make, python3, and .deps/ linked to the Nix store
```

### Without Nix

You need Git, Make, curl, tar, and `sha256sum` or `shasum`:

```sh
git clone https://github.com/pyrex41/ANVIL.git
cd ANVIL
make
export PATH="$PWD/build:$PATH"
```

`make` downloads and SHA-256 verifies Shen/JIT v0.23 and ShenOSKernel 43.9 via [tools/deps.sh](tools/deps.sh).

## What it does

### 1. Forge a verified closed binary

```sh
anvil forge --closed --print-kl examples/packet.shen -e app-main -o packet-app handle-frame
./packet-app

anvil forge --closed --print-kl --assume-laws examples/factor.shen -e app-main -o factor-app factor-expr factor-comm factor-fold
anvil forge --closed --print-kl --assume-laws examples/tree.shen -e app-main -o tree-app fast-sum
anvil forge --closed --print-kl examples/futamura.shen -e app-main -o futamura-app fast-pipeline run-loop
```

In `packet.shen`, ANVIL proves `rev-involutive` by structural induction, and emits code that returns `(hd Frame)` when the frame is a proper list and runs the original otherwise. Laws are used only behind such a check, where it pays for itself. `--assume-laws` leaves the checks out, so other inputs (decimals, improper lists) can give different results. See [docs/laws.md](docs/laws.md).

### 2. Gate closed-binary emission on HOL4 K14 (via Búri)

With a sibling checkout at `../buri` and its locked HOL4 K14 toolchain installed:

```sh
tools/forge-verified.sh --assume-laws examples/factor.shen app-main build/factor-app build/factor-bundle \
  factor-expr factor-comm factor-fold
```

ANVIL is treated as untrusted: Búri checks SHA-256 digests and the KLambda allowlist, proves `spec.kl ≡ residual.kl` in HOL4 K14, and only then runs a fresh `shen-jit-stlib` process to emit the closed binary.

### 3. Screen candidate variants with `prop` shrinking

```sh
python3 -B tools/frontier.py --assume-laws examples/factor.shen -e app-main \
  --store build/frontier --rounds 3 factor-expr factor-comm factor-fold
```

Candidates are fast-filtered by Shen/JIT’s `lib/prop.shen` (saving shrunk counterexamples and skipping HOL4 on broken candidates), deduplicated by `residual_kl_digest`, benchmarked, and recorded in a persistent `registry.json` Pareto frontier.

### 4. Solve equational theories and run proof plans

```sh
problems=.deps/kernel/lib/thorn/Problems
anvil solve "$problems/groups.shen"       # proves both theorems stock THORN leaves open
anvil prove examples/add-assoc.shen       # Peano induction transcript
anvil prove examples/auto-geo169.shen     # e-graph congruence + case-splitting plan
```

### 5. Run the pure-Shen HOL kernel tests

```sh
nix develop --command make test-hol       # 115 soundness & regression checks (incl. ind -> nat and Farkas/Gomory/split SMT replay)
nix develop --command make test-hol-datatype  # datatypes, recursion, tactics and example proofs
```

Only use trusted files. All commands execute Shen code.

## Documentation

| To learn | Read |
| --- | --- |
| Commands, flags, proof gating, and frontier usage | [docs/usage.md](docs/usage.md) |
| How the prover, supercompiler, and bundle pipeline work | [docs/design.md](docs/design.md) |
| What `forge` proves about the functions it specialises | [docs/forge-proofs.md](docs/forge-proofs.md) |
| Datatypes, recursive functions and tactics on that kernel | [docs/hol-library.md](docs/hol-library.md) |
| The pure-Shen LCF HOL kernel and its remaining axioms | [docs/hol-kernel.md](docs/hol-kernel.md) |
| Benchmarks and measurement method (Shen/JIT v0.21) | [docs/measurements.md](docs/measurements.md) |
| Five-pillar ANVIL × Búri × Shen/0 master plan (all waves done) | [docs/vision-plan.md](docs/vision-plan.md) |


## ANVIL × Búri × Shen/0 Stack

The five-pillar verification and synthesis stack tracked in [`docs/vision-plan.md`](docs/vision-plan.md) is implemented and verified across `ANVIL` and `buri`:

- **Pure S-expr proof boundary (`cert-v3`):** `tools/anvil-manifest.shen`, `tools/frontier.py`, `buri/scripts/anvil-check.py`, and `AnvilStepLib.sml` consume `cert.kl` without requiring `certificate.json` (still available behind `--legacy-json`).
- **Unified HOL4 verifier (`AnvilGenericScript`):** `buri/scripts/anvil-hol` caches `AnvilRewriteLib`, `AnvilInductLib`, `AnvilSimTheory`, and `AnvilSimLib`, reads `cert.kl` directly, supports arity `<= 6`, and routes bundles through `AnvilGeneric` by default (named suites remain available via `make anvil-prove-legacy`).
- **Unified value bridge (`buriShen0ValBridgeScript`):** Embeds `buriShen0Heap$kl_val` injectively into `buriKLValue$value` with 235 audited Shen/0 theorems and zero axioms; `AnvilMetal` theorems connect `runN spec` directly to `a64_run_words` via `buri_val_rel`.
- **Zero-runtime ARM64 synthesis (`tools/anvil-shen0.shen` & `AnvilBinaryVerifyScript`):** `anvil forge --emit-shen0` and `tools/forge-verified.sh --shen0-lib` emit standalone `<36 KiB` `.dylib` libraries with zero VM/GC symbols and checked 64-bit arithmetic (`SIGTRAP` / `BRK #0` on overflow). `buri/scripts/extract-arm64-code.py --symbol` extracts the exact emitted `word32` instructions from disk, and `AnvilBinaryVerify` proves them in HOL4 K14 (1-bit tamper rejected).
- **Domain compilers (`examples/domains/`):** `wire_filter.shen`, `policy_engine.shen`, and `bytecode_vm.shen` compile to zero-runtime ARM64 `.dylib` libraries verified by `tests/domains.py` (11,000+ differential `ctypes` checks).
- **Evolutionary superoptimizer (`tools/evolve.py`):** Multi-mutator and `--proposer-cmd` candidate search with digest deduplication, persistent `counterexamples.json` replay (0 `prop` trials on repeat mutants), and Pareto frontier selection (`tests/evolve_test.py`).
- **Self-hosted LCF foundation & SMT replay (`tools/hol-*.shen`):** Conservative `:ind -> :nat` construction using only `[select infinity]`, pure-LCF Farkas + Gomory parity cut + disjunction split replay in `tools/hol-smt.shen` (115 checks in `make test-hol`), and `anvil verify --hol-check` wired across all four examples.

## Credits and license

ANVIL evolved from `shen-thorn`, whose compiler began in [Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28). Thanks to Bruno Deferrari for Shen/JIT, the [original problem generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746) and review, and to Mark Tarver for Shen and THORN.

Licensed under the BSD 3-clause license ([LICENSE](LICENSE)). When distributing the CLI or compiled binaries, include the notices from `.deps/jit/LICENSE*.txt` and `.deps/kernel/lib/thorn/License.txt`.
