# ANVIL

**Algebraic Normalizer, Verifier, and Inlining Lowerer** — built on
[THORN](https://github.com/Shen-Language/shen-sources) and
[Shen/JIT](https://github.com/tizoc/shen-jit).

ANVIL preserves full trace-compatible THORN proving and compilation (`prove`,
`compile`) while adding:

- **Maude-style `(B, E, R)` equational rewriting & bounded Knuth-Bendix
  completion** (`solve`) — AC/associative/commutative canonicalization and
  admissible KBO orientation that solves equational theories such as Shen’s
  `groups.shen` automatically.
- **Build-time program verification, `prop` shrinking & native `egraph`
  saturation** (`verify`) — extract equations from `defverified` Shen
  functions, falsify broken laws in milliseconds with `prop`, and discharge
  inductive, e-graph equational, and first-order laws at compile time.
- **Proof-guided KLambda supercompilation, 1st Futamura projection &
  cost-guided `egraph` extraction** (`forge`) — apply verified laws directly
  to KLambda ASTs (including bidirectional e-graph factoring such as
  `(+ (* A B) (* A C))` → `(* A (+ B C))`), eliminate dead checks, specialize
  DSL interpreters with a homeomorphic embedding whistle and call folding,
  and emit closed native executables with the prover tree-shaken out.
- **Incremental proof plans, Peano induction & automated case-splitting**
  (`prove`) — chain lemmas across `kb->` calls, capture cumulative `prf.txt`
  transcripts with explicit-equality mode (`equality = false`), and
  automatically synthesize and DAG-prune geometric case splits via e-graph
  congruence closure certified by THORN.

## Try it

### With Nix (recommended)

ANVIL ships a [Nix flake](flake.nix) that pins Shen/JIT, ShenOSKernel, and
the build/test toolchain for macOS (Apple silicon) and Linux (`x86_64-linux`,
`aarch64-linux`):

```sh
# Run directly without cloning
nix run github:pyrex41/ANVIL -- --help

# Or from a local checkout: build, run checks, or enter the dev shell
git clone https://github.com/pyrex41/ANVIL.git
cd ANVIL
nix build                 # builds ./result/bin/anvil
nix flake check           # runs build, test-anvil, and test-cli in Nix
nix develop               # provides make, python3, CC, and links .deps/ to the Nix store
```

Inside `nix develop`, `JIT_DIR` and `KERNEL_DIR` point directly to the pinned
Nix store derivations (and `.deps/jit` / `.deps/kernel` are symlinked
automatically), so `make` and `make test` run offline without `curl`.

### Without Nix

On macOS (Apple silicon) or Linux (x86-64 or arm64), you’ll need Git,
Make, curl, tar and either `sha256sum` or `shasum`.

```sh
git clone https://github.com/pyrex41/ANVIL.git
cd ANVIL
make
export PATH="$PWD/build:$PATH"
```

`make` downloads and verifies Shen/JIT and the Shen kernel via `tools/deps.sh`.

### 1. Solve equational theories (`groups.shen`)

Stock THORN leaves both theorems in `groups.shen` unproved. ANVIL’s Maude/KBO
completion derives the canonical 10-rule group system and proves both:

```sh
problems=.deps/kernel/lib/thorn/Problems
anvil solve "$problems/groups.shen"
```

### 2. Verify laws and forge a supercompiled native binary

```sh
anvil forge --closed --print-kl examples/packet.shen -e app-main -o packet-app handle-frame
./packet-app
```

ANVIL verifies `rev-append` and `rev-involutive` by structural induction at
build time, rewrites `(rev (rev Frame))` to `Frame`, eliminates the redundant
equality check and error branch so `handle-frame` becomes `[defun handle-frame [V] [hd V]]`,
and emits a standalone closed binary with THORN and `rev` tree-shaken out.

You can also specialize a DSL interpreter via 1st Futamura projection or
factor algebraic expressions via native `egraph` saturation and cost-guided
KLambda extraction:

```sh
anvil forge --closed --print-kl examples/futamura.shen -e app-main -o futamura-app fast-pipeline run-loop
./futamura-app

anvil forge --closed --print-kl examples/factor.shen -e app-main -o factor-app factor-expr factor-comm factor-fold
./factor-app
```

### 3. Multi-step induction & automated e-graph case-splitting

Reproduce cumulative multi-stage THORN proof transcripts—including Peano
induction (`add-assoc.shen`), explicit-equality geometric case-splitting
(`geo169-slice.shen`), and automated e-graph congruence planning with backward
DAG pruning (`auto-geo169.shen`):

```sh
anvil prove examples/add-assoc.shen
anvil prove examples/geo169-slice.shen
anvil prove examples/auto-geo169.shen
```

### 4. Stock-compatible THORN proving & compiling

```sh
problems=.deps/kernel/lib/thorn/Problems
anvil prove "$problems/schubert.shen"
anvil compile --closed "$problems/schubert.shen" -o steamroller
./steamroller
```

Only use trusted files. All commands execute Shen code.

[User guide](docs/usage.md) · [How it works](docs/design.md) · [HOL kernel](docs/hol-kernel.md) · [Benchmarks](docs/measurements.md)

## Credits and distribution

ANVIL evolved from `shen-thorn`, whose compiler began in
[Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28).
Thanks to Bruno Deferrari for Shen/JIT, the
[original problem generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746)
and review, and to Mark Tarver for Shen and THORN.

When distributing the CLI or compiled programs, include [LICENSE](LICENSE)
and the applicable notices from `.deps/jit/LICENSE*.txt` and
`.deps/kernel/lib/thorn/License.txt`.
