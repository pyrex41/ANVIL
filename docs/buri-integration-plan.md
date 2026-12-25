# ANVIL → Búri (HOL4 K14) → Shen/JIT Integration Plan

This document specifies the phased architecture for closing the trust gap between
**ANVIL** (untrusted optimizer / supercompiler / e-graph extractor), **Búri**
(`Atlas` + HOL4 K14 KLambda verifier), and **Shen/JIT** (native closed binary
emitter), and extending that 1-to-1 soundness pipeline into a **1-to-many
evolutionary frontier** of verified candidates.

---

## 1. Overview & Trust Boundary

The core principle is keeping optimization and search **completely outside the
trusted computing base (TCB)**:

```mermaid
flowchart LR
  subgraph Untrusted["Untrusted Outer Loop (ANVIL / Agents)"]
    S["source.shen"] --> F["anvil forge --buri-bundle DIR"]
    F --> SPEC["spec.kl"]
    F --> RES["residual_i.kl (1..N candidates)"]
    F --> CERT["certificate.json (advice only)"]
    RES --> PROP["lib/prop.shen + SMT fast filter"]
    PROP -->|falsified| CE["shrunk counterexample regression"]
  end

  subgraph Trusted["Trusted Inner Boundary (Buri HOL4 K14 + Shen/JIT)"]
    SPEC --> BURI["Buri HOL4 K14\n(spec.kl ≡ residual_i.kl)"]
    RES --> BURI
    CERT -.->|hints / correspondence| BURI
    BURI -->|proven| JIT["shen-jit.save-closed\n(closed native binary)"]
  end

  JIT --> PERF["SHEN_JIT_STATS=1 / perf-history\nPareto frontier"]
```

- **`spec.kl`** captures the unoptimized KLambda for each target function before
  `anvil.supercompile-fn` runs.
- **`residual.kl`** captures the post-supercompilation, post-`egraph` KLambda
  together with every emitted residual helper from `anvil.*residual-defs*`.
- **`certificate.json`** is **untrusted advice** for HOL4. Búri must verify
  digest integrity and observational equivalence over the raw KLambda bytes; any
  mismatch or failed proof aborts native emission.

### Mapping to the 1-to-Many Evolutionary Registry

| Evolutionary Registry Concept | ANVIL + Búri + Shen/JIT Stack |
| --- | --- |
| **`contract`** (ground-truth spec) | `spec.kl` + `defdata` / `defverified` laws captured before `anvil.supercompile-fn` runs. |
| **Candidate implementations** | Multiple `residual_i.kl` bundles emitted by ANVIL (different specialization depths, e-graph cost functions, or external/agent proposals). |
| **`proven` vs. `proof pending`** | `certificate.json` (advice) gated by Búri (`make -C ../buri anvil-check` and `make -C ../buri anvil-prove ANVIL_BUNDLE=...` in HOL4 K14) before `shen-jit.save-closed` runs. |
| **`generators` & `falsified` / `counterexample`** | `shen-jit` `lib/prop.shen` (edge-biased generators with choice-stream shrinking), `lib/prop/smt.shen`, and `lib/egraph/smt.shen`. |
| **`objectives` & `performance_frontier`** | `SHEN_JIT_STATS=1` (collections, code objects, peak heap, native code size) and `perf-history/` noise-bounded benchmark runs. |

---

## 2. Current Status (Completed Baseline)

The Phase 1 bundle contract and initial Phase 2 rewrite recording are already
implemented and verified in this repository:

- **CLI & Forge Wiring** (`tools/cli.shen`, `tools/anvil-verify.shen`):
  - Added `--buri-bundle DIR` to `anvil forge` (stored in
    `anvil.*buri-bundle-dir*`, preserved across `anvil.manifest.reset`).
  - Allowed `-o /dev/null` to emit a bundle without calling
    `shen-jit.save-closed` or `shen-jit.save-executable`.
- **Parenthesized KLambda Serializer & Bundle Writer**
  (`tools/anvil-manifest.shen`):
  - Added `anvil.kl->sexp`, `anvil.kl-list->sexp`, and `anvil.kl-defs->text` to
    emit parenthesized KLambda matching Búri's `buriKLParse$parse` / `formsN`
    (instead of Shen `[...]` bracket lists).
  - Added `anvil.format-certificate` and `anvil.write-buri-bundle` emitting:
    - `spec.kl`
    - `residual.kl` (residual helpers followed by the rewritten target `defun`)
    - `entry.kl` (unoptimized entrypoint closure for fresh-process emission)
    - `certificate.json` with `"format": "anvil-buri-bundle-1"`,
      `anvil_version`, `shen_version`, `source`, `source_digest`, `entry`,
      `closed`, `spec_kl`, `spec_kl_digest`, `residual_kl`,
      `residual_kl_digest`, `entry_kl`, `entry_kl_digest`, `b_theory` (`ac`,
      `assoc`, `comm`), `datatypes`, `defverified`, `defverified_equations`,
      `verified_laws`, `egraph_rules` (user + structural), and per-target `fn`,
      `changed`, `spec_kl`, `residual_kl`, `residual_helpers`,
      `egraph_rewrites`, and `spec_correspondence`.
- **Rewrite & Correspondence Capture** (`tools/anvil-futamura.shen`):
  - Recorded changed `egraph.simplify` calls inside `anvil.egraph-pass` via
    `anvil.bundle.record-egraph-rewrite`.
  - Reset `anvil.*egraph-trace*` per target in `anvil.supercompile-defun` and
    recorded `SpecKL`, `FinalKL`, `ResDefs`, `anvil.*spec-cache*`, and
    `anvil.*egraph-trace*` via `anvil.bundle.record-target`.
- **End-to-End Tests** (`tests/anvil.py`):
  - Verified bundle emission, parenthesized KLambda syntax, SHA-256 digests,
    `b_theory`, `verified_laws`, `defverified_equations`, callee closure, and
    `egraph_rewrites` across all 4 ladder examples (`factor.shen`,
    `packet.shen`, `tree.shen`, `futamura.shen`).
  - Verified with `nix develop --command make test-anvil test-cli` (exit `0`).
- **Búri Bundle Verifier & HOL4 K14 Replay** (`../buri`):
  - Added `scripts/anvil-check.py`, `tests/anvil_bundle.py`,
    `atlas/integration/AnvilFactorScript.sml`,
    `atlas/integration/anvil_audit.sml`, `scripts/anvil-hol`, `docs/ANVIL.md`,
    and `Makefile` targets (`anvil-check`, `anvil-test`, `anvil-prove`).
- **Phase 4 Proof-Gated Closed Emission** (`tools/forge-verified.sh`, `tools/anvil-manifest.shen`, `tests/anvil.py`):
  - Bundles now also emit `entry.kl` + `entry_kl_digest`.
  - `tools/forge-verified.sh` chains: (1) `anvil forge --buri-bundle ... -o /dev/null`, (2) `make -C ../buri anvil-check` (plus `anvil-prove` when `BURI_PROVE=1`), and (3) a fresh `shen-jit-stlib` process loading **only** `residual.kl` + `entry.kl` and calling `shen-jit.save-closed`.
  - End-to-end tested in `tests/anvil.py` on `examples/factor.shen` (`expr=49 comm=49 fold=45`).
- **Phase 5 RV64GC Subset Gate** (`../buri/scripts/anvil-check.py`, `../buri/tests/anvil_bundle.py`):
  - `anvil-check.py` rejects `residual.kl` files that invoke primitives excluded from Búri's `shen-jit` RV64GC verification lane (`eval`, `eval-kl`, `load`, FFI/pointer/thread/mmap/native/wide-buffer primitives).
- **Phase 6 1-to-Many Candidate Frontier MVP** (`tools/frontier.py`, `tests/anvil.py`):
  - Persistent per-`spec.kl` registry (`registry.json`) evaluating multiple `residual_i.kl` candidates (`anvil-forged`, `spec-baseline`, and arbitrary `--candidate NAME=PATH` proposals) through `anvil-check`, fresh `shen-jit-stlib` emission, differential fast-filtering, `SHEN_JIT_STATS=1` + timing profiling, and Pareto frontier selection.
- **v2 Upgrades Implemented (`#1`, `#2`, `#6`, `#7`)**:
  - **#7 Alpha-normalized bundles** (`tools/anvil-manifest.shen`): `anvil.kl-alpha-norm` normalizes bound variables to `V0`, `V1`, ... across `spec.kl`, `residual.kl`, `entry.kl`, `variant-*.kl`, and `cert.kl` (verified byte-for-byte identical across runs and deterministic `frontier.py` cache hits).
  - **#6 Single-saturation multi-cost extraction** (`tools/anvil-futamura.shen`, `tools/anvil-manifest.shen`, `tools/frontier.py`): `anvil.egraph-extract-profiles` extracts `default`, `size`, `min-alloc`, and `min-mul` from one `egraph.saturate!` call and emits complete `ResDefs` overlay `variant-*.kl` files auto-discovered by `frontier.py`.
  - **#1 + #2 Canonical `cert.kl` hop chains & Búri `TRANS` replay** (`tools/anvil-futamura.shen`, `tools/anvil-manifest.shen`, `../buri/scripts/anvil-check.py`, `../buri/scripts/anvil-hol`, `../buri/atlas/integration/AnvilFactorScript.sml`, `../buri/atlas/integration/anvil_audit.sml`): emits `(cert-v1 (target <fn> (hop sc|egraph|sc-post <from> <to>) ...))` + `cert_kl_digest`, adds string-aware `tokenN` (`str_token_ok`), multi-`defun` `formsListN`/`installDefs`/`findDef`, and universally proves, hop-checks (`hopChain1`/`hopChain3`), and individually mutation-audits **all three** `examples/factor.shen` targets (`anvil_factor_expr` `∀a b c`, `anvil_factor_comm` `∀a b c`, `anvil_factor_fold` `∀x`). `tools/forge-verified.sh` now defaults `BURI_PROVE=1`, and `plan.reload-kb` / `anvil.scan.install` preserve the single-DB guard so `../buri/scripts/check-cost` passes all 3 CoST tasks (`synthetic`, `reverse`, `induction`) live.
  - **Step 2 (`packet.shen` HOL4 K14 proof-gated emission)**: `examples/packet.shen` (`handle-frame`) is now universally proved in HOL4 K14 (`../buri/atlas/integration/AnvilPacketScript.sml`: `rev` list involution over `sys.kl` `append` + dead-branch elimination for all `EVERY fo_val xs`, audited by `../buri/atlas/integration/anvil_packet_audit.sml` with negative mutation rejection) and gated end-to-end through `BURI_PROVE=1 tools/forge-verified.sh` → `42`.

### Sample Output (`examples/factor.shen`, `factor-fold`)

Command:

```sh
./build/anvil forge --buri-bundle "$TMP" examples/factor.shen -e app-main -o /dev/null factor-fold
```

- `spec.kl`:
  ```lisp
  (defun factor-fold (V16454) (+ (* V16454 2) (* V16454 3)))
  ```
- `residual.kl`:
  ```lisp
  (defun factor-fold (V16454) (* 5 V16454))
  ```
- Observed `egraph_rewrites`:
  ```json
  [{"from": "(* V16454 5)", "to": "(* 5 V16454)"}]
  ```
  > **Note:** `anvil.sc` already reduced `(+ (* V16454 2) (* V16454 3))` to
  > `(* V16454 5)` before `anvil.egraph-pass` ran and commuted it to
  > `(* 5 V16454)`. Capturing rewrites inside `anvil.sc` is tracked in Phase 2
  > below.

---

## 3. Phased Roadmap

### Phase 1: Shared Bundle Contract (`anvil` → `buri` / `Atlas`)

- [x] Add `--buri-bundle DIR` flag to `anvil forge` (`tools/cli.shen`,
      `tools/anvil-verify.shen`).
- [x] Emit `spec.kl`, `residual.kl`, and `certificate.json`
      (`anvil-buri-bundle-1`) with SHA-256 digests and untrusted proof advice
      (`tools/anvil-manifest.shen`).
- [x] Allow `-o /dev/null` for bundle-only runs without invoking
      `shen-jit.save-closed`.
- [x] Capture the transitive closure of user-defined callees (via
      `anvil.kl-callees` / `anvil.discover-dfs`) *before* `anvil.supercompile-fn`
      mutates any function in-place, and emit them into `spec.kl` in dependency
      order (`anvil.bundle.capture-specs` in `tools/anvil-manifest.shen`,
      called in `tools/anvil-verify.shen`).
- [ ] Decide whether `anvil.write-buri-bundle` should fail fast with a clear
      error message when `DIR` does not exist or auto-create `DIR`.
- [x] Include extracted `defverified` defining equations in `certificate.json`
      (`defverified_equations`, recorded via `anvil.*defverified-eqs*` in
      `tools/anvil-verify.shen` and reset in `tools/cli.shen`).

### Phase 2: Traceable Rewrites & Pure-Fragment Certificate Ladder

> **Sequencing Note:** Do not let full `anvil.sc` / `egraph` step-tracing block
> Phase 3 Milestone 1. For `examples/factor.shen`, HOL4 (`EVAL_TAC` +
> `INT_ARITH_TAC`) can discharge `spec.kl ≡ residual.kl` directly from the raw
> KLambda bytes. Land the `factor-fold` HOL4 proof first to validate the wire
> format, then add rewrite traces where HOL4 actually needs proof hints.

- [x] Log changed `egraph.simplify` applications in `anvil.egraph-pass`
      (`tools/anvil-futamura.shen`).
- [ ] Log rewrites performed inside `anvil.sc` (algebraic/constant folding and
      law applications) so `egraph_rewrites` / a unified `rewrite_trace` covers
      the full step chain from `spec.kl` to `residual.kl` — including the
      `(+ (* x 2) (* x 3)) -> (* x 5)` step in `factor-fold`.
- [ ] When `shen-jit`'s `lib/egraph.shen` does not expose proof-producing
      `explain` (confirmed: `lib/egraph.shen` exports `extract`, `simplify`,
      and `saturate!`, but no `explain`), add a lightweight replay wrapper in
      ANVIL that emits rule name, LHS, and RHS for each equational bridge step.
- [ ] Keep the initial certificate boundary strictly inside
      `anvil.egraph-pure-expr?` (which delegates to `anvil.pure-expr?` /
      `anvil.pure-op?`: `+`, `-`, `*`, `=`, `<`, `>`, `<=`, `>=`, `not`,
      `cons`, `cons?`, `empty?`, type predicates, `append`, and verified fns;
      no `set`, `put`, `output`, `eval`, or `trap-error`).
- [x] Add `--buri-bundle` regression tests across all four milestone examples:
  1. **`examples/factor.shen`** (`factor-expr`, `factor-comm`, `factor-fold`) —
     pure integer arithmetic + distributivity/AC, zero recursion.
  2. **`examples/packet.shen`** (`handle-frame`) — list reversal involution +
     dead-branch elimination (`(rev (rev Frame))` → `Frame`).
  3. **`examples/tree.shen`** (`fast-sum`) — `defdata` tree induction + AC
     `egraph` discharge (`(tree-sum (mirror T))` → `(tree-sum T)`).
  4. **`examples/futamura.shen`** (`fast-pipeline`, `run-loop`) — straight-line
     specialization, then tail-recursive MSG-folded loop specialization.

### Phase 3: HOL4 K14 Obligation Discharge in `../buri`

Extend Búri's `Atlas` HOL4 K14 checker (modeled on
`../buri/atlas/integration/AtlasAffineScript.sml` and `../buri/scripts/atlas-hol`)
to accept `anvil-buri-bundle-1` directories and verify `spec.kl ≡ residual.kl`
over raw KLambda bytes:

1. **Bundle Integrity Check & Multi-`defun` Loader (pre-proof)**:
   - Recompute SHA-256 of `spec.kl`, `residual.kl`, and `source` and reject any
     digest mismatch against `certificate.json`.
   - Parse `spec.kl` and `residual.kl` using Búri's `formsN` / `numbers` /
     `buriKLParse$parse` pipeline (same convention as `AtlasAffineScript.sml`),
     extending it to:
     - Install a sequence of `defun`s (for callees in `spec.kl` and residual
       helpers in `residual.kl`, not just a single `defun`).
     - Handle negative integer literals in `numbers_def` (currently only
       unsigned `48 <= c <= 57` digits are parsed).
2. **Equational & `egraph` Arithmetic (`factor.shen` first)**:
   - State equivalence under Búri's KLambda `go` semantics for every input
     argument (e.g., `∀x. targetRun residual x = sourceRun spec x`).
   - Discharge recorded arithmetic/AC/distributivity rules via proved HOL4
     lemmas (`EVAL_TAC`, `ARITH_TAC`, `INT_ARITH_TAC`, `simp`) rather than
     trusting ANVIL's rule registration.
   - Add a negative mutation test (parallel to `atlas/integration/audit.sml`
     swapping in `(defun atlas.main (x) 0)`) confirming altered `residual.kl`
     is rejected.
3. **`defdata` / `defverified` Structural Induction (`packet.shen`, `tree.shen`)**:
   - **`packet.shen` (`handle-frame`) — completed**: universally proved in HOL4
     K14 (`../buri/atlas/integration/AnvilPacketScript.sml`: `rev` list
     involution over `sys.kl` `append` + dead-branch elimination for all
     `EVERY fo_val xs`, audited by
     `../buri/atlas/integration/anvil_packet_audit.sml` with negative mutation
     rejection) and gated end-to-end through
     `BURI_PROVE=1 tools/forge-verified.sh` → `42`.
   - Read `datatypes` and `defverified` equations from `certificate.json` (as
     advice) and generate corresponding HOL4 `Datatype` and recursive
     definitions.
   - Verify termination/exhaustiveness in HOL4 and discharge base/inductive
     cases.
4. **1st Futamura Unfolding & Loop Folding (`futamura.shen`)**:
   - Non-recursive specializations (`fast-pipeline`): discharge via bounded
     symbolic evaluation (`EVAL` / `simp`).
   - Folded loops (`run-loop` → `exec-loop_spec`): consume `spec_correspondence`
     (`gen_call`, `residual_fn`, `params`) from `certificate.json` as the
     witness relation for a coinductive or well-founded simulation lemma in
     HOL4.

> **Environment Note:** To restore Búri's locked HOL4 K14 toolchain via its Nix
> flake, run `../buri/scripts/bootstrap-hol4` (which installs into
> `../buri/.tools/hol4-k14/bin`). `make -C ../buri anvil-prove` is verified
> live on Darwin arm64.

### Phase 4: Gate `shen-jit.save-closed` on Búri Verification

Wire the end-to-end gated build (in `tools/anvil-verify.shen` or a thin
Makefile/Nix orchestrator):

1. **Emit untrusted bundle** (no native binary yet):
   ```sh
   anvil forge --buri-bundle _build/bundle --print-kl examples/factor.shen -e app-main -o /dev/null factor-fold
   ```
2. **Proof gate in Búri**:
   ```sh
   make -C ../buri anvil-check ANVIL_BUNDLE=_build/bundle
   make -C ../buri anvil-prove ANVIL_BUNDLE=_build/bundle
   ```
   Abort immediately if any digest check fails or HOL4 rejects
   `spec.kl ≡ residual.kl`.
3. **Closed native emission** (only after `anvil-prove` exits `0`):
   Invoke a minimal, trusted loader in a **fresh** `shen-jit` process that loads
   only the verified `residual.kl` bytes (plus the unoptimized entrypoint and
   runtime dependencies)—never re-running `anvil`—and calls
   `shen-jit.save-closed` to emit the standalone closed binary. This eliminates
   any TOCTOU gap between what Búri proved and what `shen-jit` compiles.

### Phase 5: Close the Bottom Layer (`shen-jit` → RV64GC)

- Keep ANVIL's emitted `residual.kl` and `entry.kl` strictly inside the KLambda
  subset covered by Búri's production `shen-jit` RV64GC verification lane
  (`docs/SHEN-JIT.md` / `make -C ../buri check-shen-jit`); `anvil-check.py`
  enforces this KLambda subset gate on both `residual.kl` and `entry.kl`.
- **Version Pin Gap:** Búri's RV64GC verification lane is currently pinned to
  `tizoc/shen-jit v0.6` / Kernel `43.4` (Phase 1 bytecode profile & stage-0
  `JitLowerRel`), whereas ANVIL's runtime flake pins `shen-jit v0.21` / Kernel
  `43.9`. Until those pins converge, RV64GC lowering verification applies only
  up to the `v0.6` / `43.4` semantics, and `anvil-check.py` guards against
  primitives outside that subset.
- Any future optimization pass (`anvil-memo`, `anvil-futamura`, new `egraph`
  rules, or agent-proposed rewrites) only has to preserve `spec.kl ≡ residual.kl`
  in HOL4 without expanding the TCB.

### Phase 6: 1-to-Many Candidate Frontier (Evolutionary Outer Loop)

Extend the verified 1-to-1 pipeline into a persistent per-`spec.kl` candidate
store where multiple `residual_i.kl` implementations compete under the same
proof boundary:

1. **Candidate Generation**:
   - Instead of extracting only a single lowest-AST-cost term from the e-graph,
     emit a frontier of `residual_i.kl` bundles (varying specialization depths,
     e-graph cost functions, or LLM/search-agent proposals) keyed by the same
     `spec.kl` digest.
2. **Tri-State Verification Lifecycle**:
   - **`falsified`**: fast-filter broken candidates before invoking HOL4,
     routing by domain:
     - Linear-integer rewrite rules (`+`, `-`, `*` with fixnum constants) →
       `lib/egraph/smt.shen` (`egraph.verify-rule` / `egraph.verify-rules` /
       `egraph.counterexample-model`).
     - Sparse linear-integer preconditions → `lib/prop/smt.shen`
       (`prop.smt-models` / `prop.smt-gen`).
     - Nonlinear arithmetic (e.g., `mul-dist` with `(* ?a ?b)`) and algebraic
       datatypes (`packet.shen`, `tree.shen`) → `lib/prop.shen` (edge-biased
       generators with choice-stream shrinking).
     Persist shrunk counterexamples as permanent regressions.
   - **`tested / proof pending`**: survived property checking and awaiting Búri
     discharge.
   - **`proven`**: HOL4 K14 verified `spec.kl ≡ residual_i.kl` over raw KLambda
     bytes.
3. **Cost Profiles & Pareto Frontier**:
   - Measure `wall_ms`, `cpu_ms`, `peak_rss_mib`, and `SHEN_JIT_STATS=1`
     counters (`collections`, `peak_heap_kb`, `native_code_kb`, `code_objects`)
     via `shen-jit`'s `perf-history/` harness (`tests/bench/history.py measure`,
     non-rewritten noise-bounded runs) across multiple generator distributions
     (small, sorted, adversarial).
   - Select (or dispatch between) only `proven` candidates on the Pareto
     frontier for deployment.

---

## 4. Immediate Next Milestone Checklist

1. [x] **HOL4 K14 proof for `factor-fold`** in `../buri` (`atlas/integration/AnvilFactorScript.sml`, `scripts/anvil-hol`, `make -C ../buri anvil-prove`) — verified live with locked Nix flake `hol4-k.14` (`PASS anvil_factor_fold`).
2. [x] **Negative mutation test** in `../buri` (`atlas/integration/anvil_audit.sml` + `tests/anvil_bundle.py`) — verified live (`PASS changed residual rejected`).
3. [x] **Close `spec.kl` over user callees** in `tools/anvil-manifest.shen` /
       `tools/anvil-verify.shen` (captured before supercompilation) so
       `packet.shen`, `tree.shen`, and `futamura.shen` bundles are
       self-contained for Búri.
4. [x] **Bundle tests for remaining ladder milestones**: `factor-expr`,
       `factor-comm`, `packet.shen` (`handle-frame`), `tree.shen` (`fast-sum`),
       and `futamura.shen` (`fast-pipeline`).
5. [ ] **Trace `anvil.sc` rewrites** in `tools/anvil-futamura.shen` where HOL4
       needs proof hints beyond `EVAL_TAC` / `INT_ARITH_TAC`.
6. [x] **Proof-gated build target** (`tools/forge-verified.sh`) chaining
       `anvil forge --buri-bundle ... -o /dev/null`,
       `make -C ../buri anvil-check` (and `anvil-prove` when `BURI_PROVE=1`),
       and a fresh `shen-jit-stlib` loader calling `shen-jit.save-closed` on
       the verified `residual.kl` + `entry.kl`.

---

## 5. v2 Architecture Simplifications & Next Horizon

Once the v1 bundle contract and `factor-fold` HOL4 proof are in place, the
following seven upgrades simplify the ANVIL → Búri boundary and scale the outer
loop from single proofs to a reusable, multi-candidate pipeline.

### Seven Architectural Upgrades

1. **[x] Canonical S-expression certificates (`cert.kl`) at the HOL4 boundary** *(implemented: `cert-v1` + `cert_kl_digest` in `tools/anvil-manifest.shen`, checked in `../buri/scripts/anvil-check.py` and parsed in `AnvilFactorScript.sml`)*:
   Replace JSON certificate parsing inside Búri/HOL4 with a canonical
   parenthesized S-expression certificate (`cert.kl`) parsed directly by Búri's
   KLambda parser. Keep JSON strictly for outer-loop `registry.json` and
   telemetry.
2. **[x] Small hop-by-hop `TRANS` chains (`kl_0 → kl_1 → ... → kl_n`)** *(implemented: `sc`/`egraph`/`sc-post` hops in `tools/anvil-futamura.shen`, verified via `hops_chain_equiv` / `anvil_factor_hops_ok` in `AnvilFactorScript.sml`)*:
   Decompose `spec.kl ≡ residual.kl` into small equational hops across
   `anvil.sc`, `egraph`, and cleanup passes. Failures pinpoint the exact
   offending pass, and external or LLM-proposed rewrites plug in cleanly as
   single hops.
3. **[ ] Demote (do not delete) THORN/Maude in `forge`**:
   Keep standalone `anvil prove`, `anvil solve`, and `anvil verify` intact,
   but demote THORN/Maude inside `forge` to an untrusted proof-advice oracle
   (e.g., `--untrusted-search` paired with fast `prop` + `egraph/smt`
   filtering) outside the TCB.
4. **[ ] Prove rewrite rules once in Búri**:
   Key proved HOL4 rule lemmas by canonical `(lhs, rhs)` hash so ANVIL traces
   can replay previously verified rules via `TRANS` and congruence rather than
   re-proving each application from scratch.
5. **[ ] Unified stuttering / bounded-fuel simulation**:
   Express equivalence for recursion and Futamura loop folding using a
   stuttering / bounded-fuel simulation relation over Búri's `go` semantics.
   Lockstep step-count equality (`k` steps on both sides) is false because
   specialized residuals take fewer steps than the interpreter.
6. **[x] Multi-cost extraction from a single e-graph saturation** *(implemented: `anvil.egraph-extract-profiles` + `variant-*.kl` overlays in `tools/anvil-futamura.shen`, `tools/anvil-manifest.shen`, `tools/frontier.py`)*:
   Extract multiple candidates (`default`, `size`, `min-alloc`, `min-mul`) from
   one e-graph saturation pass and emit them as `variant-*.kl` proposals into
   `tools/frontier.py`.
7. **[x] Alpha-normalized content addressing (`V0`, `V1`, ...)** *(implemented: `anvil.kl-alpha-norm` in `tools/anvil-manifest.shen`, tested byte-for-byte in `tests/anvil.py`)*:
   Alpha-normalize bound variables before serializing `spec.kl`, `residual.kl`,
   and `entry.kl` to eliminate `gensym` drift, stabilizing `frontier.py`
   deduplication and HOL4 proof caches.

### Key Design Catches

1. **[x] String-literal tokenization in Búri (`#1` prerequisite):** *(implemented: string-aware `tokenN` with Shen no-backslash-escape rule + `str_token_ok` in `../buri/scripts/anvil-hol`)*.
2. **[ ] `explain` proof-path extraction in `egraph` (`#4` prerequisite):** Replaying
   hashed rule lemmas requires `egraph` to export an equational proof path
   (`explain`) rather than only the final extracted term.
3. **[ ] Lockstep `k` is false (`#5` soundness catch):** Interpreter specialization
   intentionally eliminates dispatch and control-flow steps, so simulation in
   Búri's `go` semantics must allow stuttering / differing fuel budgets rather
   than matching step-for-step.
