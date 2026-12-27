# ANVIL × Búri × Shen/0 Master Plan

This plan covers closing the remaining four seams and executing the four flagship capability tracks across `pyrex41/ANVIL`, `pyrex41/buri`, and `tizoc/shen-jit` (`v0.23` Shen/0 runtime).

Every slice is organized into five pillars and five parallel execution waves. Implementation runs on Helium workers with strictly disjoint file ownership; Neon performs an adversarial soundness review before every commit and push.

---

## Architecture Overview

```text
  Shen Spec (defdata / defverified / domain interpreter)
      │
      ├─► [Pillar IV] Zero-Trust Evolutionary Loop (tools/evolve.py + frontier.py)
      │     ├─ Persistent shrunk counterexample bank (counterexamples.json)
      │     ├─ Precondition-seeded testing via lib/prop/smt.shen (prop.smt-gen)
      │     ├─ Multi-mutator search (e-graph cost profiles, unfold sets, pass orders, agent hooks)
      │     └─ SHEN_JIT_STATS=1 Pareto frontier selection
      │
      ├─► [Pillar V] In-Process 15ms LCF Gate in Shen (tools/hol-*.shen)
      │     ├─ Conservative ind → nat construction (1 axiom: HOL Infinity)
      │     ├─ Certified Farkas + Gomory LIA replay from lib/smt-proof.shen
      │     └─ Live e-graph + SMT certificate checking inside `anvil verify --hol-check`
      │
      ▼
  Pure S-Expr Proof Bundle: spec.kl + residual.kl + cert.kl (cert-v3, zero JSON)
      │
      ├─► [Pillar I] Unified Compositional HOL4 K14 Verifier (buri AnvilGenericScript)
      │     └─ Auto-dispatches Rewrite (congruence) + Induct (kl_valid_<T>) + Sim (tau_sim_det_equiv)
      │        for ANY new program (no 4-example whitelist) — powers [Pillar III] Domain Compilers
      │
      └─► [Pillar II] Byte-Exact ARM64 Native Synthesis & Disassembly Proof
            ├─ ANVIL lowers first-order residual.kl ─► .shen0 (c-export)
            ├─ shen-jit tools/shen0/shared.shen ─► zero-VM, zero-GC .dylib / .so + .h
            ├─ buri extracts actual __TEXT,__text / .symtab word32s from the binary on disk
            └─ HOL4 K14 decodes & proves a64_run_words equivalence on those exact binary bytes
               under a single unified val_rel ↔ buriKLValue$value theorem
```

---

## Pillar I — Pure S-Expr Boundary & Unified Compositional HOL4 Verifier

*(Closes **Seam 3** + retires `certificate.json` at the proof boundary.)*

### Slice I.1: `cert-v3` Pure S-Expression Bundle
- **Files:**
  - `ANVIL`: `tools/anvil-manifest.shen`, `tools/cli.shen`, `tools/frontier.py`, `tests/anvil.py`
  - `buri`: `scripts/anvil-check.py`, `atlas/integration/AnvilParseScript.sml`, `atlas/integration/AnvilStepLib.sml`, `tests/anvil_bundle.py`
- **Design:**
  - Promote `cert.kl` to:
    ```lisp
    (cert-v3
      (meta
        (format "anvil-buri-bundle-3")
        (digests (source "...") (spec "...") (residual "...") (entry "...")))
      (targets ...)
      (datatypes ...)
      (laws ...)
      (b-theory ...))
    ```
  - Switch `scripts/anvil-check.py`, `AnvilStepLib.sml` (`readTargetNames` via S-expr parsing instead of the ~170-line SML JSON scanner), and `tools/frontier.py` to consume `cert.kl` as the sole required metadata + proof-advice artifact.
  - Retain `cert-v1`/`cert-v2` reader support in `AnvilParseScript.sml` for backward compatibility, and make `certificate.json` optional behind `--legacy-json`.
- **Verification:** `nix develop --command make test-anvil` in `ANVIL`, `python3 tests/anvil_bundle.py` in `buri`, `./scripts/anvil-hol` on a newly forged `cert-v3` bundle (without `certificate.json`), and a negative tamper test flipping a digest in `cert.kl`.

### Slice I.2: Unified Compositional `AnvilGenericScript` Dispatcher
- **Files:**
  - `buri`: `atlas/integration/AnvilGenericScript.sml`, `atlas/integration/AnvilRewriteLib.sml`, `atlas/integration/AnvilInductLib.sml`, `atlas/integration/AnvilSimLib.sml`, `scripts/anvil-hol`, `atlas/integration/anvil_generic_audit.sml`
- **Design:**
  - Upgrade `AnvilGenericScript.sml` from pure-integer fixed-fuel `tau_reach` stepping into a general per-target compositional proof driver driven by `cert.kl`:
    1. **Hop-chain decomposition:** Reads `(hop <pass> <from> <to>)` for each target and composes hop theorems via `hopChainRel_trans`.
    2. **Pass dispatch:**
       - Straight-line / partial-eval unfold hops (`pe`, `inline`, `beta`, `dce`) → fast cached-memory `tau_reach` symbolic evaluation + `intLib.ARITH_TAC` / `EVAL_TAC`.
       - Algebraic / `(egraph-rewrites ...)` hops → `AnvilRewriteLib.sml` congruence + 43 cached HOL4 arithmetic/boolean lemmas.
       - Custom ADT / recursive `(datatypes ...)` + `(laws ...)` hops → `AnvilInductLib.sml` (`kl_valid_<T>` structural induction over `buriKLValue$value` + dead-branch elimination).
       - Folded tail-recursive / MSG `(sim ...)` hops → `AnvilSimLib.sml` (`tau_sim_det_equiv` fuel-clocked lockstep simulation).
  - Route `scripts/anvil-hol` through `AnvilGeneric` by default for **all** bundles (keeping the 4 named theory scripts as regression suites under `make anvil-prove-legacy`).
- **Verification:** `./scripts/anvil-hol <bundle>` succeeds via `AnvilGeneric` on `factor`, `packet`, `tree`, `futamura`, and a brand-new unseen recursive `defdata` + loop-folded bundle with zero axioms/oracles; mutating `residual.kl` fails proof discharge.

---

## Pillar II — Byte-Exact ARM64 Binary Verification via Direct KLambda → Shen/0 Synthesis

*(Closes **Seam 1** + **Seam 2** + **Track C**.)*

### Slice II.1: Unified `val_rel` Bridge (`buriShen0Heap$kl_val` ↔ `buriKLValue$value`)
- **Files:**
  - `buri`: `hol4/shen0/buriShen0ValBridgeScript.sml` *(new)*, `atlas/integration/AnvilMetalScript.sml`, `atlas/integration/anvil_metal_audit.sml`, `Makefile`
- **Design:**
  - Define an injective, total HOL4 embedding `s0_kl_to_buri : buriShen0Heap$kl_val -> buriKLValue$value` and unified relation `buri_val_rel : s0_heap -> word64 -> buriKLValue$value -> bool` mapping `VNum (NInt i)`, `VBool b`, `VEmpty`, `VSym s`, and `VCons h t` directly onto `buriKLValue$value`.
  - Prove injectivity (`s0_kl_to_buri_11`), constructor characterizations, and preservation under `s0_alloc_pair`, `s0_write_forward`, and `gc_copy_roots`.
  - Restate `AnvilMetalScript.sml` (`anvil_metal_factor_fold`, `anvil_metal_factor_expr`) so a single `buriKLValue$value` term connects `runN spec` directly to `a64_run_words` via `buri_val_rel`.
- **Verification:** `make check-shen0` and `make anvil-prove-metal` pass with zero `cheat`, zero `mk_thm`, zero `new_axiom`, zero `oracle`.

### Slice II.2: Verified KLambda → Shen/0 `c-export` Lowerer & Zero-Runtime `.dylib`/`.so` Builder
- **Files:**
  - `ANVIL`: `tools/anvil-shen0.shen` *(new)*, `tools/cli.shen`, `tools/forge-verified.sh`, `tests/forge_shen0.py` *(new)*
- **Design:**
  - Implement `tools/anvil-shen0.shen` (`anvil forge --emit-shen0 OUT.shen0`): lowers verified first-order/scalar `residual.kl` `defun`s (`1..6` integer/boolean/word parameters, `+`, `-`, `*`, `shen-jit.quotient`, `shen-jit.remainder`, comparisons, `if`/`cond`/`and`/`or`, `let`, helper calls, and tail-recursive loops) into statically typed `.shen0` (`i64`/`usize` signatures + `(c-export "<c_name>" <fn>)`).
  - Reject unsupported higher-order/heap-allocating forms cleanly with explicit diagnostics (pointing to `--shared` `save-library.shen`).
  - Add `--shen0-lib OUT.dylib` to `tools/forge-verified.sh`: invokes `shen-jit` on `tools/shen0/shared.shen` (`macos-arm64` / `linux-arm64` / `linux-x86-64`), emits `.dylib`/`.so` + `.h` + `.code.sha256` (<32 KiB, zero GC, zero VM, `codesign -s -` on macOS).
- **Verification:** `python3 tests/forge_shen0.py` compiles `examples/factor.shen` and a tail-recursive loop spec into a zero-runtime `.dylib`, checks outputs + overflow trap behavior via Python `ctypes`, and confirms zero `shen-jit` runtime symbols/payloads.

### Slice II.3: Per-Symbol ARM64 Disassembly & HOL4 Proof of Actual `.dylib`/`.so` Bytes on Disk
- **Files:**
  - `buri`: `scripts/extract-arm64-code.py`, `hol4/shen0/buriA64Script.sml`, `hol4/shen0/buriShen0CompilerArmScript.sml` *(new)*, `atlas/integration/AnvilBinaryVerifyScript.sml` *(new)*, `scripts/anvil-metal`
- **Design:**
  - Extend `scripts/extract-arm64-code.py` with `--symbol <c_name> --emit-sexp OUT.arm64.kl`: parses Mach-O `LC_SYMTAB` (`nlist_64`) and ELF64 `.symtab`/`.dynsym` to slice each exported function's exact `word32` instruction sequence (plus full `__TEXT,__text` SHA-256) from the compiled `.dylib`/`.so`.
  - Extend `buriA64Script.sml` to cover the exact instruction repertoire emitted by `shen-jit`'s `tools/shen0/compiler/arm64.shen` for `shared.shen` exports (`STP`/`LDP`, `STR`/`LDR`, `MOV`, checked `ADDS`/`SUBS`/`SMULH`/`UMULH`/`MUL`/`CMP`/`B.cond`/`CBZ`/`CBNZ`/`CSET`/`CSINC`/`SDIV`/`UDIV`/`MSUB`/`BRK #0`, `B`, `BL`).
  - `AnvilBinaryVerifyScript.sml` ingests the extracted `.arm64.kl` bytes from the real `.dylib` on disk, decodes every `word32` via `EVAL ``MAP a64_decode words``` (zero unmodeled instructions), and proves in HOL4 K14 that `a64_run_words` equals `runN spec` whenever no 64-bit overflow occurs (and hits `BRK #0` on overflow).
  - Gate `--shen0-lib` in `tools/forge-verified.sh` so the `.dylib` is promoted only after `AnvilBinaryVerify` proves its extracted `.text` bytes in HOL4.
- **Verification:** End-to-end build proves the actual `libfactor.dylib` machine bytes in HOL4 K14; flipping 1 bit in `__TEXT,__text` and re-running causes HOL4 proof failure.

---

## Pillar III — Verified Domain Compilers via 1st Futamura Projection

*(Executes **Track B** end-to-end on top of Pillars I & II.)*

### Slice III.1: Verified Wire-Frame / Packet Filter Compiler
- **Files:** `ANVIL`: `examples/domains/wire_filter.shen` *(new)*, `tests/domains.py` *(new)*
- **Design:** `defdata` filter AST + `defverified` reference interpreter `(eval-filter Rule Proto SrcPort DstPort PayloadLen Flags)` specialized to zero-allocation branch-minimal arithmetic, proved via `AnvilGeneric`, and compiled to a verified C-callable `.dylib`.
- **Verification:** `AnvilGeneric` + `AnvilBinaryVerify` pass; `ctypes` differential test runs 10,000 frames against reference Shen.

### Slice III.2: Verified Declarative Policy & Pricing Rule Engine
- **Files:** `ANVIL`: `examples/domains/policy_engine.shen` *(new)*, `tests/domains.py`
- **Design:** Declarative tiered-pricing / rebate / risk-scoring table interpreter specialized via 1st Futamura projection into straight-line arithmetic, eliminating table traversals and lookups at compile time.
- **Verification:** Automatic HOL4 discharge via `AnvilGeneric` + ARM64 `.dylib` proof via `AnvilBinaryVerify` + `SHEN_JIT_STATS=1` benchmark report.

### Slice III.3: Verified Looping Bytecode / Pattern State-Machine Compiler
- **Files:** `ANVIL`: `examples/domains/bytecode_vm.shen` *(new)*, `tests/domains.py`
- **Design:** Looping bytecode / regular-pattern VM interpreter specialized via MSG loop folding (`*spec-cache*` emitting `(sim ...)` in `cert.kl`), proved automatically via `AnvilSimLib` (`tau_sim_det_equiv`), and lowered via `anvil-shen0` to a native ARM64 `.dylib`.
- **Verification:** Universal HOL4 loop-simulation proof via `AnvilGeneric` + ARM64 `.dylib` verification + `ctypes` test.

---

## Pillar IV — Autonomous Zero-Trust Evolutionary Superoptimizer

*(Executes **Track A**.)*

### Slice IV.1: Persistent Counterexample Bank & `prop/smt` Precondition Seeding
- **Files:** `ANVIL`: `tools/frontier.py`, `tests/frontier_prop.py`
- **Design:**
  - Persistent per-target `counterexamples.json` regression bank replayed first (<1 ms) before invoking `prop` or HOL4.
  - Integrate `shen-jit`'s `lib/prop/smt.shen` (`prop.smt-gen`) so precondition-gated domains generate diverse valid inputs via SMT blocking clauses + bound nudges.
- **Verification:** `tests/frontier_prop.py` confirms repeat mutants die in 0 `prop` trials and `prop.smt-gen` falsifies a sparse precondition-gated bug.

### Slice IV.2: Multi-Mutator Search Engine, Pluggable Agent Hook & Pareto Dispatcher (`tools/evolve.py`)
- **Files:** `ANVIL`: `tools/evolve.py` *(new)*, `tools/anvil-futamura.shen`, `tools/cli.shen`, `tests/evolve_test.py` *(new)*
- **Design:**
  - Expose parameterized forge knobs: `--sc-max-depth N`, `--egraph-iter N`, `--cost-weights W_CALL,W_ALLOC,W_ARITH,W_BRANCH`, `--pass-order ...`.
  - Build `tools/evolve.py`: generates candidates (plus external `--proposer-cmd` hook), deduplicates by alpha-normalized `residual.kl` hash, fast-filters against `counterexamples.json` + `prop` / `prop.smt-gen` (feeding new shrunk counterexamples back), discharges survivors via `AnvilGeneric`, benchmarks under `SHEN_JIT_STATS=1` + native `.dylib` metrics, and emits the verified Pareto frontier.
- **Verification:** `python3 tests/evolve_test.py` kills injected unsound mutants, persists shrunk counterexamples, and populates a multi-candidate verified Pareto frontier.

---

## Pillar V — Self-Hosted LCF Foundation & Certified `smt-proof` Gate in Shen

*(Closes **Seam 4** + **Track D**.)*

### Slice V.1: Conservative Construction of `nat` from HOL's Axiom of Infinity (`ind`)
- **Files:** `ANVIL`: `tools/hol-kernel.shen`, `tools/hol-numbers.shen`, `tests/hol.shen`
- **Design:**
  - Replace the 5 ad-hoc Peano axioms in `tools/hol-kernel.shen` with HOL Light's single Axiom of Infinity on `:ind`, preserving the Morris 1973 0-arg `freeze`/`thaw` dynamic sealer and all soundness guards (`r-new-def`, `r-new-type-def`, `alpha-eq?`, `subst-term-ty`).
  - Carve out `:nat` conservatively via `hol.r-new-type-def`, derive `peano-suc-neq-zero`, `peano-suc-inj`, and `hol.r-induct-nat` as theorems, and define `+` and `*` conservatively via `hol.r-new-def`.
  - Core kernel axioms drop from 5 Peano axioms to foundational HOL Light axioms (`[infinity]`, or `[infinity select]` if Hilbert choice is used).
- **Verification:** `(hol.axioms)` verified in `tests/hol.shen`; all 78+ existing checks plus new Peano derivation checks pass rapidly.

### Slice V.2: Zero-Trust `lib/smt-proof.shen` Farkas + Gomory Cut Replayer (`tools/hol-smt.shen`)
- **Files:** `ANVIL`: `tools/hol-smt.shen` *(new)*, `tools/hol-numbers.shen`, `tests/hol.shen`
- **Design:**
  - Prove `int` linear inequality combination, Gomory integer rounding cut, contradiction discharge, and disjunction `split` lemmas in `tools/hol-numbers.shen`.
  - Build `tools/hol-smt.shen` to replay `shen-jit`'s `smt.refutation` (Farkas + Gomory `divide-row`) and `smt.split` trees directly into Morris-sealed `hol.thm` objects.
- **Verification:** `hol-smt.prove` discharges Farkas, Gomory parity/divisibility, and split proofs with empty hypotheses, and rejects tampered cut divisors or bounds.

### Slice V.3: Wire `hol-kernel.shen` into `anvil verify --hol-check` & `anvil forge`
- **Files:** `ANVIL`: `tools/anvil-verify.shen`, `tools/cli.shen`, `Makefile`, `tests/anvil.py`
- **Design:** Add `--hol-check` to `anvil verify` and `anvil forge` (enabled in `make verify-examples`), replaying `egraph` traces through `hol-egraph.shen` and linear integer arithmetic side conditions through `hol-smt.shen`, while keeping Búri HOL4 K14 as the mandatory external gate for native binary emission.
- **Verification:** `anvil verify --hol-check` passes on all 4 examples and rejects a deliberately broken rewrite trace.

---

## Execution Schedule & Status

| Wave | Parallel Helium Workers (Disjoint File Ownership) | Gate Before Next Wave | Status |
| --- | --- | --- | --- |
| **Wave 1** | **1A:** Slice I.1 (`cert-v3` pure S-expr boundary) <br> **1B:** Slice II.1 (`buriShen0ValBridgeScript` unified `val_rel`) <br> **1C:** Slice V.1 (Conservative `ind → nat` in `hol-kernel.shen`) | Full test suite + **Neon** soundness review + commit/push | **Done** |
| **Wave 2** | **2A:** Slice I.2 (Unified `AnvilGenericScript` auto-dispatcher) <br> **2B:** Slice II.2 (`anvil-shen0.shen` KLambda → `.shen0` `.dylib` lowerer) <br> **2C:** Slice V.2 (`hol-smt.shen` Farkas + Gomory LIA replayer) | Full test suite + **Neon** soundness review + commit/push | **Done** |
| **Wave 3** | **3A:** Slice II.3 (Extract `.dylib` `__TEXT,__text` symbols + prove actual binary bytes in HOL4 `AnvilBinaryVerifyScript`) <br> **3B:** Slice IV.1 (`counterexamples.json` + `prop.smt-gen` in `frontier.py`) <br> **3C:** Slice V.3 (`anvil verify --hol-check` integration) | Full test suite + 1-bit `.dylib` tamper audit + **Neon** review + commit/push | **Done** |
| **Wave 4** | **4A:** Slices III.1 + III.2 (`wire_filter.shen` & `policy_engine.shen` domain compilers → `.dylib` + HOL4 binary proof) <br> **4B:** Slice III.3 (`bytecode_vm.shen` loop-folded VM → `AnvilSimLib` + `.dylib` proof) <br> **4C:** Slice IV.2 (`tools/evolve.py` multi-mutator + agent-hook Pareto superoptimizer) | End-to-end domain + evolution proofs + **Neon** review + commit/push | **In Progress** |
| **Wave 5** | **5A:** Documentation & benchmarks refresh (`README.md`, `docs/` in both repos, clean `shen-jit` prose style, end-to-end architecture & domain showcase) | Final **Neon** full-stack audit + commit/push both repos | Pending |
