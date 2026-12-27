# End-to-End Plan: Complex Specs → Futamura → ARM64 Metal

This plan covers all slices needed to close both remaining bridges between **ANVIL** (`spec.kl` → `residual.kl`), **Búri** (HOL4 K14), and **Shen/JIT `v0.23`** (Shen/0 → ARM64 machine code):

- **Bridge 1 (`1A`–`1E`):** General compositional `cert.kl` verification so arbitrary complex specs (`defdata`, `defverified`, e-graphs, straight-line Futamura unfolding, and MSG-folded loops) are proved `spec.kl ≡ residual.kl` in HOL4 K14 without bespoke per-benchmark scripts.
- **Bridge 2 (`2A`–`2F`):** Per-binary translation validation from `residual.kl` through Shen/0’s runtime/heap/bytecode to the exact emitted ARM64 machine-code bytes (no C compiler, no linker, no SLJIT in the TCB).
- **Bridge 3 (`3A`):** One composed HOL4 K14 theorem from `spec.kl` down to emitted ARM64 bytes.

Every slice is self-contained, zero-`cheat`, zero-custom-axiom, and checked by an independent audit script.

## Slice Status Tracker

| Slice | Track | Deliverable | Status |
| --- | --- | --- | --- |
| `1A` | Bridge 1 | `cert-v2` advice schema & e-graph/sim metadata in `ANVIL` | Done |
| `1B` | Bridge 1 | Generic `cert-v1`/`cert-v2` parser, `hopChain_trans`, & multi-function straight-line Futamura unfold checker in `buri` | Done |
| `1C` | Bridge 1 | Cached HOL4 rewrite theorem table & congruence-walk replay (`AnvilRewriteLib.sml`) | Pending |
| `1D` | Bridge 1 | Generic `defdata` structural validity predicate & induction checker (`AnvilInductLib.sml`) | Pending |
| `1E` | Bridge 1 | Generic fuel-clocked simulation theorem for MSG-folded loops (`AnvilSimLib.sml`) | Pending |
| `2A` | Bridge 2 | Live `.shen0` parser in HOL4 (`buriShen0ParseScript.sml`) + shared-header `value.shen0` proofs | Done |
| `2B` | Bridge 2 | Shen/0 memory/arena/GC model (`objects.shen0`, `heap.shen0`, `promote.shen0`) & `val_rel` | Pending |
| `2C` | Bridge 2 | Register bytecode semantics & per-function lowerer validator (`kl_refines_bc`) | Pending |
| `2D` | Bridge 2 | ARM64 ISA subset (`buriA64Script.sml`) & `encode-arm.shen0` round-trip decode proofs | Done |
| `2E` | Bridge 2 | ARM64 JIT block semantics & closed-binary native validator (`AnvilArm64ValScript.sml`) | Pending |
| `2F` | Bridge 2 | Verified `closed-library` (`.dylib`/`.so` + `.h`) packaging in `forge-verified.sh --shared` | Pending |
| `3A` | Composition | End-to-end `spec.kl → ARM64_bytes` composed theorem (`AnvilMetalScript.sml`) | Pending |

## Dependency Graph

```mermaid
flowchart LR
  subgraph B1["Bridge 1: General spec.kl ≡ residual.kl"]
    S1A["1A: cert-v2 advice"] --> S1B["1B: Generic unfold + TRANS"]
    S1B --> S1C["1C: Cached e-graph replay"]
    S1B --> S1D["1D: Generic defdata induction"]
    S1B --> S1E["1E: Generic loop simulation"]
  end

  subgraph B2["Bridge 2: residual.kl → ARM64 Metal"]
    S2A["2A: Live .shen0 HOL4 parser"] --> S2B["2B: heap.shen0 & val_rel"]
    S2B --> S2C["2C: Bytecode validator"]
    S2A --> S2D["2D: ARM64 ISA & encode-arm.shen0"]
    S2C --> S2E["2E: ARM64 JIT block validator"]
    S2D --> S2E
    S2E --> S2F["2F: Verified closed-library (.dylib/.so)"]
  end

  S1C --> S3A["3A: Composed End-to-End Metal Theorem"]
  S1D --> S3A
  S1E --> S3A
  S2F --> S3A
```

---

## Bridge 1: Compositional `cert.kl` Verification (`spec.kl ≡ residual.kl`)

**Goal:** Retire the 4-example hardcoded whitelist in `buri/scripts/anvil-hol` so arbitrary `.shen` programs using `defdata`, `defverified`, e-graphs, straight-line Futamura specialization, and MSG-folded loops are proved universally in HOL4 K14.

### Slice 1A — Canonical `cert-v2` Advice Schema (`ANVIL`)
- **Scope:** Extend `cert.kl` from coarse `(hop <pass> <from> <to>)` entries to include structured, untrusted advice while preserving the exact 4-element `(hop <pass> <from> <to>)` shape:
  - `(datatypes (datatype <name> (<ctor> ...) ...) ...)` from `anvil.*datatypes*`
  - `(laws (law <name> <formula>) ...)` from `anvil.*verified-laws*`
  - `(target <fn> (hop <pass> <from> <to>) ... (sim <spec-call> <res-fn> (<params>...)) ... (egraph-rewrites (rw <from> <to>) ...))`
- **Files:** `tools/anvil-manifest.shen`, `tools/anvil-futamura.shen`, `tools/anvil-verify.shen`, `tests/anvil.py`.
- **Verify:** `nix develop --command sh -c 'make build/anvil && make test-cli && make test-hol && python3 -B tests/frontier_prop.py'` and confirm emitted `cert.kl` starts with `(cert-v2`.

### Slice 1B — Generic Compositional Hop Chain & Straight-Line Unfold Checker (`buri`)
- **Scope:**
  - Accept both `cert-v1` and `cert-v2` in `scripts/anvil-check.py` and `AnvilBaseScript.sml` (`parseTargetHops` / `findTargetHops`).
  - Prove a generic `hopChain_trans` theorem over `tau_reach` / `go_env` equivalence in `AnvilBaseScript.sml`.
  - Extend `AnvilGenericScript.sml` to prove multi-function straight-line 1st Futamura unfoldings (helper `defun`s in `spec.kl` specialized to straight-line integer arithmetic in `residual.kl`, `fuel = 200`).
- **Files:** `scripts/anvil-check.py`, `tests/anvil_bundle.py`, `atlas/integration/AnvilBaseScript.sml`, `atlas/integration/AnvilGenericScript.sml`, `atlas/integration/anvil_generic_audit.sml`.
- **Verify:** `tests/anvil_bundle.py` (with `cert-v2` test case) plus live `anvil-prove` on `factor.shen` and a new straight-line DSL interpreter `.shen` file.

### Slice 1C — Generic E-Graph Rule Cache & Congruence Replay (`buri`)
- **Scope:** Build a HOL4 rewrite-theorem cache keyed by canonical `(lhs, rhs)` KLambda patterns (`INT_RING_TAC`, boolean/list laws, proved `defverified` equations) and replay `(egraph-rewrites ...)` / `(hop egraph ...)` via `TRANS` + congruence instead of monolithic re-evaluation.
- **Files:** `atlas/integration/AnvilRewriteLib.sml` (new), `atlas/integration/AnvilGenericScript.sml`.
- **Verify:** Live `forge-verified.sh` on a multi-step algebraic + list-rewrite program with >10 nested e-graph rewrites.

### Slice 1D — Generic `defdata` Structural Induction Checker (`buri`)
- **Scope:** Generate structural validity predicates `kl_valid_T : val -> bool` and induction principles directly over `buriKLValue$val` from `(datatypes ...)` in `cert.kl`, replaying base/inductive case splits and dead-branch elimination without bespoke HOL4 `Datatype` scripts.
- **Files:** `atlas/integration/AnvilInductLib.sml` (new), `atlas/integration/AnvilGenericScript.sml`.
- **Verify:** Live `forge-verified.sh` on a new custom `defdata` program with zero bespoke `.sml` file.

### Slice 1E — Generic Fuel-Clocked Simulation for Folded Loops (`buri`)
- **Scope:** Prove one reusable fuel-induction simulation theorem in `AnvilBaseScript.sml`: given a correspondence relation `R` populated from `(sim <spec-call> <res-fn> (<params>...))`, if one unfolding step of `spec` and `residual` preserves `R` (or agrees on `Normal`/`Error`), then `spec.kl` and `residual.kl` agree for all fuel `k`.
- **Files:** `atlas/integration/AnvilBaseScript.sml`, `atlas/integration/AnvilSimLib.sml` (new), `atlas/integration/AnvilGenericScript.sml`.
- **Verify:** Live `forge-verified.sh` on a new looping DSL interpreter (e.g., stack VM) with zero bespoke `.sml` script.

---

## Bridge 2: Shen/0 Runtime & ARM64 Metal (`residual.kl` → ARM64 Bytes)

**Goal:** Carry the proved KLambda theorem down to actual executed ARM64 machine-code bytes emitted by Shen/JIT `v0.23` (`save-closed` / `closed-library`) via Shen/0, with no C compiler, linker, or SLJIT in the TCB.

### Slice 2A — Live `.shen0` Parser in HOL4 & Shared-Header Proofs (`buri`)
- **Scope:** Add a pure HOL4 S-expression tokenizer and Shen/0 subset parser (`buriShen0ParseScript.sml`) covering `\\` comments, `{...}` type annotations, `#enum.field` constants, `define`, word/shift/branch/`let`/`jump-table`/`one-of` forms. Prove parsing the exact `v0.23` `value.shen0` definitions matches `value_prog`, and add shared-header (`VM_SHARED`) `words_ge_2_shared` / `managed_slots_in_bounds_shared` theorems.
- **Files:** `hol4/shen0/buriShen0ParseScript.sml` (new), `hol4/shen0/buriShen0ValueScript.sml`, `hol4/shen0/audit_shen0.sml`.
- **Verify:** `make -C buri check-shen0`.

### Slice 2B — Shen/0 Memory, Arena & Copying-GC Model (`buri`)
- **Scope:** Extend `buriShen0Core` with `vm.load`/`vm.store`, storage spaces, bounded arenas, and loops. Define `val_rel : buriKLValue$val -> word64 -> s0_heap -> bool` (aligned with `fix_fits_iff` for 62-bit signed fixnums) and prove bump allocation (`heap.alloc`) and Cheney forwarding (`heap.collect` / `promote`) preserve `val_rel` and root safety.
- **Files:** `hol4/shen0/buriShen0MemScript.sml` (new), `hol4/shen0/buriShen0HeapScript.sml` (new).
- **Verify:** `make -C buri check-shen0` (`alloc_preserves_val_rel`, `forward_preserves_val_rel`, `gc_preserves_roots`).

### Slice 2C — Register Bytecode Semantics & Lowerer Validator (`buri`)
- **Scope:** Model Shen/JIT `v0.23`’s register bytecode (`src/runtime/jit/decode.shen0` / `lower.shen0`) and prove soundness of a per-function translation validator `kl_refines_bc` over closed `residual.kl` functions within 62-bit fixnum and heap bounds.
- **Files:** `hol4/shen0/buriShen0BytecodeScript.sml` (new), `hol4/shen0/buriShen0LowerValScript.sml` (new).
- **Verify:** Validate emitted `v0.23` bytecode for `factor-fold`, `factor-expr`, `handle-frame`, and `run-loop`.

### Slice 2D — ARM64 ISA Model & `encode-arm.shen0` Verification (`buri`)
- **Scope:** Because `.tools/hol4-k14` ships `riscvTheory` rather than `arm8Theory`, define a self-contained, bit-accurate ARM64 (AArch64) subset (`buriA64Script.sml`: `a64_instr`, `a64_decode : word32 -> a64_instr option`, `a64_step` over 31 GPRs, `sp`, `pc`, NZCV, byte-addressed memory) matching `tools/shen0/lib/encode-arm.shen0`. Prove bit-accurate round-trip decode theorems in `buriShen0EncodeArmScript.sml` via `blastLib.BBLAST_TAC`.
- **Files:** `hol4/shen0/buriA64Script.sml` (new), `hol4/shen0/buriShen0EncodeArmScript.sml` (new), `hol4/shen0/audit_shen0.sml`, `Makefile`, `docs/SHEN0.md`.
- **Verify:** `make -C buri check-shen0` (zero `cheat`, zero axioms).

### Slice 2E — ARM64 JIT Block Semantics & Native Translation Validator (`buri`)
- **Scope:** Connect `src/runtime/jit/arm64.shen0`’s emitted 32-bit words to `buriShen0BytecodeTheory` (`bc_refines_arm64`), extract actual ARM64 code bytes from `save-closed` / `closed-library` binaries, decode every word, and symbolically validate each basic block in `buriA64Theory`.
- **Files:** `hol4/shen0/buriShen0Arm64JitScript.sml` (new), `hol4/shen0/AnvilArm64ValScript.sml` (new), `scripts/extract-arm64-code.py` (new).
- **Verify:** Prove `residual.kl ⊑ ARM64_bytes` on compiled `factor-fold`, `factor-expr`, `handle-frame`, and `run-loop` on macOS arm64.

### Slice 2F — Verified `closed-library` Packaging (`ANVIL` + `buri`)
- **Scope:** Add `--shared` mode to `ANVIL/tools/forge-verified.sh` using `shen-jit` `v0.23`’s `tools/shen0/save-library.shen` to emit a C-callable `.dylib`/`.so` + `.h` whose ARM64 code section is validated by Slice 2E.
- **Files:** `ANVIL/tools/forge-verified.sh`, `buri/scripts/anvil-hol`, `buri/Makefile` (`anvil-prove-metal`).
- **Verify:** Link and call verified `.dylib` outputs from C/Python and confirm a 1-bit flip in the ARM64 code section fails validation.

---

## Bridge 3: End-to-End Composition (`spec.kl` → ARM64 Metal)

### Slice 3A — Single Composed Theorem (`AnvilMetalScript.sml`)
- **Scope:** Compose Bridge 1 (`spec.kl ≡ residual.kl`), Slice 2C (`residual.kl ⊑ bytecode`), and Slice 2E (`bytecode ⊑ ARM64_bytes`) by transitivity into one closed HOL4 K14 theorem: for every valid input within 62-bit fixnum (`fix_fits_iff`) and heap bounds, executing the exact emitted ARM64 bytes from entry PC terminates with the exact `val_rel`-encoded result of `spec.kl`.
- **Files:** `atlas/integration/AnvilMetalScript.sml` (new), `atlas/integration/anvil_metal_audit.sml` (new), `docs/SHEN0.md`, `docs/ANVIL.md`.
- **Verify:** `make -C buri anvil-prove-metal ANVIL_BUNDLE=... BINARY=...` with 0 hypotheses, 0 free vars, 0 axioms, 0 `cheat`, and negative mutation checks on both `residual.kl` and the ARM64 binary bytes.
