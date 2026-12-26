# Pure-Shen LCF-Style HOL Kernel

ANVIL includes a standalone, pure-Shen LCF-style HOL Light kernel prototype alongside its primary `ANVIL → Búri (HOL4 K14) → Shen/JIT` proof-carrying pipeline. Búri (HOL4 K14) remains the external trust gate for native closed-binary emission; the pure-Shen kernel explores proof-producing e-graph rewriting and THORN Horn-clause trace replay inside Shen itself.

## Files & Tests

| File | Role |
| --- | --- |
| [`tools/hol-kernel.shen`](../tools/hol-kernel.shen) | HOL Light 10-rule kernel, conservative definition principles, classical logic definitions, strict Peano induction, `nat` arithmetic lemmas, and e-graph / THORN certificate replayers. |
| [`tools/hol-egraph.shen`](../tools/hol-egraph.shen) | Cycle-safe proof-producing e-graph with pairwise congruence closure, BFS explanation extraction (`hol-eg.bfs-explain-visited`), and `hol-eg.auto-eq`. |
| [`tools/hol-numbers.shen`](../tools/hol-numbers.shen) | Number tower terms and axioms (`int`, `rat`, `real` via Cauchy sequences, `complex`), analysis handles (`c-tendsto`, `partial-sum`, `c-sums`, `c-tsum`, `zeta-series`), and `hol-num.rh-statement`. |
| [`tests/hol.shen`](../tests/hol.shen) | 33 soundness checks (positive proof checks + negative kernel-rejection and regression tests). |

Run the test suite with:

```sh
nix develop --command make test-hol
```

## Trust & Evidence Boundary

| Component | Status | Notes |
| --- | --- | --- |
| 10 primitive rules (`hol.r-refl`, `hol.r-trans`, `hol.r-mk-comb`, `hol.r-abs`, `hol.r-beta`, `hol.r-assume`, `hol.r-eq-mp`, `hol.r-deduct-antisym`, `hol.r-inst`, `hol.r-inst-type`) | Kernel-derived | Includes typed-variable `hol.alpha-eq-env?` with RHS-shadowing guard, `hol.check-subst`, `hol.check-ty-subst`, and capture-avoiding `hol.subst-term-ty`. |
| Conservative definitions (`hol.r-new-def`, `hol.r-new-type-def`) | Kernel-derived | Enforces fresh type/constant names (`hol.*defs*`, `hol.*types*`), distinct `AbsName`/`RepName`, closed RHS/predicate terms, type-variable containment, and hypothesis-free inhabitation theorems. |
| Classical logic (`hol.def-true`, `hol.prove-true`, `hol.def-and`, `hol.def-imp`, `hol.def-forall`, `hol.def-false`, `hol.def-not`) | Kernel-derived | Introduced via `hol.r-new-def` with no extra axioms. |
| Strict Peano induction (`hol.r-induct-nat`) & `nat` lemmas (`hol.prove-add-right-zero`, `hol.prove-add-right-suc`, `hol.prove-add-comm`, `hol.prove-mul-right-zero`) | Kernel-derived (over `hol.ax-add-*` / `hol.ax-mul-*`) | `hol.r-induct-nat` verifies `nat` target type, hypothesis-free base matching `P(0)`, single-hypothesis step matching `P(S n)` up to `alpha-eq?`. |
| E-graph & THORN replay (`hol.replay-chain`, `hol.replay-horn-proof`, `hol-eg.auto-eq`) | Kernel-checked replay | Untrusted search emits certificates replayed deterministically through `hol.r-inst`, `hol.r-trans`, `hol.r-mk-comb`, `hol.hol-sym`, `hol.r-eq-mp`, etc. |
| `hol.r-disch`, `hol.r-mp` | Primitive (prototype) | Currently implemented directly as primitive rules rather than derived from `hol.def-imp` + `hol.r-deduct-antisym`. |
| `tools/hol-numbers.shen` (`hol-num.ax-*`) | Axiomatic stubs | Pair/quotient/Cauchy/analysis equations for `int`, `rat`, `real`, `complex`, and `zeta` are explicit `[thm [] ...]` placeholders pending migration to `hol.r-new-def` / `hol.r-new-type-def`. `hol-num.prove-int-add-comm` and `hol-num.prove-int-add-inv` are derived on top of those axioms. |
| `thm` opacity & `hol.reset-kernel-state` | Convention only | Shen lacks opaque module types, so `[thm H C]` opacity is enforced by convention (no constructor exported for user tactics; `hol.reset-kernel-state` is test-only). |

## Recent Soundness Fixes

1. **`hol.alpha-eq-env?` (`hol.alpha-lookup`)**: Tracks full typed variables `[var N T]` rather than bare names and rejects RHS shadowing collisions.
2. **`hol.subst-term-ty` / `hol.r-inst-type`**: Validates substitution entries via `hol.check-ty-subst` and alpha-renames bound variables when type instantiation would cause a free variable with the same name to collide with the binder's new type.
3. **`hol.r-new-type-def`**: Enforces closed predicates (`hol.fvars P = []`), predicate type-variable containment in `RepTy`, distinct `AbsName`/`RepName`, and registers both constants in `hol.*defs*`.
