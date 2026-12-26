# Pure-Shen LCF-Style HOL Kernel

ANVIL includes a standalone, pure-Shen LCF-style HOL Light kernel prototype alongside its primary `ANVIL → Búri (HOL4 K14) → Shen/JIT` proof-carrying pipeline. Búri (HOL4 K14) remains the external trust gate for native closed-binary emission; the pure-Shen kernel explores proof-producing e-graph rewriting and THORN Horn-clause trace replay inside Shen itself.

## Files & Tests

| File | Role |
| --- | --- |
| [`tools/hol-kernel.shen`](../tools/hol-kernel.shen) | Morris-style closure-sealed HOL Light 10-rule kernel (zero leaked sentinels), lexical kernel state (`defs`, `types`, `axioms`, `logic`) with read-only accessors, conservative definitions with circularity and Cantor guards, tracked `hol.r-new-axiom` (`hol.axioms`), derived classical logic (`hol.conj-intro`, `hol.conj-eliml`, `hol.conj-elimr`, `hol.r-disch`, `hol.r-mp`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`), primitive Peano induction schema (`hol.r-induct-nat`), derived `nat` arithmetic lemmas, and e-graph / THORN certificate replayers. |
| [`tools/hol-egraph.shen`](../tools/hol-egraph.shen) | Cycle-safe proof-producing e-graph with pairwise congruence closure, BFS explanation extraction (`hol-eg.bfs-explain-visited`), `hol-eg.auto-eq`, and live ANVIL/THORN trace bridges (`hol-eg.kl-to-nat`, `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace`, `hol-eg.replay-thorn-trace`). |
| [`tools/hol-numbers.shen`](../tools/hol-numbers.shen) | Conservative Church-pair `r-new-type-def` / `r-new-def` constructions for `int`, `rat`, and `complex` (zero axioms), capture-safe binder selection, tracked axiomatic stubs for `real` Cauchy sequences and `zeta`, analysis handles, and `hol-num.rh-statement`. |
| [`tests/hol.shen`](../tests/hol.shen) | 65 soundness checks (positive proof checks, derived classical logic, conservative number-tower checks, capture-safety checks, live trace bridges, forged-`thm` rejection, circularity/Cantor rejection, and negative kernel-rejection tests). |

Run the test suite with:

```sh
nix develop --command make test-hol
```

## Trust & Evidence Boundary

| Component | Status | Notes |
| --- | --- | --- |
| `thm` opacity | Morris-style dynamic closure seal (zero leaked sentinels) | `Box`, `NoVal`, `State`, `MkThm`, and `OpenThm` are strictly lexical inside the kernel setup block. Every theorem is a zero-argument thunk that deposits `[Hyps Concl]` into `Box` and returns `ok` — no sentinel token is ever returned or passed to untrusted code, and `Box` is reset to `NoVal` on both normal and exceptional exits. (A 0-arg thunk avoids both leaking a secret token to a malicious closure and the `(/. Key [[] fake])` bypass that affects naive 1-arg nonce closures.) Forged lists (`[thm [] ...]`), atoms, fake thunks/closures, and calls with bogus arguments are all rejected. **Honest limitation:** in dynamic Shen, runtime closure sealing is strictly stronger than a bare `[thm H C]` convention, but still weaker than ML static abstract module types (arbitrary top-level redefinition or runtime introspection remains possible outside the kernel). |
| Kernel state (`defs`, `types`, `axioms`, `logic`) | Lexical `State` vector with read-only accessors | Stored inside the same lexical `let` block as `Box` (no writable global variables). Public accessors `hol.defined-consts`, `hol.defined-types`, `hol.axioms`, and `hol.logic-cache-get` are read-only. Built-in constants (`=`, `0`, `suc`, `+`, `*`) and built-in types (`bool`, `nat`, `real`, `fun`, `tyvar`) are pre-seeded on init and reset. `hol.def-*` and `hol.init-logic` update the cached `logic` slot privately inside the lexical block. |
| 10 primitive rules (`hol.r-refl`, `hol.r-trans`, `hol.r-mk-comb`, `hol.r-abs`, `hol.r-beta`, `hol.r-assume`, `hol.r-eq-mp`, `hol.r-deduct-antisym`, `hol.r-inst`, `hol.r-inst-type`) | Kernel primitive | Includes typed-variable `hol.alpha-eq-env?` with RHS-shadowing guard, `hol.check-subst`, `hol.check-ty-subst`, and capture-avoiding `hol.subst-term-ty`. |
| Primitive induction schema (`hol.r-induct-nat`) | Kernel primitive (induction schema) | Verifies `nat` target type, hypothesis-free base matching `P(0)`, and single-hypothesis step matching `P(S n)` up to `alpha-eq?`. |
| Conservative definitions (`hol.r-new-def`, `hol.r-new-type-def`) | Kernel primitive | `hol.r-new-def` enforces symbol names, freshness against defined & built-in constants, non-circularity (`Name` not in `hol.term-consts Rhs`), closed RHS, and type-variable containment. `hol.r-new-type-def` enforces symbol names, freshness against defined & built-in types/constants, distinct `AbsName`/`RepName`, hypothesis-free inhabitation theorems, closed monomorphic predicate and monomorphic `RepTy` (closes the Cantor exploit for 0-ary user types), and rejects circular occurrences of `AbsName`, `RepName`, or `TyName`. |
| Classical logic definitions & derived rules (`hol.def-true`, `hol.prove-true`, `hol.def-and`, `hol.def-imp`, `hol.def-forall`, `hol.def-false`, `hol.def-not`, `hol.init-logic`, `hol.conj-intro`, `hol.conj-eliml`, `hol.conj-elimr`, `hol.r-disch`, `hol.r-mp`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`) | Kernel-derived | All definitions are introduced via `hol.r-new-def` and lazily cached in lexical `State[3]` by `hol.init-logic` (calling `hol.def-*` directly also caches the theorem while still failing on duplicates). `hol.r-disch` and `hol.r-mp` are derived strictly from the 10 primitives and definitions, with no primitive shortcuts. |
| `nat` arithmetic lemmas (`hol.prove-add-right-zero`, `hol.prove-add-right-suc`, `hol.prove-add-comm`, `hol.prove-mul-right-zero`) | Kernel-derived (over `hol.r-induct-nat` + tracked `peano-*` axioms) | Derived via `hol.r-induct-nat` and equality rules over the 4 explicit Peano recursion axioms. |
| `int`, `rat`, and `complex` (`tools/hol-numbers.shen`) | Conservatively defined (0 extra axioms) | Built via `hol.r-new-type-def` over Church pairs and `hol.r-new-def`; all `hol-num.ax-int-*`, `hol-num.ax-rat-*`, `hol-num.ax-re-mk`, `hol-num.ax-im-mk`, `hol-num.ax-c-*`, `hol-num.prove-int-add-comm`, and `hol-num.prove-int-add-inv` are derived theorems. **Known debt:** `rat` currently uses the total pair predicate `(\r. hol-true)` pending a non-zero denominator quotient restriction once existential quantification is added. |
| E-graph, THORN, and ANVIL trace bridges (`hol.replay-chain`, `hol.replay-horn-proof`, `hol-eg.auto-eq`, `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace`, `hol-eg.replay-thorn-trace`) | Kernel-checked replay | `hol.replay-horn-step` eagerly validates `[fact Id Thm]` via `hol.thm-concl`. `hol-eg.replay-rewrite-trace` validates all step shapes before extracting endpoints. Empty, malformed, discontinuous, unjustified, hypothesis-bearing, or goal-mismatched traces are rejected. |
| `hol.reset-kernel-state` | Test-only helper | Resets lexical `State` back to built-in constants/types and empty axioms/logic cache. Invalidates any theorems created before the reset. |

## Tracked Axioms (`hol.axioms`)

Every remaining axiom passes through `hol.r-new-axiom`, which checks boolean types and records the axiom name in lexical `State[2]` (read via `hol.axioms`). No raw `[thm ...]` constructors remain anywhere in `tools/hol-*.shen`.

| Axiom name | File | Purpose |
| --- | --- | --- |
| `peano-add-zero` | `tools/hol-kernel.shen` (`hol.ax-add-zero`) | `0 + n = n` |
| `peano-add-suc` | `tools/hol-kernel.shen` (`hol.ax-add-suc`) | `S m + n = S (m + n)` |
| `peano-mul-zero` | `tools/hol-kernel.shen` (`hol.ax-mul-zero`) | `0 * n = 0` |
| `peano-mul-suc` | `tools/hol-kernel.shen` (`hol.ax-mul-suc`) | `S m * n = n + m * n` |
| `real-add` | `tools/hol-numbers.shen` (`hol-num.ax-real-add`) | Pointwise Cauchy-sequence addition |
| `real-mul` | `tools/hol-numbers.shen` (`hol-num.ax-real-mul`) | Pointwise Cauchy-sequence multiplication |
| `real-neg` | `tools/hol-numbers.shen` (`hol-num.ax-real-neg`) | Pointwise Cauchy-sequence negation |
| `real-eq` | `tools/hol-numbers.shen` (`hol-num.ax-real-eq`) | Cauchy equivalence relation defining `real=` |
| `zeta-dirichlet` | `tools/hol-numbers.shen` (`hol-num.ax-zeta-dirichlet`) | `1 < re s |- zeta s = c-tsum (zeta-series s)` |

## Soundness Hardening Summary

1. **Derived classical logic & `r-disch` / `r-mp`**: Replaced primitive `hol.r-disch` and `hol.r-mp` with pure derivations from the 10 primitives and `hol.r-new-def` definitions; added `hol.conj-intro`, `hol.conj-eliml`, `hol.conj-elimr`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`, and lazy `hol.init-logic` caching.
2. **Sealed `thm` representation (zero leaked sentinels)**: Morris 1973 dynamic closure sealing returning `ok` (never a sentinel token), resetting `Box` to `NoVal` on normal and error paths, and rejecting forged `[thm ...]` lists, atoms, fake thunks/closures, and calls with bogus arguments.
3. **Lexical kernel state & conservative-definition guards**: Moved `defs`, `types`, `axioms`, and `logic` into a lexical `State` vector with read-only accessors; pre-seeded built-in constants and types; added circularity checks in `hol.r-new-def` and `hol.r-new-type-def`; enforced monomorphic `RepTy` and `P` in `hol.r-new-type-def` to close the Cantor inconsistency.
4. **Conservative `int` / `rat` / `complex`, capture-safe binders, & explicit axiom tracking**: Migrated `int`, `rat`, and `complex` to `hol.r-new-type-def` (Church pairs) and `hol.r-new-def` with zero axioms; replaced hardcoded `n` binders in `hol-numbers.shen` with `hol.fresh-name`; routed the 9 remaining Peano/Cauchy/zeta axioms through `hol.r-new-axiom` (`hol.axioms`).
5. **Hardened replay & live ANVIL/THORN trace bridges**: Added `hol-eg.kl-to-nat`, `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace` (validating step shapes before `hd`/`tl`), `hol-eg.replay-thorn-trace`, and eager `[fact Id Thm]` validation in `hol.replay-horn-step`.
6. **Earlier fixes retained**: Typed-variable `hol.alpha-eq-env?` with RHS-shadowing guard, capture-avoiding `hol.subst-term-ty` / `hol.check-ty-subst`, and distinct-ctor checks in `hol.r-new-type-def`.
