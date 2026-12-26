# Pure-Shen LCF-Style HOL Kernel

ANVIL includes a standalone, pure-Shen LCF-style HOL Light kernel prototype alongside its primary `ANVIL → Búri (HOL4 K14) → Shen/JIT` proof-carrying pipeline. Búri (HOL4 K14) remains the external trust gate for native closed-binary emission; the pure-Shen kernel explores proof-producing e-graph rewriting, linear arithmetic certificate replay, and THORN Horn-clause trace replay inside Shen itself.

## Files & Tests

| File | Role |
| --- | --- |
| [`tools/hol-kernel.shen`](../tools/hol-kernel.shen) | Morris-style closure-sealed HOL Light 10-rule kernel (zero leaked sentinels), lexical kernel state (`defs`, `types`, `axioms`, `logic`) with read-only accessors, conservative definitions with circularity and Cantor guards, tracked `hol.r-new-axiom` (`hol.axioms`), derived classical logic (`hol.conj-intro`, `hol.conj-eliml`, `hol.conj-elimr`, `hol.r-disch`, `hol.r-mp`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`, `hol.not-intro`, `hol.not-elim`, `hol.exists-intro`), primitive Peano induction schema (`hol.r-induct-nat`), derived `nat` arithmetic lemmas (including `hol.prove-add-assoc`), and e-graph / THORN certificate replayers. |
| [`tools/hol-egraph.shen`](../tools/hol-egraph.shen) | Cycle-safe proof-producing e-graph with pairwise congruence closure, BFS explanation extraction (`hol-eg.bfs-explain-visited`), `hol-eg.auto-eq`, live ANVIL/THORN trace bridges (`hol-eg.kl-to-nat`, `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace`, `hol-eg.replay-thorn-trace`), and verified linear `nat` arithmetic equality/certificate replayer (`hol-eg.prove-nat-linear-eq`, `hol-eg.replay-lia-eq`, modeled on `shen-jit`'s `lib/smt-proof.shen` sparse sorted linear rows). |
| [`tools/hol-numbers.shen`](../tools/hol-numbers.shen) | Conservative `r-new-type-def` / `r-new-def` constructions for the entire number tower — `int` (Church pairs of `nat`), `rat` (non-zero denominator subtype `(\r. ~ (int= (snd r) int-zero))` of pairs of `int`), `real` (Cauchy-sequence subtype of `nat -> rat` using constructive `nat-le`/`nat-lt`/`int-sq-lt`/`rat-close`/`cauchy-seq`/`cauchy-equiv`), and `complex` (Church pairs of `real`) — with zero number-tower axioms, capture-safe binder selection, tracked `zeta-dirichlet` axiom, analysis handles, and `hol-num.rh-statement`. |
| [`tests/hol.shen`](../tests/hol.shen) | 78 soundness checks (positive proof checks, derived classical logic & existentials, `hol.prove-add-assoc`, verified LIA equality & row-certificate replay, conservative `int`/`rat`/`real`/`complex` checks, non-zero denominator subtype & zero-denominator rejection, exact remaining axiom count check, capture-safety checks, live trace bridges, forged-`thm` rejection, circularity/Cantor rejection, and negative kernel-rejection tests). |

Run the test suite with:

```sh
nix develop --command make test-hol
```

## Trust & Evidence Boundary

| Component | Status | Notes |
| --- | --- | --- |
| `thm` opacity | Morris-style dynamic closure seal (zero leaked sentinels) | `Box`, `NoVal`, `State`, `MkThm`, and `OpenThm` are strictly lexical inside the kernel setup block. Every theorem is a zero-argument thunk that deposits `[Hyps Concl]` into `Box` and returns `ok` — no sentinel token is ever returned or passed to untrusted code, and `Box` is reset to `NoVal` on both normal and exceptional exits. Forged lists (`[thm [] ...]`), atoms, fake thunks/closures, and calls with bogus arguments are all rejected. **Honest limitation:** in dynamic Shen, runtime closure sealing is strictly stronger than a bare `[thm H C]` convention, but still weaker than ML static abstract module types. |
| Kernel state (`defs`, `types`, `axioms`, `logic`) | Lexical `State` vector with read-only accessors | Stored inside the same lexical `let` block as `Box`. Built-in constants (`=`, `0`, `suc`, `+`, `*`) and built-in types (`bool`, `nat`, `fun`, `tyvar`) are pre-seeded on init and reset. `real` is no longer a built-in type; it is defined conservatively via `hol.r-new-type-def`. |
| 10 primitive rules (`hol.r-refl`, `hol.r-trans`, `hol.r-mk-comb`, `hol.r-abs`, `hol.r-beta`, `hol.r-assume`, `hol.r-eq-mp`, `hol.r-deduct-antisym`, `hol.r-inst`, `hol.r-inst-type`) | Kernel primitive | Includes typed-variable `hol.alpha-eq-env?` with RHS-shadowing guard, `hol.check-subst`, `hol.check-ty-subst`, and capture-avoiding `hol.subst-term-ty`. |
| Primitive induction schema (`hol.r-induct-nat`) | Kernel primitive (induction schema) | Verifies `nat` target type, hypothesis-free base matching `P(0)`, and single-hypothesis step matching `P(S n)` up to `alpha-eq?`. |
| Conservative definitions (`hol.r-new-def`, `hol.r-new-type-def`) | Kernel primitive | `hol.r-new-def` enforces symbol names, freshness against defined & built-in constants, non-circularity, closed RHS, and type-variable containment. `hol.r-new-type-def` enforces symbol names, freshness against defined & built-in types/constants, distinct `AbsName`/`RepName`, hypothesis-free inhabitation theorems, closed monomorphic predicate and monomorphic `RepTy` (closes the Cantor exploit for 0-ary user types), and rejects circular occurrences of `AbsName`, `RepName`, or `TyName`. |
| Classical logic definitions & derived rules (`hol.conj-*`, `hol.r-disch`, `hol.r-mp`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`, `hol.not-intro`, `hol.not-elim`, `hol.exists-intro`) | Kernel-derived | All definitions are introduced via `hol.r-new-def` and lazily cached in lexical `State[3]` by `hol.init-logic`. `hol.mk-exists` is derived as `~ (! x. ~ P)`. |
| `nat` arithmetic lemmas (`hol.prove-add-right-zero`, `hol.prove-add-right-suc`, `hol.prove-add-comm`, `hol.prove-add-assoc`, `hol.prove-mul-right-zero`) | Kernel-derived (over `hol.r-induct-nat` + tracked `peano-*` axioms) | Derived via `hol.r-induct-nat` and equality rules over the 5 explicit Peano axioms. |
| `int`, `rat`, `real`, and `complex` (`tools/hol-numbers.shen`) | Conservatively defined (0 extra number-tower axioms) | `int`: Church pairs of `nat`. `rat`: non-zero denominator subtype `(\r. ~ (int= (snd r) int-zero))` with witness `(int-one, int-one)` proved via `peano-suc-neq-zero`; `rat-neg` is defined via `r-new-def`; `hol-num.prove-rat-pred-zero-false` proves zero denominators are excluded; `hol-num.ax-rat-*` carry explicit non-zero denominator hypotheses (auto-discharged for `int-one`). `real`: Cauchy-sequence subtype of `nat -> rat` defined via `r-new-type-def` using constructive `nat-le`/`nat-lt`/`int-sq-lt`/`rat-close`/`cauchy-seq`/`cauchy-equiv` (no subtraction or choice operator) and witness `(\n. rat-zero)`; `mk-real`, `real+`, `real*`, `real-neg`, `real=` are defined via `r-new-def`, and `hol-num.ax-real-*` are derived theorems carrying explicit `cauchy-seq` hypotheses (eliminating all 4 previous `real-*` axioms). `complex`: Church pairs of `real`. |
| E-graph, THORN, LIA, and ANVIL trace bridges (`hol.replay-chain`, `hol.replay-horn-proof`, `hol-eg.auto-eq`, `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace`, `hol-eg.replay-thorn-trace`, `hol-eg.prove-nat-linear-eq`, `hol-eg.replay-lia-eq`) | Kernel-checked replay | `hol-eg.prove-nat-linear-eq` normalizes linear `nat` terms (`0`, `suc`, `+`, and numeral scalar multiplication `k * t`) into canonical right-associated sums using `hol.prove-add-comm`, `hol.prove-add-assoc`, `hol.prove-add-right-zero`, `hol.ax-add-zero`, `hol.ax-add-suc`, `hol.prove-add-right-suc`, `hol.ax-mul-zero`, and `hol.ax-mul-suc`. `hol-eg.replay-lia-eq` validates sparse sorted `[row Const [[VarName Coeff] ...]]` certificates (inspired by `shen-jit`'s `lib/smt-proof.shen`) and replays every accepted goal through the sealed HOL kernel. |
| `hol.reset-kernel-state` | Test-only helper | Resets lexical `State` back to built-in constants/types and empty axioms/logic cache. Invalidates any theorems created before the reset. |

## Tracked Axioms (`hol.axioms`)

Every remaining axiom passes through `hol.r-new-axiom`, which checks boolean types and records the axiom name in lexical `State[2]` (read via `hol.axioms`). No raw `[thm ...]` constructors remain anywhere in `tools/hol-*.shen`.

Remaining axiom count dropped from **9** to **6** (eliminating `real-add`, `real-mul`, `real-neg`, `real-eq`; adding `peano-suc-neq-zero`, which is independent of the 4 Peano recursion axioms):

| Axiom name | File | Purpose |
| --- | --- | --- |
| `peano-add-zero` | `tools/hol-kernel.shen` (`hol.ax-add-zero`) | `0 + n = n` |
| `peano-add-suc` | `tools/hol-kernel.shen` (`hol.ax-add-suc`) | `S m + n = S (m + n)` |
| `peano-mul-zero` | `tools/hol-kernel.shen` (`hol.ax-mul-zero`) | `0 * n = 0` |
| `peano-mul-suc` | `tools/hol-kernel.shen` (`hol.ax-mul-suc`) | `S m * n = n + m * n` |
| `peano-suc-neq-zero` | `tools/hol-kernel.shen` (`hol.ax-suc-neq-zero`) | `~ (S n = 0)` (used to prove `rat` witness `(1, 1)` has non-zero denominator) |
| `zeta-dirichlet` | `tools/hol-numbers.shen` (`hol-num.ax-zeta-dirichlet`) | `1 < re s |- zeta s = c-tsum (zeta-series s)` |

## Soundness Hardening Summary

1. **Non-zero denominator `rat` subtype**: Replaced the total pair predicate `(\r. hol-true)` with `(\r. ~ (int= (snd r) int-zero))`, inhabited by `(int-one, int-one)` proved via `peano-suc-neq-zero`, defined `rat-neg` via `hol.r-new-def`, and derived `hol-num.prove-rat-rep-nonzero`, `hol-num.prove-rat-pred-zero-false`, `hol-num.prove-rat-eq-refl`, and conditional `hol-num.ax-rat-*` theorems.
2. **Conservative `real` Cauchy-sequence definition**: Removed `real` from `hol.builtin-types`, defined `nat-le`, `nat-lt`, `int-sq-lt`, `rat-close`, `cauchy-seq`, `cauchy-equiv` via `hol.r-new-def`, proved `|- cauchy-seq (\n. rat-zero)` with zero axioms, defined `real` via `hol.r-new-type-def`, and defined `mk-real`, `real+`, `real*`, `real-neg`, `real=` via `hol.r-new-def`, eliminating `real-add`, `real-mul`, `real-neg`, and `real-eq` from `hol.axioms`.
3. **Derived `hol.prove-add-assoc`, `hol.not-intro`, `hol.not-elim`, `hol.exists-intro` & verified LIA replay**: Derived associativity by `hol.r-induct-nat` and added `hol-eg.prove-nat-linear-eq` / `hol-eg.replay-lia-eq` for kernel-checked linear `nat` equality normalization and sparse sorted `[row Const Terms]` certificate replay.
4. **Earlier fixes retained**: Morris 1973 closure-sealed theorems (zero leaked sentinels), lexical kernel state, circularity and Cantor guards in `r-new-def` / `r-new-type-def`, derived `r-disch` / `r-mp`, capture-safe binders, typed-variable `alpha-eq-env?`, and live ANVIL/THORN trace bridges.
