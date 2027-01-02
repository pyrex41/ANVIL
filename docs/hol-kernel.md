# Pure-Shen HOL Kernel

ANVIL includes a standalone, pure-Shen LCF-style HOL Light kernel prototype alongside its main `ANVIL → Búri (HOL4 K14) → Shen/JIT` pipeline. Búri remains the external trust gate for closed-binary emission; this kernel explores proof-producing e-graph rewriting, linear arithmetic replay, and THORN trace checking directly inside Shen.

For datatypes, recursive functions and tactics on top of this kernel, see [hol-library.md](hol-library.md).

Run the test suite (115 checks, about 6 s):

```sh
nix develop --command make test-hol
```

## Files

| File | Role |
| --- | --- |
| [tools/hol-kernel.shen](../tools/hol-kernel.shen) | Closure-sealed 10-rule HOL Light kernel, lexical state, conservative definitions, tracked `hol.r-new-axiom`, derived classical logic, Peano induction schema, `nat` lemmas, and trace replayers. |
| [tools/hol-egraph.shen](../tools/hol-egraph.shen) | Cycle-safe proof-producing e-graph, congruence closure, BFS explanation extraction (`hol-eg.auto-eq`), ANVIL/THORN trace bridges, and linear `nat` equality replay (`hol-eg.replay-lia-eq`). |
| [tools/hol-numbers.shen](../tools/hol-numbers.shen) | Conservative `int`, `rat` (non-zero denominator subtype), `real` (Cauchy sequences), and `complex` constructions, plus analysis handles and `hol-num.rh-statement`. |
| [tools/hol-smt.shen](../tools/hol-smt.shen) | Zero-trust LCF replayer for `lib/smt-proof.shen` Farkas refutations, Gomory integer rounding cuts, and disjunction `split` trees over conservative `hol-num` integers (`int`). |
| [tests/hol.shen](../tests/hol.shen) | 115 positive and negative soundness checks (including forged `thm`, circularity, Cantor, capture, and axiom-count tests). |

## How it is structured

- **Sealed theorems:** `thm` values use a Morris-style zero-argument closure seal (`freeze`/`thaw`). Each theorem deposits `[Hyps Concl]` into a strictly lexical `Box` and returns `ok`, resetting `Box` on both normal and error exits. No sentinel token escapes to caller code, so forged `[thm ...]` lists and fake closures are rejected. *(Limitation: in dynamic Shen this is weaker than ML static abstract module types.)*
- **Lexical kernel state:** Defined constants, defined types, recorded axioms, and cached logic definitions live in a lexical `State` vector with read-only accessors (`hol.defined-consts`, `hol.defined-types`, `hol.axioms`, `hol.logic-cache-get`). Built-in constants (`=`, `0`, `suc`, `+`, `*`) and types (`bool`, `nat`, `fun`, `tyvar`) are pre-seeded. `hol.reset-kernel-state` is for tests only. A theorem opens only in the epoch that made it, so a reset invalidates earlier theorems.
- **Primitive rules:** The 10 HOL Light rules (`hol.r-refl`, `hol.r-trans`, `hol.r-mk-comb`, `hol.r-abs`, `hol.r-beta`, `hol.r-assume`, `hol.r-eq-mp`, `hol.r-deduct-antisym`, `hol.r-inst`, `hol.r-inst-type`), plus the Peano induction schema (`hol.r-induct-nat`) and conservative definition rules (`hol.r-new-def`, `hol.r-new-type-def`). Alpha-equivalence tracks full typed variables, and type instantiation renames binders to avoid capture.
- **Conservative definition guards:** `hol.r-new-def` rejects non-symbols, redefinitions, circular definitions, free term variables, and extra type variables. A definition may mention a name that is not defined yet, so the kernel records what each constant and type depends on and refuses any cycle, however long. `hol.r-new-type-def` also requires hypothesis-free inhabitation and distinct fresh `Abs`/`Rep` names. `hol.r-new-type-op` defines a type with parameters, such as `[list 'a]`, which must cover every type variable of the predicate.
- **Derived classical logic:** `hol-true`, `conj`, `==>`, `!`, `hol-false`, and `~` are introduced via `hol.r-new-def` and lazily cached by `hol.init-logic`. `hol.conj-intro`, `hol.conj-eliml`, `hol.conj-elimr`, `hol.r-disch`, `hol.r-mp`, `hol.forall-intro`, `hol.forall-elim`, `hol.efq`, `hol.not-intro`, `hol.not-elim`, and `hol.exists-intro` are all derived from primitives.
- **Conservative number tower:** Zero number-tower axioms:
  - `int`: Church pairs of `nat`.
  - `rat`: subtype of `int × int` satisfying `~ (int= (snd r) int-zero)`, witnessed by `(1, 1)` via `peano-suc-neq-zero`. `hol-num.ax-rat-*` carry explicit non-zero denominator hypotheses (auto-discharged for `int-one`).
  - `real`: subtype of `nat -> rat` satisfying constructive `cauchy-seq` (built with `nat-le`, `nat-lt`, `int-sq-lt`, `rat-close`, no subtraction or choice operator), witnessed by `(\n. rat-zero)`. `mk-real`, `real+`, `real*`, `real-neg`, and `real=` are defined via `hol.r-new-def`, and `hol-num.ax-real-*` carry explicit `cauchy-seq` hypotheses.
  - `complex`: Church pairs of `real`.
- **Proof-producing replay:**
  - `hol-eg.auto-eq` runs a bounded e-graph with pairwise congruence closure and cycle-safe BFS explanation extraction, then replays every step through `hol.replay-chain`.
  - `hol.replay-horn-proof` replays Horn-clause traces with eager validation of `[fact Id Thm]`.
  - `hol-eg.replay-rewrite-pairs`, `hol-eg.replay-rewrite-trace`, and `hol-eg.replay-thorn-trace` validate shape, continuity, empty hypotheses, and goal alpha-equivalence.
  - `hol-eg.prove-nat-linear-eq` and `hol-eg.replay-lia-eq` normalize linear `nat` terms (`0`, `suc`, `+`, numeral scalar `*`) and check sparse sorted `[row Const [[VarName Coeff] ...]]` certificates modeled on Shen/JIT’s `lib/smt-proof.shen`.

## Soundness bugs fixed in January 2027

Each of the first three gave `|- hol-false` with no hypotheses and no axioms, or allowed the standard paradox. `tests/hol.shen` has a regression test for every one.

- **Circular definitions through a second name.** `a := b` followed by `b := ~ a` was accepted, and likewise for two types.
- **Capture in substitution.** Renaming a bound variable could pick a name that the same substitution replaced. `hol.r-inst` with `x_p := x` turned `\x. x` into `\x_p. x`.
- **Theorems from before a reset** stayed valid, so a constant could be defined twice.
- **Equality at a wrong type**, `[const = [fun A [fun B bool]]]`, was read as an equation. No proof of false is known from this.

## Remaining axioms (`hol.axioms`)

Every remaining axiom goes through `hol.r-new-axiom` and is recorded in `hol.axioms`. No raw `[thm ...]` constructors remain anywhere in `tools/hol-*.shen`.

All 5 ad-hoc Peano axioms were replaced by HOL Light's foundational `[select infinity]` axioms (Slice V.1). `:nat` is conservatively carved from `:ind` via `hol.r-new-type-def`, Diaconescu's theorem derives excluded middle (`hol.prove-lem`), and `peano-suc-neq-zero`, `peano-suc-inj`, `hol.r-induct-nat`, and the `+`/`*` equations are pure theorems. `tools/hol-smt.shen` adds zero axioms (`smt-adds-no-axioms`).

| Axiom | Defined in | Meaning |
| --- | --- | --- |
| `select` | `tools/hol-kernel.shen` | HOL Light Hilbert choice: `!P x. P x ==> P (@ P)` |
| `infinity` | `tools/hol-kernel.shen` | HOL Light Axiom of Infinity on `:ind` |
| `eta` | `tools/hol-kernel.shen` | HOL Light extensionality: `!f. (\x. f x) = f`. Recorded only when used, as by `hol.init-theory` |
| `zeta-dirichlet` | `tools/hol-numbers.shen` | `1 < re s |- zeta s = c-tsum (zeta-series s)` |

In-process checking is wired into `anvil verify --hol-check` and `anvil forge --hol-check` (Slice V.3), passing across `factor`, `packet`, `tree`, and `futamura` with `axioms=[select infinity]`.
