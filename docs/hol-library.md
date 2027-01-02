# Datatypes, recursion and tactics in Shen

These files sit on top of the [kernel](hol-kernel.md) and let you state and
prove theorems about programs. They add no axioms of their own. None of this
code is trusted: a mistake in it can make a proof fail, but every theorem still
comes from the kernel's rules.

```shen
(hol.init-theory)
(hol.datatype ['a] [[list [nil] [cons 'a [list 'a]]]])

(hol.define ++ [[= [++ nil ys] ys]
                [= [++ [cons x xs] ys] [cons x [++ xs ys]]]])

(hol.theorem append-assoc
  [! xs ys zs [= [++ [++ xs ys] zs] [++ xs [++ ys zs]]]]
  [(fn hol.induct) (hol.auto [])])
```

A larger use is the closed-profile proof in `verification/closed/anvil` of
[Yggdrasil](https://github.com/pyrex41/yggdrasil), which was first written for
HOL4. `anvil forge` uses the library to [prove its own output](forge-proofs.md).

Run the tests and [two larger examples](../examples/hol-programs.shen), a
correct compiler and a proof that part of a program runs like the whole:

```sh
make test-hol-datatype
```

Load the files in this order, after `hol-kernel.shen`:

| File | Contents |
| --- | --- |
| [hol-tactics.shen](../tools/hol-tactics.shen) | Terms with type inference, printing, matching, the simplifier, tactics |
| [hol-theory.shen](../tools/hol-theory.shen) | Logic facts for the simplifier, `if`, pairs, new types |
| [hol-inductive.shen](../tools/hol-inductive.shen) | `hol.inductive` |
| [hol-datatype.shen](../tools/hol-datatype.shen) | `hol.datatype`, `hol.define`, `hol.induct` |
| [hol-data.shen](../tools/hol-data.shen) | Options, lists, tables and strings. Call `(hol.init-data)` instead of `hol.init-theory` |

## Terms and types

| Write | Meaning |
| --- | --- |
| `[f x y]`, `0`, `12`, `true` | application, numerals, truth |
| `[lam x y b]`, `[! x b]`, `[? x b]`, `[@ x b]` | function, for all, there is, choose |
| `[= a b]`, `[~ p]`, `[and p q r]`, `[or p q]`, `[==> p q r]`, `[if c a b]` | the connectives |
| `"abc"` | a string, with `hol-data.shen` loaded |
| `[: x nat]`, `[! [x nat] b]` | a type, where inference needs help |
| `nat`, `'a`, `[list 'a]`, `[nat -> nat -> bool]` | types |

A name is a variable unless a constant of that name is defined.

## Definitions

`(hol.datatype Params Types)` defines one type or several that refer to each
other. The simplifier learns that constructors are distinct and one-to-one.
`list.induct` and `list.cases` are saved.

`(hol.define Name Equations)` defines functions by recursion on one argument.
Each equation has one constructor, applied to variables, and recursive calls
are on that constructor's arguments. Other arguments may change. Functions over
types defined together are defined together. A missing constructor leaves the
value unspecified.

`(hol.inductive Params Relations Rules)` defines the smallest relations closed
under rules. For a first relation `r` it saves `r.rules`, `r.induct`,
`r.strong` and `r.cases`.

## Proofs

A script is a list of tactics. Each applies to every goal the last one left,
except `[cases Script ...]`, which has a script for each goal. If a goal is left
over, it is printed.

| Tactic | Effect |
| --- | --- |
| `(hol.auto Thms)` | Simplify, take everything apart, and repeat |
| `(hol.simp Thms)`, `(hol.rewrite Thms)` | Simplify the goal with the assumptions, or without |
| `(hol.simp-at H Thms)` | Simplify an assumption |
| `(fn hol.induct)`, `(hol.cases-on Term)` | Induction on the goal's first variable; cases on a term |
| `(hol.intros [x h])` | Name variables and hypotheses |
| `(hol.apply Fact)` | Use a fact whose conclusion is the goal |
| `(hol.forward New Fact [H ...])` | Use a fact on assumptions, giving a new one |
| `(hol.apply-to Fact [H ...])` | The same, after using the fact's first premises on assumptions |
| `(hol.chain Facts)` | Search backwards through facts and assumptions; proves the goal or fails |
| `(hol.have H Formula Script)` | Prove a step |
| `(hol.destruct H [a b])`, `(hol.exists Term)`, `(hol.by-cases H Formula)` | Take an assumption apart, give a witness, split on a formula |
| `(fn hol.split)`, `(fn hol.left)`, `(fn hol.right)`, `(hol.ext x)` | Prove a conjunction, one side of a disjunction, or equal functions |

A fact is the name of an assumption or saved theorem, or a theorem itself.
`(hol.print-thm (hol.thm Name))` shows one.

## Limits

- A type may not appear inside another type operator in its own definition, as
  in `[rose [list rose]]`. Define the list of roses beside it.
- Recursion is on direct parts only. For anything else, recurse on a bound, as
  `run` does in the examples.
- Patterns are one constructor deep.
- The simplifier has no decision procedure for arithmetic, and stops with an
  error after 20,000 steps in one proof.
- Extensional equality of functions uses HOL Light's `eta` axiom, so
  `hol.axioms` is `[eta select infinity]` after `hol.init-theory`. Those are
  HOL Light's three axioms.
