# When forge uses a law

`anvil.verify-law` and `anvil.declare` tell forge equations it may rewrite with.
Most are true only of some inputs. `(+ (* A B) (* A C)) = (* A (+ B C))` is true
of whole numbers, but not once answers are rounded: at `0.1 0.2 0.3` the two sides
are `0.05000000000000001` and `0.05`. `(rev (rev Xs)) = Xs` is true of proper lists;
on `[1 | 2]` the left side is an error.

So forge puts the law behind a check, with the original code as the other branch:

```text
(defun handle-frame (V)
  (if (handle-frame_proper-list? V)
      (hd V)
      (let W (rev (rev V)) (if (= W V) (hd V) (simple-error "frame corrupted")))))
```

## Which laws, and which check

- **A function's own clauses** (from `defverified`) need no check.
- **Arithmetic** with `+`, `-`, `*`, variables and whole-number literals. The
  cheaper form is used only if both are the same polynomial, which forge works out
  itself, whatever the law says. The check is that each variable is a whole number
  within a range, chosen so that no step of either form passes 2^53. Steps named
  by `let` and used once count as one expression. Forge looks for cheaper forms
  only if `+` or `*` is declared `ac`, `assoc` or `comm`, or is in a proved law.
- **Laws about proper lists**, proved with no premises, whose functions are all
  `defverified`, with every clause built from `[]`, `cons`, `append` and other such
  functions. The check walks the lists, and must be of the function's parameters.
- **Everything else** is left alone: laws about other datatypes, laws whose
  functions do arithmetic or compare elements, and laws used on a value that is
  not a parameter. So `fast-sum` in `examples/tree.shen` keeps its `mirror`.

A law is also left alone where its check would cost more than it saves, as in
`examples/factor.shen`. A range check counts as 4 additions, plus 3 for each
variable, and a multiplication as 2. A list check must save at least one call of a
list function that always runs. Measured on one x86-64 machine, per call, with about
0.8 ns of loop included:

| Code | Original | With the law |
|---|---|---|
| 16 additions of constants | 6.8 ns | 3.1 ns |
| 32 additions of constants | 11.5 ns | 3.2 ns |
| `handle-frame`, 100 elements | 18,958 ns | 84 ns |

Forge says for each function whether a law was used behind a check, or why not.

## `--assume-laws`

Uses every law with no check, as forge did before, and says so. Inputs the laws are
not true of can then give different results. A manifest records which in `law_mode`.

## What is trusted

For laws about lists, nothing new: forge proves in the HOL kernel that the code with
the check gives the same answers as the original, whatever THORN says of the law
([forge-proofs.md](forge-proofs.md)). If that proof is not found, the function is
reported as not proved, and rests on THORN and on `tools/anvil-guards.shen`.
So does code that uses an arithmetic law, which the proofs do not cover.
`tests/law_guards.py` compares specialised and original programs on random
arithmetic and on lists, with inputs at the edges of the ranges. `make test-list-proofs` tests the proofs.
