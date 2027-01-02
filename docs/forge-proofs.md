# Proofs of specialised functions

`anvil forge` specialises functions: it runs what it can beforehand and leaves
simpler code. After that it tries to prove, for each function it changed, that
the simpler code does what the original did. The [HOL kernel](hol-kernel.md)
checks the proof, so a mistake in the specialiser shows up as a missing proof.

```
$ anvil forge --closed examples/futamura.shen -e app-main -o app fast-pipeline run-loop exec-loop
[ANVIL] Proved fast-pipeline: same results and effects as before (assumes 0 = 0, 0 /= 5)
[ANVIL] Proved run-loop: same results and effects as before (assumes 0 + 10 is 10, 10 + 2 is 12, 10 + 3 is 13)
[ANVIL] Not proved: exec-loop (one body runs tl where the other runs hd)
```

"Not proved" means that no proof was found. It does not say the code is wrong.

| Flag | Effect |
| --- | --- |
| (none) | Try, and report each function. The program is saved either way |
| `--require-proofs` | Save nothing unless every changed function is proved |
| `--no-proofs` | Do not try |
| `--proof-seconds N` | Give up on a function after `N` seconds (10 by default) |

`--manifest FILE` records the outcomes under `proofs`.

## What is proved

Let `f` be one of the functions of a system, and replace its body by the
specialised one. Then every expression, in every environment and state, has the
same answer in both systems. The answer is the result and the final state, which
covers output, globals and errors, or that the run never ends. The theorems are
`replace-all` and `replace-calls` in `tools/anvil-proof-replace.shen`.

- For a function of one parameter this covers calls and uses of `f` as a value.
- For any other number of parameters it covers calls only, and the report says
  `calls of f`. Given some of its arguments, such a function makes a value with
  code inside it, and the two systems then hold different values.

Both bodies are run side by side on unknown arguments, and have to do the same
things in the same order. Loops are handled by induction on the number of calls.
What a loop stands for comes from the specialiser's own record. If that is wrong,
the proof fails. The old body is run among the old functions and the new body
among the new ones. Otherwise `f` could be replaced by a function that only
calls itself.

In a long program, large pieces of code and data stand under short names during
the proof, each defined in the kernel. The names are spelled out again in the
finished theorem, which is then compared with the code that went in.

## Laws about lists

A law such as `(rev (rev Xs)) = Xs` is used behind a check that `Xs` is a proper
list. The proof follows both branches:

1. Each list function in reach gets a model, a function on HOL's lists, made from
   its `defverified` clauses. That its code gives what the model says is proved by
   induction.
2. The laws are proved again, of the models, each by induction on one variable
   with those before it. What THORN found is not relied on.
3. Where a run waits for the check, the proof splits. Either the value is a proper
   list, and the models and laws give the answers of the calls, or it is not, and
   the original code runs.

A function that matches more than one argument or level, or puts anything but a
variable into a list, gets no model. A law that needs more than this induction is
not used. In both cases the function that uses the law is reported as not proved.

## What is assumed

- What `cons`, `hd`, `tl`, `cons?` and `=` do on lists and literals
  (`list-prims` in `tools/anvil-proof-run.shen`). Of the other primitives only
  that they are functions of their arguments and the state.
- Where a check for a proper list is used, also that only a pair is a `cons`, that
  functions and the like are not equal to `()`, and that any value equals itself
  (`value-prims` in `tools/anvil-proof-lists.shen`). The last is true of Shen/JIT
  even for not-a-number.
- The definitions of `append`, `do`, `not` and `empty?`, as the Shen kernel has them.
- The definitions of the functions in reach, as they are when `f` is
  specialised. Loops that the specialiser adds are taken to be there already.
- Facts about particular numbers, such as `10 + 3 is 13`. They are computed
  outside the kernel and listed in the report.

These are trusted and not proved: the model of KLambda in
`tools/anvil-proof-model.shen`, the translation into it and the other parts
named at the top of `tools/anvil-proof.shen`, the HOL kernel with its three
axioms, and the compiler that turns the specialised code into a program. Each
function is replaced on its own. That the theorems for several functions may be
put together is not proved.

## When there is no proof

- **The code uses an arithmetic law**, such as `a*b + a*c = a*(b+c)`, or any law
  with no check of the inputs ([laws.md](laws.md)).
- **The same steps are done in another order.** In `exec-loop` a `tl` is moved
  past an addition.
- **Specialised code is inside a function or `freeze` that is returned** or
  passed to an unknown function. Such values are compared by their code.
- **The code uses something the translation leaves out**: numbers that are not
  integers, or a function given too few or too many arguments.
- **It takes too long.** Time grows a little faster than the length of the fixed
  program. On one x86-64 machine, 200 instructions of a stack machine with output
  and tests took 2.3 seconds, 400 took 4.3 and 800 took 11.7, which is over the
  default limit. An interpreter that only adds and multiplies took 7.4 seconds for
  1,000.
- **What follows a test depends on how it came out.** Such code is gone over once
  for each result, which can double the work with each test. That is tried only
  after going over it once has failed, and for 1,000 steps.

## Files

| File | Contents |
| --- | --- |
| `tools/anvil-proof-model.shen` | KLambda and how it runs |
| `tools/anvil-proof-answer.shen` | The answer of a run without a bound on its calls |
| `tools/anvil-proof-replace.shen` | The theorems about replacing a function |
| `tools/anvil-proof-run.shen` | Runs two bodies side by side |
| `tools/anvil-proof-lists.shen` | Laws about proper lists |
| `tools/anvil-proof.shen` | Translates KLambda, proves one function, reports |
| `tests/forge-proofs.shen`, `tests/list-law-proofs.shen`, `tests/long-proofs.shen` | Right results are proved and altered ones refused |

`make test-proofs` runs the tests. They also check that the assumptions on lists
can be met, and that the theorems use no axioms but the kernel's three.

The model comes from the closed-profile proof in
[Yggdrasil](https://github.com/pyrex41/yggdrasil).
