# Using shen-thorn

Run these examples from the [checkout](../README.md#try-it) with `build` on your PATH.

## Commands

```text
shen-thorn prove [--cache] FILE
shen-thorn compile [--closed] [--cache] FILE -o EXECUTABLE
```

Only use trusted files. Both commands run Shen code. In particular,
`compile` runs the setup in your file, including `kb->`. It saves the
questions for later, along with any code that constructs them.

For compilation, put one or more `(<-kb Goal)` forms at the end of an
untyped Shen file, each at the top level. Choose a fresh output name.
Use `--closed` for a smaller executable when the database is fixed.
Omit it if there’s no database or if the program needs to evaluate
code or choose arbitrary functions by name at run time.

`--cache` lets the prover remember failed searches within a query.
A goal that fails at one depth may succeed when THORN tries again
with more room. The cache therefore records the remaining depth.
Building those keys takes time, so caching is off by default.

A successful exit means the command ran. Check the verdict and any
diagnostics. THORN can print an error and return `false`. This experimental
build assumes one database, standard THORN helpers, no nested searches
and sufficient Prolog memory. It raises the default timeout from 5 to
1,000,000 seconds for repeatable tests. Use stock THORN if deadlines matter.

## Reading the proof

After running [Schubert’s Steamroller](../README.md#schuberts-steamroller),
look for this line in `prf.txt`.

```text
||> ((animal X) <-- (fox X))
```

Read it from left to right as “X is an animal if X is a fox.”
The next question, marked `?`, asks whether a particular individual
is a fox. THORN gives that individual a name such as `c7170` because
the source says only that a fox exists.

Try the same problem with a depth limit of three.

```sh
problems=.deps/kernel/lib/thorn/Problems
sed 's/(thorn.defaults)/(thorn.defaults) (thorn.depth 3)/' "$problems/schubert.shen" > shallow.shen
shen-thorn prove shallow.shen
```

THORN reports `is unproved` and prints `false` after 42,073 inferences.
The search stopped before it could find the proof.

## A shorter proof

The first problem in Shen’s `pelletier.shen` asks whether an implication
is equivalent to its contrapositive. If p implies q, does “not q” imply
“not p”, and vice versa?

```sh
head -n 4 .deps/kernel/lib/thorn/Problems/pelletier.shen > first.shen
shen-thorn prove first.shen
```

You should see `true` after 416 inferences. Running just the first
query leaves its proof in `prf.txt` for you to read.

## When to compile

While you’re editing the rules, stick with `prove`. Compilation starts
to pay when you run the same problem several times. For instance,
Schubert’s Steamroller took 80 ms of CPU time from source on an Apple M5.
A closed build cost 50 ms, followed by 41 ms for the first run and
about 40 ms per run thereafter. In that test the second run paid for
the build. The [measurements](measurements.md) include all eight
problems, executable sizes and instructions for repeating the experiment.

## Checking the compiler

THORN already compiles rules into Prolog predicates. `shen-thorn`
specializes some of that code. For example, it can skip building a call
that would immediately exceed the depth limit, while still counting
the inferences THORN would have made.

`make test` compares answers, inference counts and individual proofs
with stock THORN. It also generates small railway networks and checks
the answers independently by following the tracks **forward** from
the starting station. The tests need Python 3.9+ and a C compiler.

The [design notes](design.md) explain when the compiler can take
these shortcuts. We haven’t proved that they preserve THORN’s behaviour
in every case. If you find a discrepancy, please include the smallest problem
you can reproduce, the command and the output.
