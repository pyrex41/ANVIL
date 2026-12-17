# shen-thorn

`shen-thorn` runs problems written for [THORN](https://github.com/Shen-Language/shen-sources),
Mark Tarver’s theorem prover for Shen. It can also compile a problem into
a single executable. Anyone with a compatible machine can then run the
search without installing Shen.

## Getting started

On macOS (Apple silicon) or Linux (x86-64 or arm64), you’ll need Git,
Make, curl, tar and either `sha256sum` or `shasum`. The first build downloads
[Shen/JIT](https://github.com/tizoc/shen-jit) 0.21 and the Shen kernel
43.9 and checks both archives against the [pinned hashes](tools/deps.sh).

```sh
git clone https://github.com/pyrex41/shen-thorn.git
cd shen-thorn
make
export PATH="$PWD/build:$PATH"
shen-thorn prove examples/rail.shen
```

You should see `220 inferences` and a final `true`. The proof is in
`prf.txt`. Have a look before you run another query. THORN overwrites
that file every time, even when the next search fails.

## Reading the proof

You’re at Oak. There’s a train to Elm, where you can change for Pine.
You’d plan the journey starting at Oak. THORN works backwards from Pine.

Here’s [the whole problem](examples/rail.shen).

```shen
(thorn.defaults)
(thorn.depth 4)

(kb-> [[reachable oak]
       [rail oak elm]
       [rail elm pine]
       [all x [all y
         [[[rail x y] & [reachable x]] => [reachable y]]]]])

(<-kb [reachable pine])
```

`kb->` gives THORN three facts and a rule. The rule says that for any
two stations `x` and `y`, if there’s a train from `x` to `y` and you can
get to `x`, then you can get to `y`. The query `(<-kb [reachable pine])`
asks whether you can get to Pine.

Look at step 3 of `prf.txt`, where THORN first uses the rule.

```text
? (reachable pine)

> ((reachable X) <-- (rail Y X) (reachable Y))
```

THORN has renamed the variables. In the proof, `X` is the destination
and `Y` is the station you came from. Read `<--` as “if”.

Put Pine in place of `X`. The first thing to find is a train into Pine.
There’s only one in our timetable, `(rail elm pine)`, so `Y` must be Elm.
That leaves `(reachable elm)` to prove.

The same rule takes us back from Elm to Oak. This time the answer is
already in the database. Step 7 ends the proof with `(reachable oak)`.

Where did those 220 inferences go? The seven steps in the file record
the successful proof. The count includes earlier attempts at smaller
depths. Try stopping the search one level earlier.

```sh
sed 's/(thorn.depth 4)/(thorn.depth 3)/' examples/rail.shen > shallow.shen
shen-thorn prove shallow.shen
```

After 119 inferences you’ll see `[reachable pine] is unproved` and
`false`. The depth limit counts more than train rides. THORN adds
the number of conditions in a rule to the depth of each subgoal.
Our rule has two conditions. Applying it at Pine puts Elm at depth
two. Applying it at Elm puts Oak at depth four, just beyond the limit.

## Compiling a problem

```sh
shen-thorn compile --closed examples/rail.shen -o journey
./journey
cat prf.txt
```

You can copy `journey` to another machine with the same operating system
and architecture. It contains the prover and the prepared railway
database. Every time you run it, it searches for a proof from scratch.

While you’re editing the rules, stick with `prove`. Compilation starts
to pay when you run the same problem several times. For instance,
Schubert’s Steamroller took 80 ms of CPU time from source on an Apple M5.
A closed build cost 50 ms, followed by 41 ms for the first run and
about 40 ms per run thereafter. In that test the second run paid for
the build. The [measurements](docs/measurements.md) include all eight
problems, executable sizes and instructions for repeating the experiment.

To try Schubert’s problem yourself, use the copy that came with the kernel.

```sh
shen-thorn prove --cache .deps/kernel/lib/thorn/Problems/schubert.shen
```

The question is whether some animal eats another animal that eats
all grains. THORN answers `true` after 5,088,693 inferences.

## Using your own files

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
Recall how the answer for Pine changed with the depth limit. A cache
that remembered only “Pine failed” would miss the proof on the next
attempt. This is one reason the cache key includes the remaining depth.
Building those keys takes time, so caching is off by default.

A successful exit means the command ran. Check the verdict and any
diagnostics. THORN can print an error and return `false`. This experimental
build assumes one database, standard THORN helpers, no nested searches
and sufficient Prolog memory. It raises the default timeout from 5 to
1,000,000 seconds for repeatable tests. Use stock THORN if deadlines matter.

## Checking the compiler

THORN already compiles rules into Prolog predicates. `shen-thorn`
specializes some of that code. For example, it can skip building a call
that would immediately exceed the depth limit, while still counting
the inferences THORN would have made.

`make test` compares answers, inference counts and individual proofs
with stock THORN. It also generates small railway networks and checks
the answers independently by following the tracks **forward** from
the starting station. The tests need Python 3.9+ and a C compiler.

The [design notes](docs/design.md) explain when the compiler can take
these shortcuts. We haven’t proved that they preserve THORN’s behaviour
in every case. If you find a discrepancy, please include the smallest problem
you can reproduce, the command and the output.

## Credits and distribution

The compiler began in [Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28).
Thanks to Bruno Deferrari for Shen/JIT, the
[original problem generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746)
and review, and to Mark Tarver for Shen and THORN.

When distributing the CLI or compiled programs, include [LICENSE](LICENSE)
and the applicable notices from `.deps/jit/LICENSE*.txt` and
`.deps/kernel/lib/thorn/License.txt`.
