# shen-thorn

`shen-thorn` runs [THORN](https://github.com/Shen-Language/shen-sources),
Mark Tarver’s first-order theorem prover for Shen. It can also compile
a problem into a standalone executable.

Suppose you want to prove that a passenger can travel from Oak to Pine.
You write down the railway connections and a rule for changing trains.
What do you send a colleague who wants to check your result?

- Send `prf.txt` so they can **read the proof**.
- Send the compiled program so they can **run the search again** without installing Shen.
- Send the Shen file so they can **change the assumptions** and ask a new question.

[Try it](#try-it) · [Read a proof](#reading-the-proof) · [How it works](#how-it-works) · [Timings](#when-does-compilation-pay) · [Manual](#command-reference)

## Try it

On **macOS arm64** or **Linux x86-64 or arm64**, you need Git, Make, curl,
tar and either `sha256sum` or `shasum`. The first build downloads and
verifies the checksums of the [Shen/JIT](https://github.com/tizoc/shen-jit) 0.21 and Shen
kernel 43.9 archives. No existing Shen installation is required.

```sh
git clone https://github.com/pyrex41/shen-thorn.git
cd shen-thorn
make
export PATH="$PWD/build:$PATH"
shen-thorn prove examples/rail.shen
```

Keep this shell open for the examples below. Each query replaces `prf.txt`
in the current directory. Only run or compile files you trust. They can
execute arbitrary Shen code.

Here is the entire [railway problem](examples/rail.shen).

**Oak → Elm → Pine**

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

The first two lines reset THORN’s settings and cap the search depth at
four. We’ll see why four matters in a moment.

Read `kb->` as **tell** and `<-kb` as **ask**. We tell THORN three facts.
We start at Oak. A train goes from Oak to Elm, and another goes from Elm
to Pine. Each connection goes in the direction written.

The last entry is a rule. For any stations `x` and `y`, if a train goes
from `x` to `y` **and** we can reach `x`, **then** we can reach `y`.
Each `all` introduces a variable. Read `&` as “and” and `=>` as “implies”.
The final line asks whether Pine is reachable.

Look for these lines among the timings.

```text
220 inferences, equality = false
depth = 4, complexity = -1, timeout = 1000000 secs
true
```

The last line answers the question. `equality = false` means that equality
rewriting was off for this search.

## Reading the proof

Open `prf.txt`. The first two steps, `revsk` and `hypdisj`, prepare
the question for proof search. Our question has no quantifiers and
only one claim, so it still reads `(reachable pine)` after both steps.
Step 3 is where the railway rule first appears.

```text
? (reachable pine)

> ((reachable X) <-- (rail Y X) (reachable Y))
```

Read `<--` as “if”. To prove the goal on the left, THORN must prove
both goals on the right. Here `X` is Pine. Which station could
`Y` be? Step 4 finds the incoming train from Elm. That leaves a smaller
version of the original question.

| Step | What THORN needs | How it gets it |
| --- | --- | --- |
| 3 | Reach Pine | Apply the rule |
| 4 | A train into Pine | The fact `[rail elm pine]` |
| 5 | Reach Elm | Apply the rule again |
| 6 | A train into Elm | The fact `[rail oak elm]` |
| 7 | Reach Oak | The starting fact `[reachable oak]` |

Why 220 inferences for a seven-step proof? The file records the successful
derivation. The counter also charges for work done while looking for it,
including earlier attempts with smaller search limits.

### Make the same question fail

Keep the facts and the question exactly as they are. Give the search one
less unit of depth.

```sh
sed 's/(thorn.depth 4)/(thorn.depth 3)/' examples/rail.shen > shallow.shen
shen-thorn prove shallow.shen
```

This time THORN reports `119 inferences`, `[reachable pine] is unproved`
and `false`. The trains still run. THORN charges each child of a rule
the number of conditions in its body. Our rule has two conditions and
we need it twice along the longest branch. That costs four units.

**Here `false` means the search ran out of depth.** Check the limit and
any diagnostics before drawing a conclusion about the statement itself.

## Make a program you can send

```sh
shen-thorn compile --closed examples/rail.shen -o journey
./journey
cat prf.txt
```

The first command builds the program. The second performs the search and
writes the proof. You can move `journey` to a compatible machine of the
same operating system and architecture. It needs neither the original
file nor a separate copy of `shen-thorn`. See [distribution](#distribution)
for the notices to include.

## How it works

THORN supplies the logic, the search procedure and the proof printer. It already turns a database into Prolog predicates.
Shen/JIT supplies the runtime and the ability to save a running Shen
system as an executable. This project connects those facilities and
specializes the code THORN generates.

**Preparation.** The compiler runs the setup forms, including `kb->`,
then saves the resulting database. It defers the trailing questions,
including any functions that construct them, until launch. Setup that
reads a file sees its contents at **compile time**. A query constructor
that reads it sees its contents at **run time**.

**Search.** THORN tries increasing depth limits. When a rule cannot fit
in the remaining depth, the specialized code can sometimes reject the
branch before constructing the next call. It still charges the inferences
the original path would have used. If it cannot establish the conditions
for a shortcut, it keeps the ordinary path.

**Optional reuse.** With `--cache`, THORN can remember that a search
exhausted all alternatives for a subgoal. The railway example shows why
the goal alone is an unsafe key. Reusing the failure at depth 3 for the
attempt at depth 4 would lose a valid proof. The key accounts for the
remaining depth, variable sharing, relevant hypotheses and available
Prolog memory. The table lasts for one query. Building keys can cost more
than repeating a cheap search.

The [design notes](docs/design.md) explain the checks behind each shortcut
and derive the bound used to decide when two calls have enough memory to
share a result.

## What counts as a correct result?

The reference is stock THORN running on the same Shen/JIT runtime.
For supported problems the objective is to preserve its answers,
inference counts, unproved goals and proofs. Two provers that agree on
`true` can still have found different derivations.

- The [proof audit](tests/bench/thorn_compile.py) saves a separate file
  for every query. It checks the source and compiled programs against
  stock THORN. It allows generated names to shift by a constant offset
  per prefix when the names are unambiguous. Otherwise it compares bytes.
- Both implementations could share a mistake. For railway problems we
  can also work out the answer without using THORN.
  The [generator](tests/bench/thorn_generate.shen) starts with the origin
  and follows edges forward for three passes. Any reachable station has
  a path without repeated stations, hence at most three edges. It checks
  every answer against this independently calculated set and repeats
  the first question to catch state leaking between searches.

These checks provide empirical evidence. A general proof that every
specialization preserves THORN's behaviour remains open.

## When does compilation pay?

For a single question, start with `prove`. Compiling becomes useful when
you want to distribute a program or run the same problem repeatedly.

Here are CPU milliseconds from one four-round run on an Apple M5,
macOS arm64, 17 December 2026, with failure caching off. “From source”
includes loading the problem into the prepared prover. The other times
separate the costs of a closed program. Source runs and later launches
are medians. Compilation and the first launch were measured once.

| Kernel problem | From source | Compile once | First launch | Later launch |
| --- | ---: | ---: | ---: | ---: |
| Groups | 13.77 | 18.09 | 4.51 | 3.91 |
| Schubert’s Steamroller | 80.40 | 50.37 | 41.28 | 40.44 |
| Meaning | 773.65 | 94.88 | 686.64 | 637.69 |

For Schubert, compiling and running once took **91.65 ms** against
**80.40 ms** from source. Using the median for a second launch gives
**132.09 ms** for two compiled runs against **160.80 ms** for two source
runs. At these timings the second run recovers the build cost.
[Full results and method](docs/measurements.md) include the stock baseline,
file sizes and the limits of this comparison.

## Command reference

```text
shen-thorn prove [--cache] FILE
shen-thorn compile [--closed] [--cache] FILE -o EXECUTABLE
```

| Choice | Use it when |
| --- | --- |
| `prove` | You are editing a problem and want the answer immediately. |
| `compile` | You want a full saved program, including support for runtime evaluation. |
| `compile --closed` | You have a fixed database and want a smaller program containing only reachable code. |
| `--cache` | Many branches repeat subgoals. Try it on your own workload and compare the timings. |

**Input.** For compilation, use an untyped Shen file with setup first
and one or more top-level `(<-kb Goal)` forms at the end.
Use the full compiler if there is no database
or if a goal constructor chooses arbitrary functions by name. Choose a
fresh output path and avoid concurrent writes to it.

**Output.** Each query replaces the previous proof, even when the new
goal is unproved. Use separate working directories for concurrent runs.
A completed search can exit successfully with a `false` verdict.
THORN can also print a search error and return `false`. Read the
diagnostic as well as the verdict.

**Limits.** Use one database, standard THORN helpers, no nested searches
and enough Prolog memory. This experimental build raises the default
time allowance from 5 to 1,000,000 seconds to make comparisons repeatable.
Use stock THORN when the time limit matters.

**More examples.** [The smallest example](examples/chain.shen) uses
only facts and implications without variables. After `make`, the kernel collection
is in `.deps/kernel/lib/thorn/Problems/`. To try a larger theorem, run

```sh
shen-thorn prove --cache .deps/kernel/lib/thorn/Problems/schubert.shen
```

Expect `true` after 5,088,693 inferences.

## Reproduce the tests

`make test` needs Python 3.9+ and a C compiler for the process adapter.
Run `make test-cli` for the examples and standalone executables,
`make test-image` for the proof audits and 100 differential cases, or
`make test-properties` for 72 generated problems, shrinking and replay.
See [measurements and reproduction](docs/measurements.md) for longer runs.

## Open questions

How often does failure caching pay for itself on problems outside the
kernel collection? Can the compiler justify each shortcut from the
generated clauses themselves as THORN evolves? A useful contribution
is a small problem that changes an answer, proof, inference count or
running cost, together with the command and platform that reproduce it.

## Distribution

The compiler began in [Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28).
Thanks to Bruno Deferrari for Shen/JIT, the
[original problem generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746)
and review, and to Mark Tarver for Shen and THORN.

See [LICENSE](LICENSE). When distributing the CLI or compiled programs,
include the applicable notices from `.deps/jit/LICENSE*.txt` and
`.deps/kernel/lib/thorn/License.txt` alongside this project's license.
