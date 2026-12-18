# How much work does compilation save?

There are three costs to separate. Loading THORN itself takes time.
Reading a problem and turning its rules into predicates takes more.
Then the prover searches. A saved executable can avoid the first two
on later runs, but it still has to find the proof.

## ANVIL v0.3 Forged Closed Binaries & Phase Profile

Measured on macOS arm64 (`aarch64-darwin`) with Shen/JIT 0.21 and ShenOSKernel
43.9 using `build/anvil forge --closed --profile`:

| Example | `load` (ms) | `discover` (ms) | `supercompile` (ms) | Pre-save total (ms) | Closed Binary Size | Runtime Median (10 runs) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `examples/packet.shen` | 5.20 | 0.07 | 0.38 | 5.68 | 354.1 KB | 3.62 ms |
| `examples/futamura.shen` | 4.76 | 0.10 | 1.01 | 5.90 | 355.5 KB | 4.05 ms |
| `examples/factor.shen` | 4.25 | 0.08 | 0.70 | 5.04 | 355.7 KB | 3.74 ms |
| `examples/tree.shen` | 4.50 | 0.08 | 0.54 | 5.14 | 355.4 KB | ~3.7 ms |

Note: the first cold process launch of `build/anvil` incurs macOS Mach-O startup
overhead (~220 ms); subsequent warm `forge --closed` runs complete in ~14–16 ms
wall time including `save-closed`, and the resulting ~355 KB closed binaries run
in ~3.5–4.0 ms (essentially process startup). The full 14-test `tests/anvil.py`
end-to-end suite (KBC completion, `prop` shrinking, `egraph` extraction,
`defdata`/`defdata-mutual` induction, guarded laws, 150-instruction Futamura
specialization, mixed `solve --cache` with `anvil.memo.hits > 0`, and THORN proof
planning) completes in ~11 s including image rebuild.

## Historical `shen-thorn` Prover Compilation Baseline (`6f66b72`)

## How to reproduce the measurements

From the root of a built checkout, run the two commands separately.
The second opts into automatic failure caching.

```sh
make bench
python3 -B tests/bench/anvil_compile.py --cpu --rounds 4 --cache
```

The [driver](../tests/bench/anvil_compile.py) reads the problems from
`.deps/kernel/lib/thorn/Problems/`. It checks inference counts, unproved
goals and the final proof of each problem while timing it. Run
`make test-image` for the separate audit that retains **every** proof.

Recorded on 17 December 2026 at [6f66b72](https://github.com/pyrex41/shen-thorn/commit/6f66b7261c81f1519f89a7ae01f072443c090adf)
on an Apple M5 running macOS 27.2.1 arm64, with Shen/JIT 0.21 and kernel
43.9. Times are child user plus system CPU in milliseconds, including
startup and proof output. They do not measure elapsed time. Each sample
starts a fresh process. The driver rotates the execution order over four
rounds. Only the build and first launch are single observations.

| Column | What ran |
| --- | --- |
| `build_ms` | Prepare this problem and write the executable once. Excludes building the tool itself. |
| `bytes` | Size of that executable, including its runtime. |
| `first_ms` | First invocation of the program after removing the compiler's copy of the input. |
| `stock_ms` | Median for the standard library executable loading THORN, then reading and solving the problem. |
| `specialized_source_ms` | Median for the prepared prover reading and solving the same source. This is the path corresponding to `prove`. |
| `standalone_ms` | Median of subsequent launches of the compiled program. |

Compare the last two columns to decide whether to compile. The stock
column includes loading THORN from source on every run. Comparing it
with the other columns cannot isolate the effect of search optimizations.
The two source medians repeat across the full and closed
rows because the driver uses the same observations for both.
Pelletier has no fixed database, so only the full build applies.

## Reading a result

For Schubert's Steamroller, the full program occupied 4,819,336 bytes
and the closed program 684,112 bytes. Both proved the same proposition
in 5,088,693 inferences. The smaller file does not imply a proportionally
shorter search. The median launch times were 43.69 and 40.44 ms.

To estimate the cost of *n* runs of a closed program, add the build
time, the first launch, and *n − 1* times the median later launch.
Compare that with *n* times the median source run. The estimate assumes
you reuse the same executable. Editing the database requires another build.

The cache runs illustrate why caching is optional. For Meaning, the
median closed launch was 637.69 ms without caching and 285.89 ms with
it. For Set it was 19.37 and 29.28 ms respectively. These are observations
from separate runs. Even the unchanged stock column moved between runs.
A small difference warrants another measurement on the target machine.

## Default settings

```text
problem mode build_ms bytes first_ms stock_ms specialized_source_ms standalone_ms
pelletier full 7.89 3927320 13.07 34.43 13.74 11.12
set full 91.56 5972168 23.05 166.3 102.8 21.16
set closed 98.02 908336 19.67 166.3 102.8 19.37
L full 39.55 4366148 72.12 147.1 101.94 70.69
L closed 42.27 566468 59.99 147.1 101.94 59.41
schubert full 44.64 4819336 44.06 128.73 80.4 43.69
schubert closed 50.37 684112 41.28 128.73 80.4 40.44
ec full 19.36 4068312 110.81 182.52 141.77 114.26
ec closed 18.57 496496 108.49 182.52 141.77 107.18
groups full 22.91 4013644 6.64 36.54 13.77 5.99
groups closed 18.09 486736 4.51 36.54 13.77 3.91
dreadbury full 22.62 4188288 7.23 41.61 22.95 6.8
dreadbury closed 29.71 549332 4.99 41.61 22.95 4.97
meaning full 90.66 5587904 733.79 2106.02 773.65 706.28
meaning closed 94.88 847696 686.64 2106.02 773.65 637.69
```

## Automatic failure caching

```text
problem mode build_ms bytes first_ms stock_ms specialized_source_ms standalone_ms
pelletier full 14.07 3927320 19.61 50.24 22.88 16.49
set full 108.24 5980012 31.94 200.51 121.29 27.7
set closed 109.14 920380 22.49 200.51 121.29 29.28
L full 53.67 4375108 49.73 190.39 79.34 45.14
L closed 45.69 566004 45.38 190.39 79.34 38.4
schubert full 65.58 4827668 13.79 192.54 71.74 17.92
schubert closed 67.19 696644 14.1 192.54 71.74 17.54
ec full 27.55 4077272 79.05 228.61 91.33 67.31
ec closed 26.46 496020 83.31 228.61 91.33 67.62
groups full 20.28 4030012 8.71 39.06 16.07 6.91
groups closed 21.26 475004 5.58 39.06 16.07 4.68
dreadbury full 27.66 4192580 9.44 57.21 28.81 7.53
dreadbury closed 34.3 557808 6.4 57.21 28.81 6.14
meaning full 105.61 5594668 395.74 2097.51 394.62 315.46
meaning closed 119.48 858660 383.85 2097.51 394.62 285.89
```

## Looking for counterexamples

The bounded [property suite](../tests/bench/anvil_properties.py) runs
in CI. For longer investigations the same generator accepts a seed
and a trial count. The following are independent runs.

```sh
make build/prover build/shen-process.so
python3 -B tests/bench/anvil_generate.py --seed 1 --trials 2500
python3 -B tests/bench/anvil_generate.py --seed 1 --trials 1500 --memory
python3 -B tests/bench/anvil_generate.py --seed 42 --trials 100 --graph
```

The first run generates facts, Horn rules and first-order formulas.
The second also draws small Prolog memories to exercise exhaustion.
The third compares graph queries with forward reachability.
Each input runs under stock THORN, the default prover, automatic
caching and aggressive caching. The driver compares exit status,
output and numbered proof files. A stock timeout discards that input
and is reported separately. If stock finishes and a candidate times
out, the test fails.

For ordinary generated inputs the audit permits a stock error for
exhausted Prolog memory or a generated predicate with no definition
only when all modes reproduce it. A discarded tautology can leave such
a predicate behind. Graph tests require every query to finish.

The driver prints its output directory. Use `--keep DIR` to choose a
new one. On a failure the generator tries simpler choices and saves
the reduced problem as `shrunk.shen`. Replay that file with
`python3 -B tests/bench/anvil_generate.py --replay DIR/shrunk.shen`.
These files are executable Shen source. Review any example you receive
before running it.
