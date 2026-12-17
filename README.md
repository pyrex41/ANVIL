# shen-thorn

**Compile proofs. Preserve semantics. Accelerate search.**

Run a [THORN](https://github.com/Shen-Language/shen-sources) problem or
compile it into a standalone executable. The compiler prepares the database
once. The executable searches for proofs each time you run it.

## Quick start

On macOS arm64 or Linux x86-64 or arm64, install Make, curl, tar and
`sha256sum` or `shasum`. No Shen installation or runtime checkout is required.

```sh
git clone https://github.com/pyrex41/shen-thorn.git
cd shen-thorn
make
export PATH="$PWD/build:$PATH"
shen-thorn prove examples/chain.shen
shen-thorn compile examples/chain.shen -o solve
./solve
shen-thorn compile --closed examples/chain.shen -o solve-small
./solve-small
```

All three runs should print `118 inferences` and `true`. The example
starts from `p(a)` and follows two implications to prove `p(c)`.

```shen
(thorn.defaults)
(kb-> [[p a] [[p a] => [p b]] [[p b] => [p c]]])
(<-kb [p c])
```

The first build downloads checksum-pinned [Shen/JIT](https://github.com/tizoc/shen-jit)
0.21 and Shen kernel 43.9 releases into `.deps/`. The published standard
library executable stays untouched. You can copy `build/shen-thorn` to
your PATH. It and the programs it produces run on the same platform
without the build directory or source files.

## Using the compiler

```text
shen-thorn prove [--cache] FILE
shen-thorn compile [--closed] [--cache] FILE -o EXECUTABLE
```

- Use trusted files. Setup forms run during compilation and can execute
  arbitrary Shen code. Each query replaces `prf.txt` in the working
  directory. Use separate directories for simultaneous runs.
- `prove` loads the file immediately. An unproved query is a normal
  result. Check the printed verdict for the result.
- `compile` expects an untyped file ending with one or more top-level
  `(<-kb Goal)` forms. Query arguments are evaluated at launch. Use a
  fresh output filename. The readable-file checks cannot prevent races.
- `--closed` includes only reachable code. Use a fixed database and
  avoid runtime evaluation or arbitrary computed calls in goal constructors.
  Omit this flag for a full image or a problem without a database.
- `--cache` opts into automatic failure caching within each query.
  The default specializes eligible searches without caching failures.
  Repeated subgoals can benefit, but constructing keys also costs time.

This experimental tool assumes standard THORN helpers, one database,
no nested searches and ample Prolog memory. It sets the time allowance
to 1,000,000 seconds for reproducible inference counts. Use stock THORN
for deadline-sensitive work. See [design](docs/design.md) for eligibility
checks, inference accounting and memory bounds.

## Verification

`make test` additionally needs Python 3.9+ and a C compiler for the
Shen/JIT process adapter. The tests use stock THORN as the reference.

| Target | Checks |
| --- | --- |
| `make test-cli` | Run the copied CLI and launch all four compiled variants after removing their source |
| `make test-image` | Kernel problems, inference counts, unproved goals, numbered proofs, two cache audits and 100 differential cases |
| `make test-properties` | 72 generated cases including small memories and independently computed graph reachability, plus replay checks |
| `make bench` | Build cost, executable size and fresh process CPU times |

The proof comparison permits a constant generated-name offset per prefix
when the input is unambiguous. It requires exact bytes for ambiguous names.
Generated cases compare exit status, output and proof files across stock,
default, automatic and aggressive modes. A stock memory exhaustion or an
undefined generated predicate must be reproduced in all modes. Graph
problems must always finish successfully.

For larger seeded runs, build the adapter and use the shrinking generator.

```sh
make build/prover build/shen-process.so
python3 -B tests/bench/thorn_generate.py --seed 1 --trials 2500
python3 -B tests/bench/thorn_generate.py --seed 1 --trials 1500 --memory
python3 -B tests/bench/thorn_generate.py --seed 42 --trials 100 --graph
```

Use `--keep DIR` with a new directory to preserve inputs at a chosen
location. Recheck a trusted counterexample with
`python3 -B tests/bench/thorn_generate.py --replay DIR/shrunk.shen`.

## Origins and licensing

Extracted from [Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28)
at [13c5eca](https://github.com/pyrex41/shen-jit/commit/13c5eca21ee29ffe6ce2c75edf09e4a0cf5ba6ae).
Thanks to Bruno Deferrari for Shen/JIT, the [original generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746)
and review, and to Mark Tarver for Shen and THORN.

See [LICENSE](LICENSE). When redistributing the CLI or compiled programs,
include the applicable notices from `.deps/jit/LICENSE*.txt` and
`.deps/kernel/lib/thorn/License.txt` alongside this project's license.
