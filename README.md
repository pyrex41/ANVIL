# shen-thorn

Run [THORN](https://github.com/Shen-Language/shen-sources), Mark Tarver’s
theorem prover for Shen, or compile a problem into a standalone executable.

## Try it

On macOS (Apple silicon) or Linux (x86-64 or arm64), you’ll need Git,
Make, curl, tar and either `sha256sum` or `shasum`.

```sh
git clone https://github.com/pyrex41/shen-thorn.git
cd shen-thorn
make
export PATH="$PWD/build:$PATH"
problems=.deps/kernel/lib/thorn/Problems
shen-thorn prove "$problems/schubert.shen"
```

`make` downloads and verifies Shen/JIT and the Shen kernel.

## Schubert’s Steamroller

Does some animal eat another animal that eats every kind of grain?

This is one of the problems that ships with Shen. Open
`schubert.shen` and you’ll see rules like these inside `kb->`.

```shen
[all x [[fox x] => [animal x]]]
[all x [all y [[[bird x] & [fox y]]  =>  [smaller x y]]]]
```

Every fox is an animal. Every bird is smaller than every fox.

The last line asks THORN to prove the claim.

```shen
(<-kb (steamroller))
```

THORN prints `true` after 5,088,693 inferences. Open `prf.txt` to
[follow the proof](docs/usage.md#reading-the-proof) before running
another query, which overwrites the file.

## Compile it

```sh
shen-thorn compile --closed "$problems/schubert.shen" -o steamroller
./steamroller
```

`steamroller` contains the rules and the prover. It runs the search each
time you launch it, even on a machine without Shen. The operating
system and architecture must match the build machine.

Only use trusted files. Both commands execute Shen code.

[User guide](docs/usage.md) · [How it works](docs/design.md) · [Benchmarks](docs/measurements.md)

## Credits and distribution

The compiler began in [Shen/JIT PR 28](https://github.com/tizoc/shen-jit/pull/28).
Thanks to Bruno Deferrari for Shen/JIT, the
[original problem generator](https://gist.github.com/tizoc/9a5bd1536a86c4f0c0d5edec562fc746)
and review, and to Mark Tarver for Shen and THORN.

When distributing the CLI or compiled programs, include [LICENSE](LICENSE)
and the applicable notices from `.deps/jit/LICENSE*.txt` and
`.deps/kernel/lib/thorn/License.txt`.
