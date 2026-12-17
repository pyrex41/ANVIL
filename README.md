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
shen-thorn prove examples/rail.shen
```

`make` downloads and verifies Shen/JIT and the Shen kernel.

The example prints `true` after 220 inferences. The proof is in `prf.txt`.
Each query overwrites that file.

## Reading the proof

You’re at Oak. A train runs from Oak to Elm and another from Elm to Pine.
Can you get to Pine?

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

`kb->` supplies three facts and a rule. If you can reach a station,
you can reach any station with a direct train from there.

`<-kb` asks about Pine. THORN works backwards. The train into Pine
comes from Elm, so it needs to prove you can reach Elm. The train
into Elm comes from Oak, and `[reachable oak]` is already a fact.

In [rail.shen](examples/rail.shen), change `(thorn.depth 4)` to
`(thorn.depth 3)` and try again. THORN
returns `false`. The route is still there, but the search stops
[one level too soon](docs/usage.md#inside-the-railway-proof).

## Compile it

```sh
shen-thorn compile --closed examples/rail.shen -o journey
./journey
```

`journey` contains the rules and the prover. It runs the search each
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
