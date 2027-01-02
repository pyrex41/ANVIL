# How ANVIL works

For a worked example, start with [Schubert’s Steamroller](usage.md#reading-the-proof).
This page follows the implementation from building the database to
reusing a failed search.

## Compiling the database

The prover saves a copy of THORN's database compiler with hooks
at rule expansion and when Shen lowers a predicate to KLambda. The default specializes depth cuts, hypothesis scans
and groups of rules with matching heads. A query-local flag enables the
shortcuts that depend on validated predicate bindings, rule shapes and
search settings. Only a positive cache capacity installs failure lookup
wrappers. Explicit zero capacity selects the original compiler. The hooks preserve rule order and
charge the original logical inferences for work they skip. Unrecognised
forms retain their ordinary expansion. A second database uses the original
compiler and disables reuse.

The search compiler in `tools/anvil-memo.shen` examines the signed
clauses as the kernel groups them. If every body is empty and rewriting
is off, the general predicate compiler shares the prefix and leaves the
clause tail alone. There are no child calls to prune. The standalone
builder in `tools/anvil-program.shen` handles query extraction, dispatch
in closed programs and saving the executable. Both are loaded once when
building the prover.

The Prolog expansion normally gives a single rule whose arguments are
distinct variables. When it has the generated lock binding, no protected
forms and no free variables, the private compiler renames parameters
and nested binders in one traversal. It generates names in kernel order.
A lambda extends the environment for its body. A let evaluates its value
in the outer environment before the new binding takes effect. Other
definitions go through the kernel's ordinary lowering.

The general compiler shares the initial timeout, depth, complexity,
hypothesis and loop clauses across predicates. It builds their fallback
from the kernel's clause constructors. It also shares proof matching
for Horn facts with the same generated binding sequence. Sharing after
lowering preserves the order in which Shen allocates generated names.

## Choosing a predicate at query time

With at most 16 validated predicates the top-level goal can call one
directly at each depth. Larger databases keep the computed call so the
JIT need not compile a long chain of tests on first use. The query checks
each predicate's definition, arity and curried form. A change to any of
them sends the goal through the original computed call. Closed executables
discard cached lambda forms. When computed dispatch first asks `fn` to
recreate a missing form, it records that form for subsequent checks.
A form supplied by a theorem constructor never becomes the reference.

A query can also name a predicate absent from the database. THORN
tries that name only against hypotheses. It never becomes a dispatch
target. A name recorded before a tautology was discarded still counts
as a database predicate and needs a validated definition.

## Trying hypotheses and cutting branches

For eligible queries one pass tries same-sign hypotheses in
order and remembers the first opposite-sign loop. Only after exhausting
the hypotheses can that loop cut the search. The pass charges pending
hypothesis inferences before calling a continuation and defers loop
inferences until the loop test would run. A continuation that locks
the quiet display clause falls back to the ordinary loop test after
that clause unlocks. Horn rules share the depth test that precedes
construction of a continuation for an already exhausted branch.

When a rule head matches a literal, both a direct match and binding a
free argument lead to the same frozen continuation. A structured head
instead passes its matched parts to a lambda. Inside either continuation
the compiler checks the proof allocation and the first child’s depth
before skipping the branch. Consecutive rules with the same literal
can share the check. An argument mismatch, an aliased proof variable
or too little space for the skipped allocations keeps the ordinary path.

## Ruling out irrelevant equations

Each predicate checks the rewrite depth before building the list of
subterms. A shared function checks the index and passes the same list
to THORN when the index cannot rule out a match.

The rewrite shortcut needs a complete index of the outer constructors
on both sides of every equation. Each top-level equation fact contributes
two entries. If the database contains any further equality occurrences,
rules can derive equations the index cannot predict. Those searches still
use the depth and hypothesis checks, but ordinary THORN handles rewriting
within the depth limit. The shortcut also needs room for four proof
variables, the other side of the equation and the equality timeout
variable. When fewer than six slots remain it runs the original clauses.

## When can a failure be reused?

Suppose a rule asks for `A` and then `B`. If `A` succeeds but `B`
fails, the whole call may return failure. Recording that result as
“`A` failed” would be wrong. The continuation is the work that follows
a successful answer to `A`. The cache watches whether the search ever
entered that continuation.

With failure caching enabled explicitly, the prover can store a failure
for an eligible pure predicate in a query-local dictionary. The search
must exhaust its alternatives with the lock open and without calling the
continuation. Both the initial Horn checks and the child depth cut
need a temporary variable. When no slot remains, the original clauses
report exhaustion at the correct inference count. A cached failure
can also hide exhaustion if a later call has less room. The key therefore
includes the next free variable offset as well as remaining depth,
the signed goal and, for non-Horn searches, ordered hypotheses. It
numbers free variables by first occurrence across the key.

For non-Horn predicates without rewriting, offset zero denotes enough
space for the entire failed call. Real offsets start at two. Both the
store and lookup use this key only if the remaining depth and current
free space meet the same bound. Other calls keep their exact offset.
Only a free proof variable distinct from every variable in the signed
goal and hypotheses can take a hit. A failure that reached its caller’s
continuation cannot enter the table.

A probe is late when the search has used more than half its depth.
For non-Horn searches without rewriting, automatic late probing needs
a hit worth at least 256 inferences in the first 64 late probes to
continue. With late probes explicitly enabled, automatic capacity and
automatic predicate selection, any usable hit in that sample suffices.
The sample starts over for each query. This bounds repeated work on
long keys when late probes keep missing, while leaving earlier calls
eligible for reuse.

## Bounding live Prolog variables

A call that failed normally with plenty of space might run out of
memory on another attempt. Reusing the first failure would hide that
error. To omit the exact allocation offset from the key, we need an
upper bound on how many variable slots can be live at once. Below, a
ticket is one such slot.

Count all `shen.newpv` sites in the largest generated predicate before
installing wrappers. Each site in a clause can hold at most one ticket
in that activation. A failed alternative unwinds its tickets through
`shen.gc` before the next one runs. A successful subgoal may retain
its tickets while later siblings run, so count every sibling subtree.
Allow two more tickets per activation, one for the shared timeout
clause and one for a child just beyond the limit. The shortcut for
a single clause reserves only the matched sites plus that child ticket.
Multi-clause batches require Horn rules or rewriting. The hypothesis
list and its signed entries have known list spines, so the hypothesis
and loop scans never need to construct them from free variables.
The complexity limit is off and quiet display takes the cut before
the printing clause. Proof replay bypasses the cache.

At remaining depth *d*, let *N(d)* bound simultaneous predicate
activations within the limit. At zero only the current activation fits.
The kernel adds the body length *n* to the depth of every child. If
*n* exceeds *d*, the first child cuts. Otherwise the count is at most
*1 + n N(d − n)*. By induction *N(d) + 1 ≤ 2 (3/2)^d*. For one child
the extra unit fits since *d ≥ 1*. For two or more use *2 − n ≤ 0*
and *n ≤ (3/2)^n*. The compiler starts at twice the ticket allowance
and rounds each multiplication by 3/2 up to the next integer. It keeps
one depth and size pair for the database. Shrinking the vector later
can only disable sharing.

## Query lifetime and standalone programs

At query entry the prover checks the predicate bindings and search settings. A
discarded tautology can leave a predicate without a compiled definition.
A database with such a predicate skips cache installation.
It releases the dictionary on return or error. Successful answers
always run the original continuation.

The standalone compiler freezes the arguments of trailing queries before
saving. A closed build declares only database predicates with a function
binding as dispatch targets for the prover. This omits names left over
from discarded tautologies. This declaration does not cover arbitrary calls
inside a user-defined theorem constructor.

## Reproducible Nix packaging

`flake.nix` fetches and verifies the same pinned Shen/JIT v0.23 and
ShenOSKernel 43.9 tarballs as `tools/deps.sh` using `pkgs.fetchurl`, exposing
`packages.<system>.{shen-jit,shen-kernel,anvil,default}`, `apps`, `devShells`,
and sandboxed `checks.{build,test-anvil,test-cli}`. Because Shen/JIT saved
executables (`shen-jit-stlib`, `build/prover`, `build/anvil`) carry an
appended heap image trailer, the Nix derivations set `dontStrip = true`,
`dontPatchELF = true`, and `dontFixup = true` so the binary payload is never
rewritten. `Makefile` honours `JIT_DIR` and `KERNEL_DIR` overrides so Nix
builds and `nix develop` shells bypass `tools/deps.sh` while plain `make`
remains self-contained.

## ANVIL equational, verification, supercompilation & planning layers

Built on top of the specialized THORN image (`build/prover`), ANVIL loads six
additional modules alongside Shen/JIT’s native `prop` and `egraph` libraries:

- **`tools/anvil-maude.shen` & `tools/anvil-complete.shen`**: Maude-style
  `(B, E, R)` equational engine with AC/associative/commutative canonicalization,
  admissible Knuth-Bendix Ordering (KBO), bounded critical-pair completion,
  equational implication proving, and `prop`-backed counterexample shrinking
  (`anvil.fuzz-law`).
- **`tools/anvil-verify.shen`**: Extracts defining equations from total
  `defverified` Shen functions, discharges laws via equational normalization,
  bounded native `egraph` equality saturation (`anvil.try-egraph-eq`),
  structural list induction, or THORN fallback, and registers proved equations
  both as oriented rewrite rules and as safe bidirectional `egraph.rule` entries.
- **`tools/anvil-futamura.shen`**: Positive KLambda supercompiler with
  equality propagation across branches, homeomorphic embedding whistle,
  most-specific generalization (MSG), recursive call folding, and a native
  `egraph` pass (`anvil.egraph-optimize`) that saturates pure KLambda
  subexpressions and extracts minimum-cost ASTs (`anvil.kl-cost`) before
  re-folding and `shen-jit.save-closed`.
- **`tools/anvil-guards.shen`**: Uses laws behind a check of the inputs, with the
  original code as the fallback ([laws.md](laws.md)).
- **`tools/anvil-plan.shen` & `tools/anvil-planner.shen`**: Incremental
  lemma-chaining and Peano induction driver (`plan.begin`, `plan.lemma`,
  `plan.induct-nat`) plus an automated e-graph congruence and disjunctive
  case-splitting planner (`anvil.auto-prove-cases`) that prunes dead branches
  by backward DAG reachability before certifying each surviving lemma in THORN.
- **`tools/anvil-manifest.shen`**: Emits deterministic JSON build witness
  manifests (`--manifest FILE`) and per-phase timing breakdowns (`--profile`)
  recording `mode`, `source`, `target`, `entry`, `closed`, `fuzz_checks`,
  `defverified`, `verified_laws`, `law_mode`, `egraph_rule_count`, `targets` (with residual
  helper counts), and `profile_ms` prior to `shen-jit.save-closed`.

## Scoped Maude/Memo State Contract & Soundness Boundaries (v0.3)

- **Scoped rule/prover state (`anvil.with-rules`, `anvil.with-maude-state`)**:
  Local induction hypotheses, guarded law assumptions (`[Guard => Eq]`),
  interreduction, and THORN fallback runs save and restore `anvil.*rules*`,
  `anvil.*egraph-rules*`, `thorn.*rewrite?*`, `thorn.*predicates*`, and
  `anvil.memo.loaded` on both normal return and `trap-error` paths.
- **Stock mode isolation**: `anvil prove` and `anvil compile` leave
  `anvil.*maude-mode* = false`, so `anvil-memo.shen` executes its unchanged
  stock-equivalent paths with zero inference drift. Under `anvil solve [--cache]`,
  pure unit equations are completed into `anvil.*rules*` and stripped from mixed
  relational KBs (leaving `thorn.*rewrite?* = false`), while `anvil.scan.start`,
  `anvil.scan.run`, and `anvil.memo.check` normalize predicate arguments modulo
  `E ∪ B` before hypothesis matching and failure-cache lookup.
- **Call-graph auto-discovery**: When `[FN ...]` is omitted on `anvil forge`,
  `anvil.discover-targets` walks `(ps Entry)` in bottom-up post-order (including
  `(fn ...)` callbacks and cycle-guarded mutual recursion) excluding `Entry`,
  `(external shen)`, and system prefixes.
- **Algebraic datatypes & remaining soundness limits**: `defdata` and
  `defdata-mutual` drive pattern-matrix exhaustiveness checks in `defverified`
  and multi-constructor/mutual structural induction (`anvil.verify-mutual-laws`).
  `defverified` skips `where`-guarded clauses for rule extraction, `egraph`
  saturation is bounded (`6` iterations / `1000–2000` nodes) and requires
  non-nullary, concrete-headed LHS patterns with `vars(RHS) ⊆ vars(LHS)`, and
  induction rejects any branch where a `defverified` head remains unreduced on
  the induction constructor.

## Proof-carrying bundles, frontier & HOL kernel

- **Bundle emission (`tools/anvil-manifest.shen`, `tools/forge-verified.sh`)**:
  `--buri-bundle DIR` writes alpha-normalized (`V0`, `V1`, ...) `spec.kl`,
  `residual.kl`, `entry.kl`, a canonical S-expression hop chain `cert.kl`, and
  `certificate.json` with SHA-256 digests. Multi-profile e-graph extraction
  (`size`, `min-alloc`, `min-mul`) runs only when `--buri-bundle` is active, and
  helper optimization saves and restores the main target’s trace state. All
  internal log/trace accumulators use O(1) cons and reverse once on emit.
- **Candidate frontier (`tools/frontier.py`)**: Deduplicates candidates by
  `residual_kl_digest`, runs `lib/prop.shen` differential falsification and
  shrinking before invoking HOL4, records `SHEN_JIT_STATS=1` profiles, and
  computes Pareto frontiers excluding falsified candidates.
- **Pure-Shen HOL kernel (`tools/hol-*.shen`)**: A separate, closure-sealed
  LCF kernel prototype exploring proof-producing e-graph, THORN, and linear
  arithmetic replay inside Shen; see [hol-kernel.md](hol-kernel.md).
