\\ Experimental only. In a fresh THORN test process after tests/anvil-setup.shen, load
\\ this file and run (anvil.memo.enable) before loading the problem unchanged.
\\ Configure a positive or auto capacity before loading to enable caching.
\\ Or use (anvil.memo.enable-with auto true auto) to allow late probes.
\\ Assumes standard THORN helpers, no reentrant queries and the test timeout.
\\ Pure non-Horn searches also cache failures with ordered hypotheses.
\\ A second kb-> disables reuse.
\\ Failure-only variant cache for a bounded unary search with a fixed Horn
\\ database, no rewriting and the test timeout. Reset before each query.
\\ Renumber free variables in first-use order across the entire key. This
\\ distinguishes [X X] from [X Y] without depending on allocation order.
\\ The newest variable is first. Count down from its number to recover
\\ first-use order without copying the prefix on each insertion.
(define anvil.memo.index
  V [V | _] N -> (shen.make-prolog-variable N)
  V [_ | Xs] N -> (anvil.memo.index V Xs (- N 1))
  V [] _ -> (let N (+ 1 (value anvil.memo.last))
                 _ (set anvil.memo.last N)
                 _ (set anvil.memo.vars [V | (value anvil.memo.vars)])
              (shen.make-prolog-variable N)))
\\ Keep a pair when both children already have their canonical identity.
(define anvil.memo.rename
  Term B -> (let X (shen.lazyderef Term B)
              (cond ((cons? X) (anvil.memo.pair X B))
                    ((shen.pvar? X) (anvil.memo.index X (value anvil.memo.vars) (value anvil.memo.last)))
                    (true X))))

\\ Walk list spines directly. Visit the head before the tail to assign
\\ variable numbers in first-use order. A variable can hide a list tail.
(define anvil.memo.pair
  X B -> (let A (shen.lazyderef (hd X) B)
              H (cond ((cons? A) (anvil.memo.pair A B))
                      ((shen.pvar? A) (anvil.memo.index A (value anvil.memo.vars) (value anvil.memo.last)))
                      (true A))
              D (tl X)
              T (cond ((cons? D) (anvil.memo.pair D B))
                      ((shen.pvar? D) (anvil.memo.rename D B))
                      (true D))
            (if (and (shen-jit.same? H (hd X)) (shen-jit.same? T D)) X (cons H T))))

(set anvil.memo.depth-option auto)
(set anvil.memo.late-option auto)
(set anvil.memo.capacity 0)
(set anvil.memo.hits 0)

(define anvil.memo.depth-limit
  Default -> (let N (value anvil.memo.depth-option) (if (= N auto) Default N)))

\\ Each automatic non-Horn wrapper has its own slot. Zero is reserved
\\ for explicit selections and rewriting, which always keep probing.
(set anvil.scan.slots 0)

\\ With automatic sizing, even aggressive searches can stop building
\\ late keys after a run of misses. Respect fixed sizes and named probes.
(define anvil.scan.sample?
  auto -> (not (value thorn.*rewrite?*))
  true -> (and (value anvil.memo.auto-capacity) (= auto (value anvil.memo.predicates))
               (not (value thorn.*rewrite?*)))
  false -> false)

(define anvil.memo.reset
  -> (do (set anvil.scan.sample (if (anvil.scan.sample? (value anvil.memo.late-option)) 64 0))
         (set anvil.scan.late true)
         (if (> (value anvil.scan.slots) 0)
             (set anvil.scan.budgets (shen-jit.filled-vector (+ 1 (value anvil.scan.slots)) 16)) skip)
         (set anvil.scan.next [])
         (set anvil.memo.reuse false) (set anvil.memo.minimum (value anvil.memo.limit))
         (set anvil.memo.cache (shen.dict 1024)) (set anvil.memo.calls 0) (set anvil.memo.hits 0) (set anvil.memo.saved 0)))
(define anvil.memo.call
  S T H D M R B L K C -> (let F (value anvil.memo.orig) (F S T H D M R B L K C)))

\\ A false return after calling C may be C's failure. Only remember a
\\ failure that never reached C, with the lock open on return.
(define anvil.memo.miss
  S T H D M R B L K C Key ->
    (let Start (inferences)
         Hit (address-> (absvector 1) 0 false)
         A (anvil.memo.call S T H D M R B L K
             (freeze (do (address-> Hit 0 true) (thaw C))))
         _ (if (and (= A false) (not (<-address Hit 0)) (shen.unlocked? L)
                     (< (shen.dict-count (value anvil.memo.cache)) (value anvil.memo.capacity)))
               (shen.dict-> (value anvil.memo.cache) Key (- (inferences) Start)) 0)
      A))
(define anvil.memo.hit
  N -> (do (set anvil.memo.hits (+ 1 (value anvil.memo.hits)))
           (set anvil.memo.saved (+ N (value anvil.memo.saved)))
           (set shen.*infs* (+ N (inferences))) false))
\\ Root hits across equivalent depth limits say nothing about reuse
\\ inside a search. After a cold start, skip the cheapest depth band.
(define anvil.maude.active?
  -> (and (value anvil.*maude-mode*)
          (or (cons? (value anvil.*rules*))
              (cons? (value anvil.*ac-ops*))
              (cons? (value anvil.*assoc-ops*))
              (cons? (value anvil.*comm-ops*)))))

(define anvil.maude.norm-args
  [] _ -> []
  [A | As] B -> [(anvil.normalize A B) | (anvil.maude.norm-args As B)])

(define anvil.memo.check
  S T H D M R B L K C -> (anvil.memo.call S T H D M R B L K C)
    where (< (- M D) (value anvil.memo.minimum))
  S T H D M R B L K C ->
    (let Calls (set anvil.memo.calls (+ 1 (value anvil.memo.calls)))
         _ (if (and (= Calls 65) (not (value anvil.memo.reuse)))
               (set anvil.memo.minimum (+ (value anvil.memo.limit) (value anvil.memo.step))) skip)
         _ (set anvil.memo.vars [])
         _ (set anvil.memo.last 1)
         Step (value anvil.memo.step)
         Budget (if (= Step 1) (- M D) (shen-jit.quotient (- M D) Step))
         NormT (if (anvil.maude.active?) (anvil.normalize T B) T)
         Key [(<-address B 1) Budget (anvil.memo.rename S B) (anvil.memo.rename NormT B) (anvil.memo.rename H B)]
         Found (shen-jit.dict-find (value anvil.memo.cache) Key)
      (if (element? (shen.lazyderef R B) (value anvil.memo.vars))
          (anvil.memo.call S NormT H D M R B L K C)
          (if (cons? Found)
              (do (if (> D 0) (set anvil.memo.reuse true) skip) (anvil.memo.hit (tl Found)))
              (anvil.memo.miss S NormT H D M R B L K C Key)))))

\\ Reuse the old machine code for small calls. For larger budgets only consider a fresh
\\ proof slot independent of the inputs. Replay always takes the old path.
(define anvil.memo.wrap
  [defun F [S T H D M R B L K C] _] ->
    (let Limit (value anvil.memo.limit)
         Args [S T H D M R B L K C]
      (eval-kl [defun F Args
                [if [and [>= [- M D] Limit]
                         [and [shen.unlocked? L]
                              [and [not [value thorn.*show?*]]
                                   [and [not [value thorn.*rewrite?*]]
                                        [and [not [= [value anvil.memo.cache] []]]
                                             [shen.pvar? [shen.lazyderef R B]]]]]]]
                    [anvil.memo.check | Args] [anvil.memo.call | Args]]])))

\\ The direct benchmark supplies pure Horn rules with one unary relation.
\\ Check the database shape before patching any definition.
(define anvil.memo.prepare
  [F] Limit ->
    (if (and (value thorn.*Horn?*) (not (value thorn.*rewrite?*))
             (= -1 (value thorn.*complexity*)) (= (arity F) 10))
        (do (set anvil.memo.orig (shen-jit.function F))
            (set anvil.memo.limit Limit)
            (set anvil.memo.target F))
        (error "unsupported Horn search"))
  _ _ -> (error "expected a single predicate"))

\\ prep-body adds the clause body length to the depth of every child.
\\ With one predicate, every path therefore costs a multiple of the
\\ gcd of the nonempty body lengths. Facts never descend.
(define anvil.memo.gcd
  A 0 -> A
  A B -> (anvil.memo.gcd B (shen-jit.remainder A B)))

(define anvil.memo.stride
  _ 1 _ -> 1
  _ N [] -> (if (= N 0) 1 N)
  F N [[[F | _] <-- | Goals] | Rest] ->
    (anvil.memo.stride F (anvil.memo.gcd N (length Goals)) Rest)
  _ _ _ -> 1)

\\ Direct installation after compilation has no clause evidence.
(set anvil.memo.step 1)

\\ kb-> compiles all groups before evaluating any of them. Facts
\\ have no children to prune. Rewriting can still add recursive calls.
(define anvil.memo.group
  Clauses -> (let Code (thorn.compile-contrapositives Clauses)
                  F (hd (tl Code))
                  _ (if (and (value anvil.scan.facts)
                             (not (every? (/. C (= [] (tl (tl C)))) Clauses)))
                        (set anvil.scan.facts false) skip)
                  _ (if (= [F] (remove thorn.eq (value thorn.*predicates*)))
                        (set anvil.memo.step (anvil.memo.stride F 0 Clauses)) skip)
               Code))

(define anvil.memo.select
  -> (let _ (if (trap-error (do (value anvil.memo.search) true) (/. E false))
                 (error "already installed") skip)
          Limit (anvil.memo.depth-limit (shen-jit.quotient (value thorn.*depth*) 2))
          _ (anvil.memo.prepare (remove thorn.eq (value thorn.*predicates*)) Limit)
          _ (set anvil.memo.search (shen-jit.function <-kb))
          _ (set anvil.memo.cache [])
       (eval-kl (protect [defun <-kb [P] [anvil.memo.query P]]))))

\\ Scope the table to one top-level search, even when a caller loads a
\\ series of queries against the same compiled definitions.
(define anvil.memo.release
  -> (do (set anvil.scan.active false) (set anvil.scan.next []) (set anvil.memo.vars []) (set anvil.memo.cache [])))

\\ Restrict automatic use to finite symbolic terms and closed pure rule syntax.
\\ In particular, procedure calls, equality and typed quantifiers are excluded.
(define anvil.memo.term?
  [] -> true
  [X | Y] -> (and (anvil.memo.term? X) (anvil.memo.term? Y))
  X -> (and (symbol? X) (not (element? X [call = :]))))

(define anvil.memo.form?
  [all X P] F -> (and (symbol? X) (anvil.memo.form? P F))
  [P Op Q] F -> (and (element? Op [& => <=>]) (anvil.memo.form? P F) (anvil.memo.form? Q F))
  [F X] F -> (anvil.memo.term? X)
  _ _ -> false)

(define anvil.memo.rules?
  [] _ -> true
  [P | Ps] F -> (and (anvil.memo.form? P F) (anvil.memo.rules? Ps F))
  _ _ -> false)

(define anvil.memo.mode?
  -> (and (value thorn.*Horn?*) (not (value thorn.*rewrite?*))
          (= -1 (value thorn.*complexity*)) (= 1000000 (value thorn.*time-allowed*))))

(define anvil.memo.candidate?
  [F] Ps -> (and (not (element? F [call return is when all exists ~]))
                 (anvil.memo.mode?) (= (arity F) 10) (anvil.memo.rules? Ps F))
  _ _ -> false)

\\ The child probes its timeout with one temporary variable. Its
\\ depth cut releases the lock but leaves the child key in slot two.
(define anvil.scan.cut?
  D N M B L K ->
    (if (and (value anvil.scan.active) (> (+ D N) M)
             (< (<-address B 1) (value shen.*prolog-memory*))
             (not (value thorn.*show?*)) (not (thorn.timeout?)))
        (do (shen.newpv B) (shen.gc B false)
            (address-> L 2 (+ K 1))
            (set shen.*infs* (+ 3 (inferences))) true) false))

\\ In a Horn clause New is fresh. Binding it to H cannot fail. If
\\ the first child would immediately hit its depth cut, charge show
\\ and the child's timeout and depth clauses without building the child
\\ arguments. Keep the original allocations for proof numbering.
(define anvil.memo.cutoff
  [cons F _] H [is New H B L K [freeze [F _ _ New [+ N [shen.deref D B]] M _ B L K _]]] Body ->
    [if [anvil.scan.cut? D N M B L K] false Body]
    where (and (number? N) (> N 0))
  _ _ _ Body -> Body)

\\ Separate the standard timeout, depth, complexity, hypothesis and loop
\\ clauses. Preserve their result on the slow path, including a proof.
(define anvil.memo.split
  [Tag] [let X Call [if [= X false] Rest X]] -> [Call Rest] where (> (occurrences Tag Call) 0)
  [Tag | Tags] [let X Call [if [= X false] Rest X]] ->
    (let Parts (anvil.memo.split Tags Rest)
      [[let X Call [if [= X false] (hd Parts) X]] (hd (tl Parts))])
    where (> (occurrences Tag Call) 0))

(define anvil.memo.skip?
  H D M R B L ->
    (and (value anvil.scan.active) (shen.unlocked? L)
         (not (value thorn.*show?*)) (= (value thorn.*complexity*) -1)
         (= (shen.lazyderef H B) []) (shen.pvar? (shen.lazyderef R B))
         (number? D) (number? M) (<= D M)
         (< (<-address B 1) (value shen.*prolog-memory*)) (not (thorn.timeout?))))

\\ Five failed clauses plus one call each to over-complex? and show.
\\ With no hypotheses neither ishyp nor loop? matches a clause head.
(define anvil.memo.share
  [define F S T H D M R B L K C Arrow [let K Inc Body]] ->
    (let Parts (anvil.memo.split [thorn.timeout? > thorn.over-complex? thorn.ishyp thorn.loop?] Body)
         X (gensym (protect V))
         Test [anvil.memo.skip? H D M R B L]
         Fast [do [set shen.*infs* [+ 7 [inferences]]] false]
         Tail (anvil.scan.batch (anvil.scan.prune (hd (tl Parts)) D M)
                                S B L R D M [] [0 0 0] [0 0 0])
      [define F S T H D M R B L K C Arrow
        [let K Inc [let X [if Test Fast (hd Parts)] [if [= X false] Tail X]]]]))

(define anvil.memo.source?
  [F] [defprolog F | _] Ps -> (anvil.memo.rules? Ps F)
  _ _ _ -> false)

\\ Visit signed hypotheses in order. I counts pending ishyp inferences.
\\ Charge them before entering a continuation, since it can inspect or
\\ reset the counter. is! and bind! unwind together on failure.
\\ N counts the later loop? clause and its scan. An opposite match
\\ stops that count, but a later hypothesis can still prove the goal.
\\ Apply the cut only after exhausting the hypothesis alternatives.
(define anvil.scan.walk
  F S Args H R B L K C I N Cut ->
    (let Xs (shen.lazyderef H B)
      (if (= Xs [])
          (do (anvil.rw.done (+ I N)) (if Cut (shen.lock K L) (do (address-> L 2 (+ K 1)) false)))
          (let Row (hd Xs)
               Same (= S (hd (tl Row)))
               Match (and Same (= F (hd Row)))
               Result (if Match
                          (do (anvil.rw.done (+ I 1))
                              (shen.bind! R [thorn.hyp] B (freeze (is! Args (tl (tl Row)) B L K C))))
                          false)
            (if (or (not Match) (and (= Result false) (shen.unlocked? L)))
                (let Loop (or Cut (and (not Same) (= F (hd Row)) (shen-jit.deref= Args (tl (tl Row)) B)))
                  (anvil.scan.walk F S Args (tl Xs) R B L K C
                    (if Match 1 (+ I 2))
                    (if Cut N (+ N (if (or Same Loop) 1 2))) Loop))
                Result)))))

(define anvil.scan.count
  V B N -> (let H (shen.lazyderef (hd V) B)
                M (if (cons? H) (anvil.scan.count H B N) (+ N 1))
                T (shen.lazyderef (tl V) B)
             (if (cons? T) (anvil.scan.count T B M) (+ M 1))))

(define anvil.scan.check
  S D M R B L ->
    (and (shen.unlocked? L) (not (value thorn.*show?*))
         (shen.pvar? (shen.lazyderef R B)) (boolean? S)
         (number? D) (number? M) (<= D M)
         (= (value thorn.*time-allowed*) 1000000)
         (< (<-address B 1) (value shen.*prolog-memory*)) (not (thorn.timeout?))))

\\ Four calls through the complexity test, two for the hypothesis
\\ clause and quiet show, then one for the loop clause. Both the
\\ unlimited complexity cut and a failed show leave key K+1 behind.
\\ If the continuation locked that key, show would unlock and fall
\\ through to the loop clause. Let the kernel finish that rare case.
(define anvil.scan.prefix
  F S H R B L K T C ->
    (let N (value thorn.*complexity*)
      (cond ((and (not (= N -1)) (> (anvil.scan.count T B 1) N))
             (do (shen.newpv B) (shen.gc B false) (shen.lock K L) (anvil.rw.done 4) false))
            ((= H []) (do (address-> L 2 (+ K 1)) (anvil.rw.done 7) false))
            (true
             (let _ (if (= N -1) (address-> L 2 (+ K 1)) skip)
                  Result (anvil.scan.walk F S T H (shen.lazyderef R B) B L K C 6 1 false)
               (if (and (= Result false) (shen.locked? L) (shen.fits? (+ K 1) L))
                   (do (shen.unlock L (+ K 1)) (shen.incinfs)
                       (thorn.loop? [F S | T] H B L K (freeze (shen.lock K L))))
                   Result))))))

\\ Derive the common fallback once from the kernel's own clauses. The
\\ last clause is a delimiter for split. Replace the synthetic predicate
\\ and the last argument cell by the predicate and argument tail at entry.
(define anvil.scan.make-prefix
 [define _ S T H D M R B L K C _ [let K1 _ Body]] ->
   (let X (hd (anvil.memo.split [thorn.timeout? > thorn.over-complex? thorn.ishyp thorn.loop?] Body))
        Y (subst T [cons T []] X)
     (eval-kl [defun anvil.scan.fallback [(protect F) S T H D M R B L K1 C]
                  (subst (protect F) anvil.scan.marker Y)])))

(define anvil.scan.build-prefix
 -> (let Vs (protect [S T])
         Cs (append (thorn.timeout-clause Vs) (thorn.depth-clause Vs)
                    (thorn.complexity-clause Vs) (thorn.hyp-clause anvil.scan.marker Vs)
                    (thorn.loop-clause anvil.scan.marker Vs) (thorn.depth-clause Vs))
     (anvil.scan.make-prefix (macroexpand [defprolog anvil.scan.rule | Cs]))))

(anvil.scan.build-prefix)

\\ Parameterise the proof label in the kernel expansion of one fact.
\\ scan.after verifies the complete binding sequence before sharing it.
(define anvil.scan.make-fact
 [define _ H P Label R B L K C _ [if [shen.unlocked? L] Body false]] ->
   (eval-kl [defun anvil.scan.fact [R B H L K C P Label] (subst Label "marker" Body)]))

(anvil.scan.make-fact (macroexpand (protect [defprolog anvil.scan.template H P Label [cons "marker" []] <--
                       [thorn.show H P "marker" -1] [is V H] ;])))

\\ Keep the original defun and formal names. After lowering, K is
\\ distinct from the caller's lock key in Args.
(define anvil.scan.share
  [defun F [S | Args] [let K Inc Body]] ->
    [defun F [S | Args] [let K Inc (anvil.scan.args F S [] Args K Body)]])

\\ The first child follows show and a binding of the fresh hypothesis
\\ variable. Check the generated argument suffix in reverse so the
\\ predicate can have any arity. Only an active, validated query can
\\ skip the binding and charge show plus the two depth-cut inferences.
(define anvil.scan.depth
  [_ K L B _ M [+ N [shen.deref D B]] V | _] V F B L K D M -> N
    where (and (number? N) (element? F (value thorn.*predicates*)))
  _ _ _ _ _ _ _ _ -> 0)

\\ Index both directions of each top-level equation fact.
\\ A different outer constructor excludes unification even with free children.
(define anvil.rw.root
  [F | _] -> F
  X -> X)
(define anvil.rw.index
  [] -> []
  [[X = Y] | Ps] -> [(anvil.rw.root X) (anvil.rw.root Y) | (anvil.rw.index Ps)]
  [_ | Ps] -> (anvil.rw.index Ps))
\\ Charge the hypothesis and loop scans for positive equality.
\\ Defer the whole call if a hypothesis could itself provide an equation.
(define anvil.rw.h
  H B N -> (let X (shen.lazyderef H B)
      (cond ((= X []) N)
            ((not (cons? (hd X))) -1)
            ((or (= (hd (hd X)) thorn.eq) (not (symbol? (hd (hd X))))) -1)
            (true (anvil.rw.h (tl X) B (+ N (if (hd (tl (hd X))) 3 4)))))))
(define anvil.rw.done
  N -> (do (set shen.*infs* (+ N (inferences))) true))
\\ A failed cut reopens the lock but leaves its key in the second slot.
\\ Each recursive rewrite advances the key once, and the final attempted
\\ equality or not-var? cuts one level below the last nonempty call.
(define anvil.rw.cut
  N K L -> (do (shen.lock K L) (shen.unlock L K) (anvil.rw.done N)))
\\ Each term tries both directions and recurses. For a variable, both
\\ not-var? tests cut (6 total). Otherwise each direction costs 5 plus
\\ the equality call. An over-complex equation cuts at 4. Otherwise
\\ reflexivity reaches not-is! and fails, costing 12 plus the rows in H.
\\ Charge only once the entire subterm list is known to fail.
(define anvil.rw.terms
  [] C E N K L -> (anvil.rw.cut N K L)
  [X | Xs] C E N K L ->
   (let F (anvil.rw.root X)
        Max (value thorn.*complexity*)
     (cond ((shen.pvar? X) (anvil.rw.terms Xs C E (+ N (+ E 6)) (+ K 1) L))
           ((or (cons? F) (shen.pvar? F) (element? F (value anvil.rw.roots))) false)
           ((and (not (= Max -1)) (> (+ 3 (thorn.complexity X)) Max))
            (anvil.rw.terms Xs C E (+ N (+ E 18)) (+ K 1) L))
           (true (anvil.rw.terms Xs C E (+ N C) (+ K 1) L)))))
\\ A positive binary goal first checks both arguments for variables.
\\ Its two extra attempts recur even at the end of the list. Each equality
\\ call has a fresh variable on one side. A nested rewrite beyond the
\\ depth limit costs one attempt each way. Within the limit the variable
\\ cuts it off in three attempts on the right and two on the left.
\\ A rewrite can reserve four proof variables and the other side of
\\ the equation. Its equality call needs one more for the timeout.
\\ Each failed direction releases its variables before the next term.
(define anvil.rw.check
  _ _ _ _ _ _ B _ _ -> false where (> (+ (<-address B 1) 6) (value shen.*prolog-memory*))
  S Args Ts H D M B K L ->
   (let Two (and S (cons? (tl Args)) (= [] (tl (tl Args))))
        E (if Two 2 0)
      (cond ((and Two (shen.pvar? (shen.lazyderef (hd Args) B))) (anvil.rw.cut 2 (+ K 1) L))
            ((and Two (shen.pvar? (shen.lazyderef (hd (tl Args)) B))) (anvil.rw.cut 3 (+ K 1) L))
            ((= Ts []) (anvil.rw.done (+ E 1)))
            (true (let U (anvil.rw.h H B 0)
                       Cost (if (> (+ D 4) M) 34 37)
                   (and (>= U 0) (anvil.rw.terms Ts (+ (+ E Cost) (* 2 U)) E (+ E 1) (+ K 1) L)))))))

\\ At the depth limit, consecutive rules can fail before their first
\\ child. Match the generated fresh-proof branch and its continuation
\\ together. Each lambda consumes one new proof ticket. After the bind
\\ only further tickets and the clause inference may precede the cut.
\\ Include the child timeout ticket in the simultaneous reservation.
(define anvil.scan.flat
  [[F | Args] X] -> (append (anvil.scan.flat [F | Args]) [X])
  Call -> Call)

(define anvil.scan.tickets
  [lambda _ Body] [let X [shen.newpv B] [shen.gc B Rest]] Fn W B D M N ->
    (anvil.scan.tickets Body Rest (append Fn [X]) W B D M (+ N 1))
  [let _ [shen.newpv B] [shen.gc B Body]] Fresh Fn W B D M N ->
    (anvil.scan.tickets Body Fresh Fn W B D M (+ N 1))
  [do [shen.incinfs] [if [anvil.scan.cut? D Step M B L K] false _]]
  [shen.bind! W [cons _ _] B [freeze Actual]] Fn W B D M N -> [(+ N 1) Step L K]
    where (and (number? Step) (> Step 0) (> N 0) (= Fn (anvil.scan.flat Actual)))
  _ _ _ _ _ _ _ _ -> [0])

\\ A literal matches before a frozen continuation, a structured head
\\ before a lambda. Look for the proof slot just inside either match.
\\ Keep the direct sign branches intact for batch recognition.
\\ The sign is already matched. Use the positive batch entry for
\\ this single clause, charging one inference plus three for the cut.
(define anvil.scan.slot
  [N Step L K] W B D M Code ->
    [if [and [> [+ D Step] M] [anvil.scan.batch? true B L K W 4 N 0 0]] false Code]
  _ _ _ _ _ Code -> Code)

(define anvil.scan.after
  [let W [shen.lazyderef R B]
    [let Y [freeze [let V [shen.newpv B] [shen.gc B [do [shen.incinfs]
      [thorn.show H P Label -1 B L K [freeze [is V H B L K C]]]]]]]
      [if [cons? W]
        [let A [shen.lazyderef [hd W] B]
          [let G [freeze [let T [shen.lazyderef [tl W] B]
            [let Z [freeze [thaw Y]]
              [if [= T []] [thaw Z] [if [shen.pvar? T] [shen.bind! T [] B Z] false]]]]]
            [if [= A Label] [thaw G] [if [shen.pvar? A] [shen.bind! A Label B G] false]]]]
        [if [shen.pvar? W] [shen.bind! W [cons Label []] B [freeze [thaw Y]]] false]]]] D M ->
      [anvil.scan.fact R B H L K C P Label]
        where (and (value thorn.*Horn?*) (string? Label))
  [let W [shen.lazyderef R B]
    [let Y Start [if [cons? W] Bound [if [shen.pvar? W] Fresh false]]]] D M ->
    (let A (anvil.scan.prune Start D M)
         Code [let Y A [if [cons? W] Bound [if [shen.pvar? W] Fresh false]]]
         Size (anvil.scan.tickets A Fresh [Y] W B D M 0)
      [let W [shen.lazyderef R B] (anvil.scan.slot Size W B D M Code)])
  Body D M -> (anvil.scan.prune Body D M))

\\ Keep only the depth cut in each predicate. The index can decline
\\ a term, so pass the same subterms to the kernel on that path.
(define anvil.rw.run
  F Fn S Args Ts H D M R B L K C ->
    (if (and (value anvil.scan.active) (not (value thorn.*show?*))
             (not (= false (value anvil.rw.roots))) (anvil.rw.check S Args Ts H D M B K L))
        false (thorn.rewriteA+B F Fn S Args Ts H (+ 2 (shen.deref D B)) M R B L K C)))

(define anvil.scan.prune
  [lambda X Body] D M -> [lambda X (anvil.scan.after Body D M)]
  [freeze Body] D M -> [freeze (anvil.scan.after Body D M)]
  [thorn.show H P Rule I B L K [freeze Next]] D M ->
    (let Q (protect Quiet)
      (anvil.memo.cutoff P H Next
        [let Q [freeze Next]
          [if [if [value thorn.*show?*] true [not [value anvil.scan.active]]]
              [thorn.show H P Rule I B L K Q]
              [do [shen.incinfs] [thaw Q]]]]))
    where (value thorn.*Horn?*)
  \\ The first rewrite clause cuts beyond Max. Charge its one inference
  \\ before constructing the subterm union or the curried predicate.
  [thorn.rewriteA+B F Fn S Args [thorn.subterms Ts] H [+ 2 [shen.deref D B]] M R B L K C] D M ->
    [if [and [value anvil.scan.active] [> [+ D 2] M]]
        [do [anvil.rw.cut 1 [+ K 1] L] false]
        [anvil.rw.run F Fn S Args [thorn.subterms Ts] H D M R B L K C]]
  [thorn.show H P A I B L K [freeze [is V [cons Y H] B L K [freeze [F | Args]]]]] D M ->
    (let N (anvil.scan.depth (reverse Args) V F B L K D M)
         Call [thorn.show H P A I B L K [freeze [is V [cons Y H] B L K [freeze [F | Args]]]]]
      (if (> N 0)
          [if [anvil.scan.cut? D N M B L K] false Call] Call))
  [X | Y] D M -> [(anvil.scan.prune X D M) | (anvil.scan.prune Y D M)]
  X _ _ -> X)

\\ A structured argument can reach the same depth cut. Its free branch
\\ binds a tree made entirely of constructors, literals and fresh
\\ variables. Check linearity and recover the constructor pattern.
(define anvil.scan.pattern
  [cons H T] Xs -> [(anvil.scan.pattern H Xs) | (anvil.scan.pattern T Xs)]
  X Xs -> X where (or (and (variable? X) (element? X Xs))
                      (string? X) (number? X) (= X []) (and (symbol? X) (not (variable? X))))
  _ _ -> (error "nonliteral head"))

(define anvil.scan.first
  [lambda X Body] [let X [shen.newpv B] [shen.gc B Rest]] Call V B D M R L Sign A ->
    (anvil.scan.first Body Rest (append Call [X]) V B D M R L Sign A)
  [let W [shen.lazyderef R B] [if [and [> [+ D Step] M]
    [anvil.scan.batch? true B L K W 4 Room 0 0]] false _]]
  [shen.bind! V [cons H T] B [freeze Call]] Call V B D M R L Sign A ->
    (let Xs (tl Call) Pattern (anvil.scan.pattern [cons H T] Xs)
      (if (anvil.scan.every? (/. X (= 1 (occurrences X Pattern))) Xs)
          [Room Sign K Step A Pattern (length Xs)] []))
  _ _ _ _ _ _ _ _ _ _ _ -> [])

(define anvil.scan.signed
  [N Step _ K] Sign -> [N Sign K Step [] [] 0]
  _ _ -> [])

\\ A literal head either compares equal or binds a free argument.
\\ Both routes must resume the same frozen proof check. The literal
\\ needs no fresh variables of its own.
(define anvil.scan.row
  [if [shen.unlocked? L] [let U [shen.lazyderef S B] [if [= U Sign]
      [let V [shen.lazyderef A B] [let G [freeze [let W [shen.lazyderef R B]
        [if [and [> [+ D Step] M] [anvil.scan.batch? true B L K W 4 Room 0 0]] false _]]]
        [if [= V C] [thaw G] [if [shen.pvar? V] [shen.bind! V C B G] false]]]]
      false]] false] S B L R D M -> [Room Sign K Step A C 0]
    where (and (boolean? Sign) (variable? A) (symbol? C) (not (variable? C)))
  [if [shen.unlocked? L] [let V [shen.lazyderef S B] [if [= V Sign]
      [let W [shen.lazyderef R B] [let Y Start [if [cons? W] _ [if [shen.pvar? W] Fresh false]]]]
      false]] false] S B L R D M ->
    (anvil.scan.signed (anvil.scan.tickets Start Fresh [Y] W B D M 0) Sign)
    where (boolean? Sign)
  [if [shen.unlocked? L] [let U [shen.lazyderef S B] [if [= U Sign]
      [let V [shen.lazyderef A B] [let G Start [if [cons? V] _ [if [shen.pvar? V] Free false]]]]
      false]] false] S B L R D M ->
    (trap-error (anvil.scan.first Start Free [G] V B D M R L Sign A) (/. E []))
    where (and (boolean? Sign) (or (value thorn.*rewrite?*) (value thorn.*Horn?*)) (variable? A))
  _ _ _ _ _ _ _ -> [])

\\ Each failed clause releases its tickets. Keep the maximum for each
\\ sign, with and without fresh variables for the argument pattern.
(define anvil.scan.charge
  [Count Room Free] N Extra ->
    [(+ Count 4) (max Room N) (max Free (+ N Extra))])

(define anvil.scan.batch?
  S B L K R Pos PSize Neg NSize ->
    (and (boolean? S) (shen.unlocked? L) (value anvil.scan.active)
         (not (value thorn.*show?*)) (shen.pvar? (shen.lazyderef R B))
         (let Room (if S PSize NSize)
           (or (= Room 0)
               (and (<= (+ Room (<-address B 1)) (value shen.*prolog-memory*))
                    (not (thorn.timeout?))
                    (do (shen-jit.reserve-pvars B shen.-null- Room)
                        (shen-jit.gc-pvars B false Room)
                        (address-> L 2 (+ K 1))
                        (set shen.*infs* (+ (inferences) (if S Pos Neg))) true))))))

(define anvil.scan.batch
  [let X Call [if [= X false] Rest X]] S B L R D M Rows P N ->
    (let Row (anvil.scan.row Call S B L R D M)
      (if (= [] Row)
          (anvil.scan.emit Rows P N S B L R D M
            [let X Call [if [= X false] (anvil.scan.batch Rest S B L R D M [] [0 0 0] [0 0 0]) X]])
          (let Size (hd Row) Sign (hd (tl Row)) Extra (hd (reverse Row))
            (anvil.scan.batch Rest S B L R D M [[X Call | (tl (tl Row))] | Rows]
              (if Sign (anvil.scan.charge P Size Extra) P) (if Sign N (anvil.scan.charge N Size Extra))))))
  End S B L R D M Rows P N -> (anvil.scan.emit Rows P N S B L R D M End))

(define anvil.scan.restore
  [] End -> End
  [[X Call | _] | Rest] End -> (anvil.scan.restore Rest [let X Call [if [= X false] End X]]))

\\ One match must imply every head matches. Combine constraints on the
\\ same argument, treating the fresh variables as wildcards. An incompatible
\\ literal or a different argument makes emit keep the original clauses.
(define anvil.scan.merge
  X Y -> Y where (variable? X)
  X Y -> X where (variable? Y)
  [H | T] [A | B] -> [(anvil.scan.merge H A) | (anvil.scan.merge T B)]
  X X -> X
  _ _ -> (error "incompatible heads"))

(define anvil.scan.shape
  [] _ Step A P -> [Step A P]
  [[_ _ K N [] _ _] | Rest] K Step A P -> (anvil.scan.shape Rest K (min N Step) A P)
  [[_ _ K N V Q _] | Rest] K Step [] _ -> (anvil.scan.shape Rest K (min N Step) V Q)
  [[_ _ K N A Q _] | Rest] K Step A P -> (anvil.scan.shape Rest K (min N Step) A (anvil.scan.merge P Q))
  _ _ _ _ _ -> (simple-error "incompatible THORN clause shapes"))

\\ Inspect the raw tree. A binding needed at any constructor or literal
\\ must go through unification. Variable positions accept the original term.
(define anvil.scan.match
  X _ -> true where (variable? X)
  [H | T] X -> [and [cons? X] [and (anvil.scan.match H [hd X]) (anvil.scan.match T [tl X])]]
  K X -> [= X K])

\\ V is the clause result name, unused until after this test. Reusing it
\\ keeps the kernel name counter unchanged between database and query.
(define anvil.scan.test
  [Step A Pattern] V S B L K R D M [P SizeP FreeP] [N SizeN FreeN] ->
    (let Depth (if (= Step 1) [= D M] [> [+ D Step] M])
         Batch [anvil.scan.batch? S B L K R P SizeP N SizeN]
         Check (if (= A []) Batch
            [let V [shen.lazyderef A B]
              [if [shen.pvar? V]
                [and [not [= V [shen.lazyderef R B]]] [anvil.scan.batch? S B L K R P FreeP N FreeN]]
                [and (anvil.scan.match Pattern V) Batch]]])
      [and Depth [and [shen-jit.fixnum? D] Check]]))

(define anvil.scan.emit
  [[X Call K Step A Pattern _] | Rest] P N S B L R D M End ->
    (let Body (anvil.scan.restore Rest Call)
         Test (trap-error (anvil.scan.test (anvil.scan.shape Rest K Step A Pattern) X S B L K R D M P N)
                          (/. E false))
      [let X (if (= Test false) Body [if Test false Body]) [if [= X false] End X]])
    where (>= (+ (hd P) (hd N)) 12)
  Rows _ _ _ _ _ _ _ _ End -> (anvil.scan.restore Rows End))


\\ Check depth before constructing the argument list. Preserve the
\\ original prefix for proof printing and nonstandard calls.
(define anvil.scan.args
  F S Rev [H D M R B L _ C] K Body ->
    (let Parts (anvil.memo.split [thorn.timeout? > thorn.over-complex? thorn.ishyp thorn.loop?] Body)
         X (hd (tl Body))
         Terms (thorn.my-cons-form (reverse Rev))
         Tail (if (and (value anvil.scan.facts) (not (value thorn.*rewrite?*)))
                  (hd (tl Parts))
                  (anvil.scan.batch (anvil.scan.prune (hd (tl Parts)) D M)
                                    S B L R D M [] [0 0 0] [0 0 0]))
         Search [let X [anvil.scan.start F S Terms H D M R B L K C]
                   [if [= X false] Tail X]]
      [if [and [number? D] [and [number? M] [and [> D M]
              [and [shen.unlocked? L] [not [thorn.timeout?]]]]]]
          [anvil.scan.limit B L K] Search])
  F S Rev [V | Rest] K Body -> (anvil.scan.args F S [V | Rev] Rest K Body))

(define anvil.scan.start
  F S T H D M R B L K C ->
    (if (and (value anvil.scan.active) (anvil.scan.check S D M R B L))
        (if (anvil.maude.active?)
            (let NormT (anvil.maude.norm-args T B)
              (if (and (= S true)
                       (element? F [thorn.eq | (value anvil.*eq-preds*)])
                       (= (length NormT) 2))
                  (let EqHit (is! (hd NormT) (hd (tl NormT)) B L K C)
                    (if (= EqHit false)
                        (anvil.scan.prefix F S H R B L K NormT C)
                        EqHit))
                  (anvil.scan.prefix F S H R B L K NormT C)))
            (anvil.scan.prefix F S H R B L K T C))
        (anvil.scan.fallback F S T H D M R B L K C)))

(define anvil.scan.limit
  B L K -> (do (shen.newpv B) (shen.gc B false) (shen.incinfs) (shen.incinfs)
               (shen.lock K L) (shen.unlock L K)))

(define anvil.memo.expand
  Form Ps ->
    (let D (macroexpand Form)
      (cases (and (anvil.memo.mode?)
                  (anvil.memo.source? (remove thorn.eq (value thorn.*predicates*)) Form Ps))
             (trap-error (anvil.memo.share D) (/. E D))
             true D)))

\\ The Prolog compiler emits one variable-only rule with a fresh lock
\\ key. Rename arguments and nested binders in one walk instead of a
\\ substitution per variable. Allocate V, Z and W in kernel order so
\\ later queries see exactly the same generated symbols. A let binds
\\ its name only in its body, even when it shadows the incoming key.
(define anvil.scan.rename
  [lambda X Body] Env -> (let Y (gensym (protect Z))
                           [lambda Y (anvil.scan.rename Body [[X | Y] | Env])])
  [let X Value Body] Env -> (let Y (gensym (protect W))
                             [let Y (anvil.scan.rename Value Env)
                                    (anvil.scan.rename Body [[X | Y] | Env])])
  [X | Xs] Env -> (map (/. A (anvil.scan.rename A Env)) [X | Xs])
  X Env -> (tl (assoc X Env)) where (variable? X)
  X _ -> X)

(define anvil.scan.lower
  [define F | Def] -> (anvil.scan.rule-kl (reverse Def) F [define F | Def])
  Form -> (shen.shen->kl-h Form))

(define anvil.scan.rule-kl
  [[let K [+ K 1] Code] Arrow C K L B | Rev] F Form ->
    (let Args (reverse [C K L B | Rev])
         Body [let K [+ K 1] Code]
      (if (and (= Arrow ->) (every? (fn variable?) Args)
               (= (length Args) (length (remove-duplicates Args)))
               (= 0 (occurrences protect Body))
               (= [] (shen.find-free-vars Args Body)))
          (let Env (map (/. X [X | (gensym (protect V))]) Args)
            [defun F (map (fn tl) Env) (anvil.scan.rename Body Env)])
          (shen.shen->kl-h Form)))
  _ _ Form -> (shen.shen->kl-h Form))

\\ Only the private copy of kb-> uses the modified expansion.
\\ Run the same passes as eval before sharing code. Rewriting the
\\ define earlier changes the number of generated names allocated
\\ between Skolemisation of the database and the query.
(define anvil.scan.eval
  Form -> (let D (anvil.scan.lower (shen.process-applications (macroexpand Form) (shen.find-types Form)))
               KL (trap-error (anvil.scan.share D) (/. E D))
             (eval-kl (shen.record-and-evaluate KL)))
    where (and (or (not (value thorn.*Horn?*)) (= (value anvil.memo.capacity) 0))
               (= (value thorn.*time-allowed*) 1000000)
               (= 0 (occurrences anvil.memo.skip? Form)))
  Form -> (eval Form))

(define anvil.memo.patch
  [map [lambda X [eval X]] Forms] _ -> [map [lambda X [anvil.scan.eval X]] Forms]
  [thorn.compile-contrapositives X] _ -> [anvil.memo.group X]
  [macroexpand X] P -> [anvil.memo.expand X P]
  [X | Y] P -> [(anvil.memo.patch X P) | (anvil.memo.patch Y P)]
  X _ -> X)

(define anvil.memo.special
  [defun kb-> [P] Body] -> (eval-kl [lambda P (anvil.memo.patch Body P)]))

\\ Only late hits predict whether the cost of renaming near the leaves
\\ pays off. One substantial hit keeps probing and lets automatic
\\ searches try one more level for the rest of this query. Otherwise
\\ the generated guard stops late probes when the sample runs out.
(define anvil.scan.observe
  true -> (do (set anvil.scan.sample 0)
              (if (and (= (value anvil.memo.depth-option) auto) (= (value anvil.memo.late-option) auto))
                  (set anvil.memo.minimum 3) skip))
  false -> (if (= 0 (set anvil.scan.sample (- (value anvil.scan.sample) 1)))
               (set anvil.scan.late false) skip))

\\ A hit can arrive late even when a failure is expensive. Sample
\\ completed failures instead. A costly one keeps the wrapper active
\\ for this query. After sixteen cheap ones skip the key and lookup.
(define anvil.scan.record
  0 Key Cost -> (shen.dict-> (value anvil.memo.cache) Key Cost)
  Slot Key Cost ->
    (let V (value anvil.scan.budgets)
         N (<-address V Slot)
         _ (if (> N 0) (address-> V Slot (if (>= Cost 128) -1 (- N 1))) skip)
      (shen.dict-> (value anvil.memo.cache) Key Cost)))

\\ At automatic capacity, give costly failures one more table lifetime.
\\ The next table shares keys with the current one. Never probe it or
\\ carry a retained entry forward again. Explicit limits keep their previous replacement policy.
(set anvil.scan.next [])

(define anvil.scan.store
  Slot Key Cost ->
    (let Limit (value anvil.memo.capacity)
         Full (>= (shen.dict-count (value anvil.memo.cache)) Limit)
      (if (and Full (<= Limit 1024)) skip
        (do (if Full
                (let Next (value anvil.scan.next)
                  (do (set anvil.memo.cache (if (= Next []) (shen.dict 1024) Next))
                      (set anvil.scan.next []))) skip)
            (if (and (>= Cost 65536) (value anvil.memo.auto-capacity))
                (let D (if (= (value anvil.scan.next) [])
                           (set anvil.scan.next (shen.dict 1024)) (value anvil.scan.next))
                  (if (< (* 8 (shen.dict-count D)) Limit) (shen.dict-> D Key Cost) skip)) skip)
            (anvil.scan.record Slot Key Cost)))))

\\ An identical argument list can close the goal or cut a loop.
\\ Both signs go to the original predicate, which checks hypotheses
\\ in order and handles the proof, lock and inference count itself.
(define anvil.scan.repeated?
  F Args [[F _ | Ys] | More] B ->
    (or (shen-jit.deref= Args Ys B)
        (anvil.scan.repeated? F Args (shen.lazyderef More B) B))
  F Args [_ | More] B -> (anvil.scan.repeated? F Args (shen.lazyderef More B) B)
  _ _ _ _ -> false)

\\ A failed non-Horn subgoal depends on the ordered hypotheses as well
\\ as the signed arguments. Rename both together to preserve sharing.
(define anvil.scan.run
  \\ P holds the predicate followed by the sign and arguments. Above the
  \\ complexity bound, the predicate cuts before consulting hypotheses.
  \\ Let it handle the timeout, ticket and lock without building a key.
  P H D M R B L C Go Slot -> (Go C)
    where (and (not (= (value thorn.*complexity*) -1))
               (> (anvil.scan.count (tl P) B 0) (value thorn.*complexity*)))
  P H D M R B L C Go Slot ->
    (Go C) where (anvil.scan.repeated? (hd P) (tl (tl P)) (shen.lazyderef H B) B)
  P H D M R B L C Go Slot ->
    (let _ (set anvil.memo.calls (+ 1 (value anvil.memo.calls)))
         _ (set anvil.memo.vars [])
         _ (set anvil.memo.last 1)
         Offset (<-address B 1)
         Budget (- M D)
         Room (value anvil.scan.room)
         NormP (if (anvil.maude.active?)
                   [(hd P) (hd (tl P)) | (anvil.maude.norm-args (tl (tl P)) B)]
                   P)
         Key [(if (and (cons? Room) (<= Budget (hd Room))
                       (<= (+ Offset (tl Room)) (value shen.*prolog-memory*)))
                  0 Offset) Budget (anvil.memo.rename NormP B) | (anvil.memo.rename H B)]
         Found (shen-jit.dict-find (value anvil.memo.cache) Key)
         Alias (element? (shen.lazyderef R B) (value anvil.memo.vars))
         _ (if (and (> (value anvil.scan.sample) 0) (> (+ D D) M))
               (anvil.scan.observe (and (not Alias) (cons? Found)
                                        (or (= true (value anvil.memo.late-option)) (>= (tl Found) 256)))) skip)
      (cond (Alias (Go C))
            ((cons? Found) (anvil.memo.hit (tl Found)))
            (true (anvil.scan.miss Slot Key B L C Go)))))

(define anvil.scan.miss
  Slot Key B L C Go ->
    (let I (inferences)
         Hit (address-> (absvector 1) 0 false)
         A (Go (freeze (do (address-> Hit 0 true) (thaw C))))
         _ (if (and (= A false) (not (<-address Hit 0)) (shen.unlocked? L))
               (anvil.scan.store Slot Key (- (inferences) I)) 0)
      A))

(define anvil.scan.code
  F Args P [H D M R B L K C] ->
    (let Orig (shen-jit.function F)
         Call [Orig | Args]
         Goal (thorn.my-cons-form [F | (reverse P)])
         Slot (if (and (= auto (value anvil.memo.predicates)) (not (value thorn.*rewrite?*)))
                   (set anvil.scan.slots (+ 1 (value anvil.scan.slots))) 0)
         Late (value anvil.memo.late-option)
         Limit (if (and (= Late auto) (= (value anvil.memo.depth-option) auto)
                        (not (value thorn.*rewrite?*)))
                   [value anvil.memo.minimum] (value anvil.memo.limit))
         Early (cond ((= Late false) [<= [+ D D] M])
                     ((anvil.scan.sample? Late) [or [<= [+ D D] M] [value anvil.scan.late]])
                     (true true))
         Probe (if (= Slot 0) Early [and Early [not [= 0 [<-address [value anvil.scan.budgets] Slot]]]])
      (eval-kl [defun F Args
                [if [and [and [not [= [value anvil.memo.cache] []]]
                              [and [>= [- M D] Limit] Probe]]
                         [and [shen.unlocked? L]
                              [and [not [value thorn.*show?*]]
                                   [shen.pvar? [shen.lazyderef R B]]]]]
                    [anvil.scan.run Goal H D M R B L C [lambda C Call] Slot] Call]]))
  F Args P [X | Xs] -> (anvil.scan.code F Args [X | P] Xs))
(define anvil.scan.wrap
  F -> (let Names (value anvil.memo.predicates)
            _ (if (and (> (value anvil.memo.capacity) 0) (or (= Names auto) (element? F Names)))
                  (let Args (hd (tl (tl (ps F)))) (anvil.scan.code F Args [] Args)) skip)
         [F (arity F) (fn F) | (shen-jit.function F)]))

(define anvil.scan.term?
  [] -> true
  [X | Y] -> (and (anvil.scan.term? X) (anvil.scan.term? Y))
  X -> (or (and (value anvil.scan.rewrite) (string? X)) (anvil.memo.term? X)))

\\ Mark the axiom list with = so only axioms can contain equations.
(define anvil.scan.axiom?
  [X = Y] _ -> (and (value anvil.scan.rewrite) (anvil.scan.term? [X Y])
                    (not (variable? (anvil.rw.root X))) (not (variable? (anvil.rw.root Y))))
  P Fs -> (anvil.scan.form? P [= | Fs]))

(define anvil.scan.name?
  F -> (and (symbol? F) (not (variable? F)) (not (element? F [call return is when all exists ~ = :]))))

\\ A name absent from the database takes the hypothesis clause in
\\ iterative-deepening. It cannot dispatch to a compiled predicate.
\\ Exclude recorded names even when their clauses were discarded.
(define anvil.scan.form?
  [X = Y] Fs -> (and (element? = Fs) (value anvil.scan.rewrite) (anvil.scan.term? [X Y]))
  [Q V P] Fs -> (and (symbol? V) (anvil.scan.form? P Fs)) where (element? Q [all exists])
  [~ P] Fs -> (anvil.scan.form? P Fs)
  [P Op Q] Fs -> (and (anvil.scan.form? P Fs) (anvil.scan.form? Q Fs)) where (element? Op [& v => <=>])
  [F | Ts] Fs -> (and (cons? Ts)
                       (if (element? F Fs) (= (arity F) (+ 9 (length Ts)))
                           (and (not (element? = Fs)) (anvil.scan.name? F)
                                (not (element? F (value thorn.*predicates*))) (> (length Ts) 0)))
                       (anvil.scan.term? Ts))
  _ _ -> false)

(define anvil.scan.mode?
  -> (and (or (not (value thorn.*Horn?*)) (= (value anvil.memo.capacity) 0))
          (= (value anvil.scan.rewrite) (value thorn.*rewrite?*))
          (if (value anvil.scan.rewrite)
              (and (number? (value thorn.*complexity*))
                   (shen-jit.same? (value anvil.scan.eq) (shen-jit.function thorn.eq)))
              (= -1 (value thorn.*complexity*)))
          (= 1000000 (value thorn.*time-allowed*))))

\\ THORN records predicate names before discarding tautologies. A name
\\ can be in the database's predicate list without a compiled definition.
(define anvil.scan.safe?
  F -> (and (anvil.scan.name? F)
            (> (arity F) 9)
            (= 1 (occurrences anvil.scan.start (trap-error (ps F) (/. E []))))))

(define anvil.scan.every?
  _ [] -> true
  F [X | Xs] -> (and (F X) (anvil.scan.every? F Xs))
  _ _ -> false)

\\ A direct call avoids building and applying a chain of closures for
\\ every depth. The query guard checks both the definition and its
\\ curried form. Keep the kernel body for other calls and databases.
(define anvil.scan.direct
  [] _ Slow -> Slow
  [F | Fs] [H Name S X P D B L K C] Slow ->
    (let N (- (arity F) 9)
         Args (anvil.scan.params N X B)
         Call (append [F [shen.deref S B]] Args
                [[shen.deref H B] 0 [shen.deref D B] [shen.deref P B] B L K C])
      [if [and [= Name F] [and [= [arity F] (+ N 9)] [= [length X] N]]]
          Call (anvil.scan.direct Fs [H Name S X P D B L K C] Slow)]))

(define anvil.scan.params
  0 _ _ -> []
  N X B -> [[shen.deref [hd X] B] | (anvil.scan.params (- N 1) [tl X] B)])

(define anvil.scan.calls
  Fs [defun thorn.running-F Args [if Open [do Charge Body] false]] ->
    (eval-kl [defun thorn.running-F Args
      [if Open [do Charge [if [value anvil.scan.active]
                            (anvil.scan.direct Fs Args Body) Body]] false]]))

\\ The JIT compiles the entire chain on first use. Keep large
\\ databases on the original constant-size dispatch path.
(define anvil.scan.dispatch
  Fs -> (trap-error (anvil.scan.calls Fs (ps thorn.running-F)) (/. E skip))
    where (and (<= (length Fs) 16)
               (shen-jit.same? (value anvil.scan.original) (shen-jit.function thorn.running-F)))
  _ -> skip)

\\ Count even mutually exclusive newpv sites. Allow one timeout
\\ ticket at entry and one in the first child past the depth cut.
\\ No rewriting or Horn fact helpers on this path.
(define anvil.scan.space
  [] N -> (anvil.scan.bound 0 (* 2 (+ N 2)))
  [F | Fs] N -> (anvil.scan.space Fs (max N (occurrences shen.newpv (ps F)))))

\\ An n-goal rule leaves n suspended subtrees of budget D-n at
\\ most. Their total including this call is below 2*(3/2)^D.
\\ Start with twice the per-activation allowance for N(0) + 1.
\\ Round up at each step and check the actual free space on lookup.
(define anvil.scan.bound
  D N -> (let Next (+ N (shen-jit.quotient (+ N 1) 2))
           (if (> Next (value shen.*prolog-memory*))
               [D | N] (anvil.scan.bound (+ D 1) Next))))

(define anvil.scan.install
  Fs Ps -> (if (and (anvil.scan.mode?) (cons? Fs) (anvil.scan.every? (fn anvil.scan.safe?) Fs)
                    (anvil.scan.every? (/. P (anvil.scan.axiom? P Fs)) Ps))
               (do (if (value anvil.memo.auto-capacity) (set anvil.memo.capacity 8192) skip)
                   \\ A rule can derive equations outside the index. Only use
                   \\ it if every equality contributed two roots.
                   (let Roots (anvil.rw.index Ps)
                     (set anvil.rw.roots (if (= (length Roots) (* 2 (occurrences = Ps))) Roots false)))
                   (set anvil.memo.limit (anvil.memo.depth-limit 4))
                   (set anvil.scan.room
                     (if (and (> (value anvil.memo.capacity) 0) (not (value thorn.*rewrite?*)))
                         (anvil.scan.space Fs 0) []))
                   (set anvil.scan.entries (map (fn anvil.scan.wrap) Fs))
                   (anvil.scan.dispatch Fs)
                   (if (trap-error (do (value anvil.memo.search) true) (/. E false))
                       skip
                       (do (set anvil.memo.search (shen-jit.function <-kb))
                           (eval-kl (protect [defun <-kb [P] [anvil.memo.query P]]))))) skip))

(define anvil.scan.current?
  [F N Form | Entry] ->
    \\ A closed image omits lambda forms. An absent form makes fn
    \\ dispatch to F, just as the direct call does.
    (and (= N (arity F)) (shen-jit.same? Entry (shen-jit.function F))
         (let Current (trap-error (get F shen.lambda-form (value *property-vector*)) (/. E []))
           (or (= [] Current) (shen-jit.same? Form Current)))))

(define anvil.scan.eligible?
  P -> (let Entries (value anvil.scan.entries)
         (and (cons? Entries) (anvil.scan.mode?) (anvil.scan.every? (fn anvil.scan.current?) Entries)
              (anvil.scan.form? P (map (fn hd) Entries)))))

(define anvil.memo.database
  _ -> (error "cannot replace a database during search") where (value anvil.scan.active)
  Ps -> (let _ (set anvil.scan.entries [])
             Fresh (not (value anvil.memo.loaded))
             _ (set anvil.memo.loaded true)
             _ (set anvil.memo.ready false)
             _ (set anvil.memo.step 1)
             Specialize (and Fresh (value anvil.scan.enabled))
             Compile (if Specialize (value anvil.memo.specialized) (value anvil.memo.compiler))
             _ (set anvil.scan.facts true)
             Result (Compile Ps)
             _ (set anvil.scan.rewrite (value thorn.*rewrite?*))
             _ (if (value anvil.scan.rewrite) (set anvil.scan.eq (shen-jit.function thorn.eq)) skip)
             Eligible (and Specialize (trap-error (anvil.memo.candidate? (remove thorn.eq (value thorn.*predicates*)) Ps)
                                             (/. E false)))
             _ (if Eligible
                   (anvil.memo.install)
                   (if Specialize (anvil.scan.install (remove thorn.eq (value thorn.*predicates*)) Ps) skip))
          Result))

\\ Specialize without installing lookup wrappers. An explicit capacity
\\ of zero selects the original compiler for comparison.
(define anvil.memo.enable
  -> (do (anvil.memo.enable-with auto auto 0) (set anvil.scan.enabled true)))

\\ A saved prover has already installed the compiler. Options may still
\\ change until the first database fixes the emitted search code.
\\ Filter only the non-Horn wrappers. Keep every predicate in the
\\ identity checks, since a cached failure can depend on any of them.
(define anvil.memo.only
  Names -> (if (or (= Names auto) (anvil.scan.every? (fn symbol?) Names))
               (set anvil.memo.predicates Names)
               (error "expected auto or a list of predicate names"))
    where (not (value anvil.memo.loaded))
  _ -> (error "select predicates before loading a THORN database"))

(define anvil.memo.configure
  Depth Late Capacity ->
    (do (if (and (or (= Depth auto) (and (shen-jit.fixnum? Depth) (>= Depth 0)))
                 (or (= Late auto) (boolean? Late))
                 (or (= Capacity auto) (and (shen-jit.fixnum? Capacity) (>= Capacity 0))))
            skip (error "expected auto or nonnegative depth, Boolean late probes and nonnegative capacity"))
         (set anvil.scan.enabled (not (= Capacity 0)))
         (set anvil.memo.depth-option Depth)
         (set anvil.memo.late-option Late)
         (set anvil.memo.auto-capacity (= Capacity auto))
         (set anvil.memo.capacity (if (= Capacity auto) 32768 Capacity)))
    where (not (value anvil.memo.loaded))
  _ _ _ -> (error "configure before loading a THORN database"))

(define anvil.memo.enable-with
  Depth Late Capacity ->
    (do (if (or (trap-error (do (value anvil.memo.compiler) true) (/. E false))
                 (trap-error (do (value anvil.memo.search) true) (/. E false)))
             (error "already enabled") skip)
         (set anvil.scan.active false)
         (set anvil.scan.original (shen-jit.function thorn.running-F))
         (set anvil.memo.loaded false)
         (set anvil.memo.predicates auto)
         (anvil.memo.configure Depth Late Capacity)
         (set anvil.memo.cache [])
         (set anvil.memo.compiler (shen-jit.function kb->))
         (set anvil.memo.specialized (anvil.memo.special (ps kb->)))
         (eval-kl (protect [defun kb-> [Ps] [anvil.memo.database Ps]]))))

(define anvil.memo.eligible?
  P -> (anvil.scan.eligible? P) where (not (value anvil.memo.ready))
  P -> (and (value anvil.memo.ready) (anvil.memo.mode?)
            (shen-jit.same? (value anvil.memo.entry) (shen-jit.function (value anvil.memo.target)))
            (anvil.memo.form? P (value anvil.memo.target))))

\\ Only validated queries may use the shortcuts. Cache allocation is
\\ independent of this guard and only needed for positive capacity.
(define anvil.memo.query
  _ -> (error "nested THORN search") where (value anvil.scan.active)
  P -> (let Active (set anvil.scan.active (trap-error (anvil.memo.eligible? P) (/. E false)))
            _ (if (and Active (> (value anvil.memo.capacity) 0)) (anvil.memo.reset) skip)
            Search (value anvil.memo.search)
            Result (trap-error (Search P)
                      (/. E (do (anvil.memo.release) (simple-error (error-to-string E)))))
            _ (anvil.memo.release)
         Result))

(define anvil.memo.install
  -> (do (anvil.memo.select)
         (if (> (value anvil.memo.capacity) 0) (anvil.memo.wrap (ps (value anvil.memo.target))) skip)
         (set anvil.memo.entry (shen-jit.function (value anvil.memo.target)))
         (set anvil.memo.ready true)))
