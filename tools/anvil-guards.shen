\\ Laws with a fallback. A law such as (+ (* A B) (* A C)) = (* A (+ B C)) is
\\ true of whole numbers, but not of every Shen number, and (rev (rev Xs)) = Xs
\\ only of proper lists. With *law-mode* = guard, a law is used behind a check of
\\ the inputs, with the original code as the other branch:
\\    (if <inputs qualify> <rewritten> <original>)
\\ A law is left alone where no check is known or the check would cost more than
\\ the law saves. With *law-mode* = assume, laws are used with no check.
(set anvil.*law-mode* guard)

(set anvil.*exact-rules* [])    \\ equations that hold for every input
(set anvil.*whole-fns* [])      \\ defverified functions all of whose clauses are equations
(set anvil.*list-laws* [])      \\ [LHS RHS Vars ListVars], true when ListVars are proper lists
(set anvil.*list-facts* [])     \\ [L R Vars], the same laws as they were stated
(set anvil.*law-params* [])     \\ parameters a check may mention, in the run that uses laws
(set anvil.*law-conds* [])      \\ parameters found to need a check in that run
(set anvil.*law-fns* [])        \\ functions changed by a law
(set anvil.*law-notes* [])      \\ what happened to laws: cost, condition, checked or assumed

(define anvil.reset-guards
  -> (do (set anvil.*exact-rules*
              [[[append [] v1] v1 [v1]]
               [[append [cons v1 v2] v3] [cons v1 [append v2 v3]] [v1 v2 v3]]])
         (set anvil.*whole-fns* [])
         (set anvil.*list-laws* [[[append v1 []] v1 [v1] [v1]]])
         (set anvil.*list-facts* [])
         (set anvil.*law-params* [])
         (set anvil.*law-conds* [])
         (set anvil.*law-notes* [])
         (set anvil.*law-fns* [])
         ok))

(define anvil.law-note
  Note -> (set anvil.*law-notes* (adjoin Note (value anvil.*law-notes*))))

\\ --- 1. Equations that need no check: a function's own clauses ---

\\ Constructors of a datatype are written like calls, but are data in KLambda.
(define anvil.data-free?
  [protect _] -> true
  [cons A B] -> (and (anvil.data-free? A) (anvil.data-free? B))
  [F | Args] -> (and (empty? (anvil.lookup-ctor-type F (value anvil.*datatypes*)))
                     (every? (fn anvil.data-free?) Args))
  _ -> true)

(define anvil.add-exact-rule
  LHS RHS Vars -> (set anvil.*exact-rules* [[LHS RHS Vars] | (value anvil.*exact-rules*)])
    where (and (anvil.data-free? LHS) (anvil.data-free? RHS))
  _ _ _ -> skip)

(define anvil.clauses-of
  F -> (mapcan (/. Eq (if (= (hd Eq) F) [(tl Eq)] [])) (value anvil.*defverified-eqs*)))

(define anvil.note-whole
  F Parsed -> (set anvil.*whole-fns* (adjoin F (value anvil.*whole-fns*)))
    where (= (length Parsed) (length (anvil.clauses-of F)))
  F _ -> (set anvil.*whole-fns* (remove F (value anvil.*whole-fns*))))

\\ --- 2. Laws about proper lists ---

\\ The variables of E used as lists, or fail if E is not built from lists alone by
\\ functions that always give a proper list. Elems are variables that may hold
\\ anything, and Seen the functions being looked at.
(define anvil.list-vars
  [] _ _ -> []
  [cons H T] Elems Seen -> (if (cons? H) fail (anvil.list-vars T Elems Seen))
  [append A B] Elems Seen -> (anvil.list-vars-all [A B] Elems Seen)
  [F | Args] Elems Seen -> (if (anvil.list-fn? F Seen) (anvil.list-vars-all Args Elems Seen) fail)
  X Elems _ -> (if (and (symbol? X) (not (element? X Elems))) [X] fail))

(define anvil.list-vars-all
  [] _ _ -> []
  [A | As] Elems Seen ->
    (let Xs (anvil.list-vars A Elems Seen)
         Ys (if (= Xs fail) fail (anvil.list-vars-all As Elems Seen))
      (if (= Ys fail) fail (union Xs Ys))))

\\ Does F give a proper list for any proper lists, and never fail?
(define anvil.list-fn?
  F Seen -> (and (symbol? F)
                 (not (element? F Seen))
                 (element? F (value anvil.*whole-fns*))
                 (every? (/. C (anvil.list-clause? C [F | Seen])) (anvil.clauses-of F))))

(define anvil.list-clause?
  [[F | Pats] Body] Seen ->
    (let Vars (mapcan (fn anvil.pat-vars) Pats)
      (and (not (element? fail Vars))
           (anvil.distinct? Vars)
           (not (= fail (anvil.list-vars (anvil.without-self F Body) (mapcan (fn anvil.pat-elems) Pats) Seen))))))

\\ Calls of F to itself are on smaller arguments, and give a list as F does.
(define anvil.without-self
  F [F | Args] -> [append [] (anvil.self-args F Args)]
  F [Op | Args] -> [Op | (map (/. A (anvil.without-self F A)) Args)]
  _ X -> X)
(define anvil.self-args
  _ [] -> []
  F [A | As] -> [append (anvil.without-self F A) (anvil.self-args F As)])

(define anvil.pat-vars
  [] -> []
  [cons H T] -> (append (if (anvil.wild-pat? H) (anvil.pat-vars H) [fail]) (anvil.pat-vars T))
  P -> (if (= P (intern "_")) [] (if (variable? P) [P] [fail])))

(define anvil.pat-elems
  [cons H T] -> [H | (anvil.pat-elems T)]
  _ -> [])

(define anvil.distinct?
  [] -> true
  [X | Xs] -> (and (not (element? X Xs)) (anvil.distinct? Xs)))

\\ A law proved with no premises, about functions of proper lists.
(define anvil.add-list-law
  L R Vars ->
    (let Lists (anvil.list-vars-all [L R] [] [])
         Add (/. A (/. B (set anvil.*list-laws* [[A B Vars Lists] | (value anvil.*list-laws*)])))
         _ (if (= Lists fail) skip (set anvil.*list-facts* [[L R Vars] | (value anvil.*list-facts*)]))
      (cases (= Lists fail) skip
             (anvil.kbo> L R Vars) ((Add L) R)
             (anvil.kbo> R L Vars) ((Add R) L)
             true skip)))

\\ The parameters that must be proper lists for E to be one, or fail.
(define anvil.list-conds
  [] _ -> []
  [cons H T] Ps -> (if (anvil.sure-expr? H) (anvil.list-conds T Ps) fail)
  [F | Args] Ps -> (if (or (= F append) (anvil.list-fn? F [])) (anvil.list-conds-all Args Ps) fail)
  X Ps -> (if (element? X Ps) [X] fail))

(define anvil.list-conds-all
  [] _ -> []
  [A | As] Ps ->
    (let Xs (anvil.list-conds A Ps)
         Ys (if (= Xs fail) fail (anvil.list-conds-all As Ps))
      (if (= Ys fail) fail (union Xs Ys))))

(define anvil.rewrite-list
  Term [] _ -> Term
  Term [[LHS RHS Vars Lists] | Laws] Ps ->
    (let Subst (anvil.match LHS Term Vars [])
         Conds (if (= Subst fail)
                   fail
                   (if (every? (/. P (or (element? (hd P) Lists) (anvil.sure-expr? (tl P)))) Subst)
                       (anvil.list-conds-all (map (/. V (anvil.apply-subst V Subst)) Lists) Ps)
                       fail))
      (if (= Conds fail)
          (anvil.rewrite-list Term Laws Ps)
          (do (set anvil.*law-conds* (union Conds (value anvil.*law-conds*)))
              (anvil.apply-subst RHS Subst)))))

\\ --- 3. Rewriting inside the supercompiler ---

(define anvil.apply-laws
  Term -> (let New (anvil.rewrite-safely Term (value anvil.*rules*))
               _ (if (= New (anvil.rewrite-safely Term (value anvil.*exact-rules*)))
                     skip
                     (anvil.law-note assumed))
            New)
    where (= (value anvil.*law-mode*) assume)
  Term ->
    (let Exact (anvil.rewrite-safely Term (value anvil.*exact-rules*))
      (if (not (= Exact Term))
          Exact
          (let New (anvil.rewrite-list Term (value anvil.*list-laws*) (value anvil.*law-params*))
               _ (if (and (= New Term) (and (not (anvil.arith? Term)) (anvil.law-matches? Term))) (anvil.law-note condition) skip)
            New))))

(define anvil.law-matches?
  Term -> (or (not (= Term (anvil.rewrite-safely Term (value anvil.*rules*))))
              (not (= Term (anvil.rewrite-safely Term
                             (map (/. L [(hd L) (hd (tl L)) (hd (tl (tl L)))]) (value anvil.*list-laws*)))))))

(define anvil.sc-top
  Body Params -> (anvil.sc (value anvil.*sc-fuel*) Body [] [] Params))

\\ Parameters that no code in reach binds again, so that a name means the parameter.
(define anvil.fixed-params
  Body Params ->
    (let Code [Body | (mapcan (/. F (trap-error [(hd (tl (tl (tl (ps F)))))] (/. E [])))
                              (value anvil.*unfoldable*))]
         Bound (mapcan (fn anvil.binders) Code)
      (mapcan (/. P (if (element? P Bound) [] [P])) Params)))

(define anvil.binders
  [protect _] -> []
  [let X V B] -> [X | (append (anvil.binders V) (anvil.binders B))]
  [lambda X B] -> [X | (anvil.binders B)]
  [X | Xs] -> (append (anvil.binders X) (anvil.binders Xs))
  _ -> [])

\\ Specialise with no laws. Where one could have been used, try again with the laws
\\ that parameters can be checked for.
(define anvil.sc-laws
  _ Body Params -> (anvil.sc-top Body Params) where (= (value anvil.*law-mode*) assume)
  F Body Params ->
    (let Plain (anvil.sc-top Body Params)
      (if (or (not (element? condition (value anvil.*law-notes*)))
              (empty? (value anvil.*list-laws*)))
          Plain
          (anvil.sc-checked F Body Params Plain
            (value anvil.*residual-defs*) (value anvil.*spec-cache*)))))

(define anvil.sc-checked
  F Body Params Plain Defs Cache ->
    (let Notes (value anvil.*law-notes*)
         _ (set anvil.*law-notes* [])
         _ (set anvil.*law-conds* [])
         _ (set anvil.*law-params* (anvil.fixed-params Body Params))
         \\ Code made for either branch is no use to the other.
         _ (set anvil.*spec-cache* [])
         Fast (anvil.sc-top Body Params)
         Conds (value anvil.*law-conds*)
         _ (set anvil.*law-params* [])
         _ (set anvil.*spec-cache* Cache)
      (cases
        (or (empty? Conds) (= Fast Plain))
        (do (set anvil.*law-notes* Notes) (set anvil.*residual-defs* Defs) Plain)

        \\ Each check goes along a list once, and so must save a call that does.
        (< (- (anvil.strict-calls Plain) (anvil.strict-calls Fast)) (length Conds))
        (do (anvil.law-note cost) (set anvil.*residual-defs* Defs) Plain)

        true
        (let Check (gensym (intern (cn (str F) "_proper-list?")))
             V (gensym (protect d))
             _ (set anvil.*residual-defs*
                    [[defun Check [V] [if [cons? V] [Check [tl V]] [= V []]]]
                     | (value anvil.*residual-defs*)])
             _ (anvil.law-note checked)
          [if (anvil.all-of (map (/. P [Check P]) Conds)) Fast Plain]))))

(define anvil.all-of
  [T] -> T
  [T | Ts] -> [and T (anvil.all-of Ts)])

\\ Calls of list functions that E makes whenever it runs to the end.
(define anvil.strict-calls
  [if C _ _] -> (anvil.strict-calls C)
  [and A _] -> (anvil.strict-calls A)
  [or A _] -> (anvil.strict-calls A)
  [let _ V B] -> (+ (anvil.strict-calls V) (anvil.strict-calls B))
  [Q | _] -> 0 where (element? Q [lambda freeze protect])
  [F | Args] -> (+ (if (or (= F append) (anvil.list-fn? F [])) 1 0)
                   (anvil.kl-sum-costs (map (fn anvil.strict-calls) Args) 0))
  _ -> 0)

\\ --- 4. Arithmetic: whole numbers small enough that nothing is rounded ---

\\ Every whole number up to this size is exact on all ports, with 64-bit floats or not.
(define anvil.exact-limit -> 9007199254740992)

(define anvil.size
  N -> (if (< N 0) (- 0 N) N))

(define anvil.arith?
  X -> (or (symbol? X) (and (integer? X) (<= (anvil.size X) (anvil.exact-limit)))) where (not (cons? X))
  [Op A B] -> (and (element? Op [+ - *]) (and (anvil.arith? A) (anvil.arith? B)))
  _ -> false)

(define anvil.arith-vars
  [_ A B] -> (union (anvil.arith-vars A) (anvil.arith-vars B))
  X -> (if (symbol? X) [X] []))

(define anvil.arith-cost
  [* A B] -> (+ 2 (+ (anvil.arith-cost A) (anvil.arith-cost B)))
  [_ A B] -> (+ 1 (+ (anvil.arith-cost A) (anvil.arith-cost B)))
  _ -> 0)

\\ No part of E is larger than this when no variable is larger than M. Past the
\\ limit, the answer is only known to be past it.
(define anvil.arith-size
  [* A B] M -> (anvil.cap-times (anvil.arith-size A M) (anvil.arith-size B M))
  [_ A B] M -> (anvil.cap (+ (anvil.arith-size A M) (anvil.arith-size B M)))
  X M -> (if (symbol? X) M (anvil.size X)))
(define anvil.cap
  N -> (if (> N (anvil.exact-limit)) (+ 1 (anvil.exact-limit)) N))
\\ A zero could hide a part past the limit, so count it as one.
(define anvil.cap-times
  A B -> (let X (max 1 A)
              Y (max 1 B)
           (if (> X (/ (anvil.exact-limit) Y)) (+ 1 (anvil.exact-limit)) (* X Y))))

\\ The largest power of two, from M down, that keeps both exact; 0 if under 2^15.
(define anvil.arith-range
  _ _ M -> 0 where (< M 32768)
  A B M -> (if (and (<= (anvil.arith-size A M) (anvil.exact-limit))
                    (<= (anvil.arith-size B M) (anvil.exact-limit)))
               M
               (anvil.arith-range A B (/ M 2))))

\\ Polynomials: [[Variables | Coefficient] ...], both sorted, with no zero coefficient.
(define anvil.poly
  [+ A B] -> (anvil.poly-add (anvil.poly A) (anvil.poly B))
  [- A B] -> (anvil.poly-add (anvil.poly A) (anvil.poly-times [[[] | -1]] (anvil.poly B)))
  [* A B] -> (anvil.poly-times (anvil.poly A) (anvil.poly B))
  0 -> []
  X -> (if (symbol? X) [[[X] | 1]] [[[] | X]]))

(define anvil.poly-add
  [] Q -> Q
  [T | P] Q -> (anvil.poly-add P (anvil.poly-insert T Q)))

(define anvil.poly-insert
  T [] -> [T]
  [V | C] [[V | D] | Q] -> (if (= 0 (+ C D)) Q [[V | (+ C D)] | Q])
  [V | C] [[W | D] | Q] -> (if (anvil.vars-before? V W)
                               [[V | C] [W | D] | Q]
                               [[W | D] | (anvil.poly-insert [V | C] Q)]))

(define anvil.vars-before?
  _ [] -> true
  [] _ -> false
  [X | Xs] [X | Ys] -> (anvil.vars-before? Xs Ys)
  [X | _] [Y | _] -> (anvil.str< (str X) (str Y)))

(define anvil.poly-times
  [] _ -> []
  [[V | C] | P] Q ->
    (anvil.poly-add (map (/. T [(anvil.sort-in V (hd T)) | (* C (tl T))]) Q)
                    (anvil.poly-times P Q)))

(define anvil.sort-in
  [] Ys -> Ys
  [X | Xs] Ys -> (anvil.sort-in Xs (anvil.sort-in-one X Ys)))
(define anvil.sort-in-one
  X [] -> [X]
  X [Y | Ys] -> (if (anvil.str< (str Y) (str X)) [Y | (anvil.sort-in-one X Ys)] [X Y | Ys]))

\\ The polynomial written out, least to do first.
(define anvil.poly-code
  [] -> 0
  [[V | C] | P] -> (anvil.poly-code-more P (anvil.term-code V C)))
(define anvil.poly-code-more
  [] Code -> Code
  [[V | C] | P] Code ->
    (anvil.poly-code-more P
      (if (< C 0) [- Code (anvil.term-code V (- 0 C))] [+ Code (anvil.term-code V C)])))
(define anvil.term-code
  [] C -> C
  [X | Xs] 1 -> (anvil.times-code Xs X)
  [X | Xs] C -> (anvil.times-code Xs [* C X]))
(define anvil.times-code
  [] Code -> Code
  [X | Xs] Code -> (anvil.times-code Xs [* Code X]))

(define anvil.fold-arith
  [Op A B] -> (let X (anvil.fold-arith A)
                   Y (anvil.fold-arith B)
                (if (and (integer? X) (integer? Y)) (anvil.arith-op Op X Y) [Op X Y]))
  X -> X)
(define anvil.arith-op
  + X Y -> (+ X Y)
  - X Y -> (- X Y)
  * X Y -> (* X Y))

\\ Was anything said in the source about the arithmetic functions?
(define anvil.arith-laws?
  -> (anvil.some? (/. Op (or (element? Op (value anvil.*ac-ops*))
                             (anvil.some? (/. R (> (occurrences Op (egraph.rule-lhs R)) 0))
                                          (value anvil.*egraph-rules*))))
                  [+ *]))

(define anvil.guard-arith
  Expr -> (if (anvil.arith-laws?)
              (anvil.guard-arith-h (append (value anvil.*egraph-rules*) (anvil.structural-egraph-rules)) Expr)
              Expr))

(define anvil.guard-arith-h
  _ [protect X] -> [protect X]
  Rules [let X V B] ->
    (let E (anvil.flat-arith [let X V B])
      (if (= E fail)
          [let X (anvil.guard-arith-h Rules V) (anvil.guard-arith-h Rules B)]
          (anvil.guard-arith-site E [let X V B] Rules)))
  Rules [lambda X B] -> [lambda X (anvil.guard-arith-h Rules B)]
  Rules [Op | Args] ->
    (if (anvil.arith? [Op | Args])
        (anvil.guard-arith-site [Op | Args] [Op | Args] Rules)
        [Op | (map (/. A (anvil.guard-arith-h Rules A)) Args)])
  _ X -> X)

\\ Steps of arithmetic named by lets, as one expression, when each is used once.
(define anvil.flat-arith
  [let X V B] ->
    (let E (anvil.flat-arith V)
         F (if (= E fail) fail (anvil.flat-arith B))
      (if (and (not (= F fail)) (= 1 (occurrences X F))) (subst E X F) fail))
  X -> (if (anvil.arith? X) X fail))

\\ Code, which computes E, or a cheaper form that is the same polynomial when every variable is a
\\ whole number small enough for both forms to be exact.
(define anvil.guard-arith-site
  E Code Rules ->
    (let Found (anvil.egraph-extract-default E Rules)
         Other (if (anvil.arith? Found) Found E)
         M (anvil.arith-range E Other 1099511627776)
      (if (= M 0)
          Code
          (let P (anvil.poly E)
               Long (anvil.poly-code P)
               Short (if (= P (anvil.poly Other)) (anvil.fold-arith Other) E)
               Best (if (< (anvil.arith-cost Long) (anvil.arith-cost Short)) Long Short)
               Saved (- (anvil.arith-cost E) (anvil.arith-cost Best))
               Vars (anvil.arith-vars E)
            (cases (<= Saved 0) Code
                   (empty? Vars) Code
                   (<= Saved (anvil.range-check-cost (length Vars))) (do (anvil.law-note cost) Code)
                   true (do (anvil.law-note checked)
                            [if (anvil.all-of (map (/. V (anvil.range-check V M)) Vars)) Best Code]))))))

(define anvil.range-check
  V M -> [and [integer? V] [and [<= (- 0 M) V] [<= V M]]])

\\ In additions. Measured: see docs/laws.md.
(define anvil.range-check-cost
  N -> (+ 4 (* 3 N)))

\\ --- 5. Telling the user ---

(define anvil.report-laws
  F -> (let Notes (value anvil.*law-notes*)
            Say (/. Text (output "[ANVIL] ~A: ~A~%" F Text))
         (do (if (or (element? checked Notes) (element? assumed Notes))
                 (set anvil.*law-fns* (adjoin F (value anvil.*law-fns*)))
                 skip)
             (if (element? checked Notes)
                 (Say "uses a law after checking the inputs, and the original code if they do not qualify")
                 skip)
             (if (element? assumed Notes)
                 (Say "uses laws with no check, so other inputs (decimals, very large numbers, improper lists) can give different results")
                 skip)
             (if (element? cost Notes)
                 (Say "a law was not used, because checking the inputs would cost more than it saves")
                 skip)
             (if (element? condition Notes)
                 (Say "a law was not used, because there is no check for when it holds")
                 skip))))
