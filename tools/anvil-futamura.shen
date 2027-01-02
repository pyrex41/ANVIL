\\ tools/anvil-futamura.shen
\\ Proof-Guided KLambda Supercompiler & 1st Futamura Specializer for ANVIL / Shen-JIT.
\\ Includes:
\\   - Positive information propagation across if / cond / and / or
\\   - Proved equational & Maude rewrite rules applied directly to KLambda ASTs
\\   - Homeomorphic Embedding (Kruskal's Tree Theorem whistle)
\\   - Cross-function unfolding & recursive configuration folding into residual defuns

(set anvil.*unfoldable* [])
(set anvil.*residual-defs* [])
(set anvil.*spec-cache* [])
(set anvil.*sc-fuel* 256)
\\ Nested calls that may be unfolded. Code that holds a program needs one or
\\ more for each instruction, so its size is added.
(define anvil.fuel-for
  Expr -> (+ (value anvil.*sc-fuel*) (anvil.code-size Expr)))
(define anvil.code-size
  [X | Y] -> (+ (anvil.code-size X) (anvil.code-size Y))
  _ -> 1)
(set anvil.*last-egraph-alts* [])
(set anvil.*bundle-variants* [])

(define anvil.allow-unfold
  Fns -> (set anvil.*unfoldable* (union Fns (value anvil.*unfoldable*))))

\\ --- 1. Staticness, Pure Evaluation & Environment Helpers ---

(define anvil.literal?
  X -> (or (number? X) (string? X) (boolean? X) (= X [])))

(define anvil.kl-reserved?
  S -> (element? S [if let lambda cond and or trap-error do freeze thaw protect
                    cons hd tl cons? = + - * / > < >= <= not empty? number? string? symbol?
                    true false []]))

(define anvil.static-atom?
  X _ -> true where (anvil.literal? X)
  X DynVars -> (and (symbol? X) (not (element? X DynVars)))
  _ _ -> false)

\\ A constructor tree [cons ...] built purely of literals/static symbols/dynamic vars
\\ is safe to substitute into let bodies for deforestation.
(define anvil.pure-term?
  X _ -> true where (anvil.literal? X)
  X _ -> true where (symbol? X)
  [protect _] _ -> true
  [cons A B] DynVars -> (and (anvil.pure-term? A DynVars) (anvil.pure-term? B DynVars))
  _ _ -> false)

(define anvil.lookup-env
  X Env -> (let Hit (assoc X Env)
             (if (cons? Hit) (tl Hit) X))
    where (symbol? X)
  X _ -> X)

\\ After (= X Y) is found true, X is replaced by Y, if being equal to Y means
\\ being Y. It does not for numbers: a whole number equals the same number kept as
\\ a decimal, but multiplying one can overflow where the other does not.
(define anvil.propagate-eq
  [= X Y] Env DynVars -> [[X | Y] | Env]
    where (and (symbol? X) (element? X DynVars) (anvil.equal-is-same? Y DynVars))
  [= Y X] Env DynVars -> [[X | Y] | Env]
    where (and (symbol? X) (element? X DynVars) (anvil.equal-is-same? Y DynVars))
  [and A B] Env DynVars ->
    (anvil.propagate-eq B (anvil.propagate-eq A Env DynVars) DynVars)
  _ Env _ -> Env)

(define anvil.equal-is-same?
  [protect _] _ -> true
  [cons A B] DynVars -> (and (anvil.equal-is-same? A DynVars) (anvil.equal-is-same? B DynVars))
  X DynVars -> (and (not (number? X)) (anvil.static-atom? X DynVars)))

(define anvil.pure-num-op?
  Op -> (element? Op [+ - * > < >= <=]))

\\ A subterm is discarded only if it is pure: an expression that may print,
\\ assign or fail has to run as often as it did, and in the same order.
(define anvil.eval-pure
  [hd [cons A B]] _ -> A where (anvil.sure-expr? B)
  [tl [cons A B]] _ -> B where (anvil.sure-expr? A)
  [cons? [cons A B]] _ -> true where (anvil.sure-expr? [cons A B])
  [cons? []] _ -> false
  [cons? X] DynVars -> false where (anvil.static-atom? X DynVars)
  [empty? []] _ -> true
  [empty? [cons A B]] _ -> false where (anvil.sure-expr? [cons A B])
  [not true] _ -> false
  [not false] _ -> true
  [= X X] _ -> true where (anvil.sure-expr? X)
  [= [cons A B] []] _ -> false where (anvil.sure-expr? [cons A B])
  [= [] [cons A B]] _ -> false where (anvil.sure-expr? [cons A B])
  [= [cons A B] [cons C D]] DynVars ->
    (let E1 (anvil.eval-pure [= A C] DynVars)
      (cases (and (= E1 false) (anvil.sure-expr? [cons B D])) false
             (= E1 true) (anvil.eval-pure [= B D] DynVars)
             true [= [cons A B] [cons C D]]))
  [= A B] DynVars -> (= A B)
    where (and (anvil.static-atom? A DynVars) (anvil.static-atom? B DynVars))
  \\ Left for the program to do if it fails, as it does on overflow.
  [Op A B] _ -> (trap-error (eval-kl [Op A B]) (/. E [Op A B]))
    where (and (anvil.pure-num-op? Op) (number? A) (number? B))
  [number? X] DynVars -> (number? X) where (anvil.static-atom? X DynVars)
  [string? X] DynVars -> (string? X) where (anvil.static-atom? X DynVars)
  [symbol? X] DynVars -> (symbol? X) where (anvil.static-atom? X DynVars)
  Expr _ -> Expr)

(define anvil.free-vars
  X Bound DynVars Acc ->
    (if (and (symbol? X) (element? X DynVars) (not (element? X Bound)))
        (adjoin X Acc)
        Acc)
    where (not (cons? X))
  [lambda V Body] Bound DynVars Acc -> (anvil.free-vars Body [V | Bound] DynVars Acc)
  [let V Val Body] Bound DynVars Acc ->
    (anvil.free-vars Body [V | Bound] DynVars (anvil.free-vars Val Bound DynVars Acc))
  [protect _] _ _ Acc -> Acc
  [_ | Args] Bound DynVars Acc -> (anvil.free-vars-list Args Bound DynVars Acc)
  _ _ _ Acc -> Acc)

(define anvil.free-vars-list
  [] _ _ Acc -> Acc
  [X | Xs] Bound DynVars Acc ->
    (anvil.free-vars-list Xs Bound DynVars (anvil.free-vars X Bound DynVars Acc)))

\\ An argument is partially static if it is a literal, quoted constant, static symbol,
\\ or constructor-headed [cons ...] spine.
(define anvil.has-static?
  X _ -> true where (anvil.literal? X)
  [protect _] _ -> true
  [cons _ _] _ -> true
  X DynVars -> (and (symbol? X) (not (element? X DynVars)))
  _ _ -> false)

\\ --- 2. Homeomorphic Embedding Whistle (S <| T) ---
\\ Kruskal's Tree Theorem guarantees termination of positive supercompilation.

(define anvil.dyn-var?
  X DynVars -> (and (symbol? X) (element? X DynVars)))

(define anvil.sum-sizes
  [] Acc -> Acc
  [[Sz | _] | Rest] Acc -> (anvil.sum-sizes Rest (+ Sz Acc)))

(define anvil.annotate-size
  [F | Args] ->
    (let SArgs (map (fn anvil.annotate-size) Args)
      [(+ 1 (anvil.sum-sizes SArgs 0)) | [F | SArgs]])
  Atom -> [1 | Atom])

(define anvil.embed?
  S T DynVars ->
    (anvil.embed-sized? (anvil.annotate-size S) (anvil.annotate-size T) DynVars))

(define anvil.embed-sized?
  [SzS | _] [SzT | _] _ -> false where (> SzS SzT)
  [_ | S] [_ | T] DynVars -> true where (and (anvil.dyn-var? S DynVars) (anvil.dyn-var? T DynVars))
  [_ | S] [_ | T] _ -> true where (and (number? S) (number? T))
  [_ | S] [_ | S] _ -> true where (not (cons? S))
  SNode [_ | [F | TArgs]] DynVars ->
    (or (anvil.embed-couple-sized? SNode [F | TArgs] DynVars)
        (anvil.some? (/. Ti (anvil.embed-sized? SNode Ti DynVars)) TArgs))
  _ _ _ -> false)

(define anvil.embed-couple-sized?
  [_ | [F | SArgs]] [F | TArgs] DynVars ->
    (and (= (length SArgs) (length TArgs))
         (anvil.embed-all-sized? SArgs TArgs DynVars))
  _ _ _ -> false)

(define anvil.embed-all-sized?
  [] [] _ -> true
  [S | Ss] [T | Ts] DynVars ->
    (and (anvil.embed-sized? S T DynVars) (anvil.embed-all-sized? Ss Ts DynVars))
  _ _ _ -> false)

\\ --- 2b. Keeping effects: what may be dropped, copied or moved ---

\\ What is known of X no longer holds where X is bound again.
(define anvil.forget
  _ [] -> []
  X [[Y | V] | Env] -> (if (or (= X Y) (anvil.free-sym? X V))
                           (anvil.forget X Env)
                           [[Y | V] | (anvil.forget X Env)]))

\\ Sure expressions have a value and no effect, so they may be dropped.
\\ Arithmetic is not among them: it fails if it is given something else.
(define anvil.sure-expr?
  [protect _] -> true
  X -> true where (not (cons? X))
  [cons A B] -> (and (anvil.sure-expr? A) (anvil.sure-expr? B))
  X -> (anvil.sure-test? X))

\\ The same for a test, whose value must also be true or false.
(define anvil.sure-test?
  X -> (boolean? X) where (not (cons? X))
  [not A] -> (anvil.sure-test? A)
  [Op | Args] -> (every? (fn anvil.sure-expr?) Args)
    where (element? Op [= cons? number? string? symbol? boolean?])
  _ -> false)

\\ Quiet expressions can fail but have no other effect, so they can change
\\ places with each other.
(define anvil.quiet-expr?
  [protect _] -> true
  X -> true where (not (cons? X))
  [Op | Args] -> (and (symbol? Op)
                      (or (element? Op [hd tl /]) (anvil.pure-op? Op))
                      (every? (fn anvil.quiet-expr?) Args)))

(define anvil.impure-pairs
  Pairs -> (anvil.pairs-without (fn anvil.sure-expr?) Pairs))

(define anvil.pairs-without
  _ [] -> []
  Ok? [[_ | E] | Ps] -> (anvil.pairs-without Ok? Ps) where (Ok? E)
  Ok? [P | Ps] -> [P | (anvil.pairs-without Ok? Ps)])

\\ Call was matched with Subst. What is not pure must have matched only once,
\\ and may not be moved ahead of something in Call that has effects.
(define anvil.safe-match?
  [_ | Args] Subst ->
    (let Impure (anvil.impure-pairs Subst)
      (or (empty? Impure)
          (and (every? (/. P (= 1 (occurrences (hd P) Args))) Impure)
               (every? (fn anvil.quiet-expr?) Args)))))

\\ Body with each variable bound to its expression. Pairs are in the order in
\\ which the expressions run.
(define anvil.bind-in-order
  Pairs Body -> (anvil.apply-kl-subst Body Pairs)
    where (anvil.direct? (anvil.impure-pairs Pairs) Body)
  [[X | E] | Pairs] Body -> (anvil.bind-in-order Pairs (anvil.kl-subst E X Body))
    where (anvil.sure-expr? E)
  [[X | E] | Pairs] Body -> [let X E (anvil.bind-in-order Pairs Body)]
  [] Body -> Body)

\\ They can be written into a call if the order does not matter.
(define anvil.direct?
  [] _ -> true
  Impure [F | Args] ->
    (and (every? (/. A (or (not (cons? A)) (= (hd A) protect))) Args)
         (not (anvil.kl-reserved? F))
         (every? (/. P (= 1 (occurrences (hd P) Args))) Impure)
         (or (empty? (tl Impure))
             (every? (/. P (anvil.quiet-expr? (tl P))) Impure)))
  _ _ -> false)

\\ A law is about numbers, so it may drop arithmetic that would fail on others.
\\ It may also copy or swap its variables, so what is not pure may match
\\ only one variable, which is used once on each side.
(define anvil.rewrite-safely
  Term [] -> Term
  Term [[LHS RHS Vars] | Rules] ->
    (let Subst (anvil.match LHS Term Vars [])
      (if (or (= Subst fail)
              (not (anvil.law-applies? LHS RHS (anvil.pairs-without (fn anvil.pure-expr?) Subst))))
          (anvil.rewrite-safely Term Rules)
          (anvil.apply-subst RHS Subst))))

(define anvil.law-applies?
  _ _ [] -> true
  LHS RHS [[X | _]] -> (and (= 1 (occurrences X LHS)) (= 1 (occurrences X RHS)))
  _ _ _ -> false)

\\ --- 3. Instance / Renaming Check, Whistle & MSG Generalization ---

\\ Entries are [Call Function Vars], and have the call with its sizes after that
\\ while it is being specialised. An instance of a call is not smaller than it, and
\\ nor is a call that it is embedded in, which rules out most of them at once.
(define anvil.find-fold
  Call Entries -> (anvil.find-fold-h (anvil.size-if-seen Call Entries) Call Entries))

(define anvil.size-if-seen
  _ [] -> []
  [F | Args] [[[F | _] | _] | _] -> (anvil.annotate-size [F | Args])
  Call [_ | Rest] -> (anvil.size-if-seen Call Rest))

(define anvil.too-big?
  [[Size | _]] [Size2 | _] -> (> Size Size2)
  _ _ -> false)

(define anvil.find-fold-h
  _ _ [] -> []
  Sized Call [[AncCall ResFn AncVars | AncSized] | Rest] ->
    (let Subst (if (or (not (= (hd AncCall) (hd Call))) (anvil.too-big? AncSized Sized))
                   fail
                   (anvil.match AncCall Call AncVars []))
      (if (or (= Subst fail) (not (anvil.safe-match? AncCall Subst)))
          (anvil.find-fold-h Sized Call Rest)
          \\ Values can mention the same variables, so name the parameters afresh.
          (let Fresh (map (/. V [V | (gensym (protect b))]) AncVars)
               Pairs (map (/. P [(anvil.apply-subst (hd P) Fresh) | (tl P)]) (reverse Subst))
            (anvil.bind-in-order Pairs [ResFn | (map (fn tl) Fresh)])))))

(define anvil.find-whistle
  Call Stack DynVars -> (anvil.find-whistle-h (anvil.size-if-seen Call Stack) Call Stack DynVars))

(define anvil.find-whistle-h
  _ _ [] _ -> []
  Sized Call [[AncCall ResFn AncVars AncSized] | Rest] DynVars ->
    (if (and (= (hd Call) (hd AncCall))
             (and (not (anvil.too-big? [AncSized] Sized))
                  (anvil.embed-sized? AncSized Sized (union AncVars DynVars))))
        [AncCall ResFn AncVars]
        (anvil.find-whistle-h Sized Call Rest DynVars)))

\\ Most Specific Generalization (MSG) of two terms: keeps identical structure,
\\ replaces differing subterms with fresh dynamic variables and records bindings.
(define anvil.msg
  S T Bindings -> [S Bindings] where (= S T)
  [F | Ss] [F | Ts] Bindings ->
    (if (= (length Ss) (length Ts))
        (let Res (anvil.msg-list Ss Ts Bindings)
          [[F | (hd Res)] (hd (tl Res))])
        (let V (gensym (protect g))
          [V [[V | [F | Ts]] | Bindings]]))
  _ T Bindings ->
    (let V (gensym (protect g))
      [V [[V | T] | Bindings]]))

(define anvil.msg-list
  [] [] Bindings -> [[] Bindings]
  [S | Ss] [T | Ts] Bindings ->
    (let R1 (anvil.msg S T Bindings)
         R2 (anvil.msg-list Ss Ts (hd (tl R1)))
      [[(hd R1) | (hd R2)] (hd (tl R2))]))

\\ True capture-avoiding substitution in KLambda ASTs (alpha-renames binders on capture).
(define anvil.free-sym?
  _ [protect _] -> false
  X [lambda V Body] -> (if (= V X) false (anvil.free-sym? X Body))
  X [let V Val Body] ->
    (or (anvil.free-sym? X Val)
        (if (= V X) false (anvil.free-sym? X Body)))
  X [H | T] -> (or (anvil.free-sym? X H) (anvil.free-sym? X T))
  X Y -> (= X Y))

(define anvil.kl-subst
  Val X Y -> Val where (= X Y)
  _ _ Y -> Y where (not (cons? Y))
  _ _ [protect E] -> [protect E]
  Val X [lambda V Body] ->
    (cases (= V X) [lambda V Body]
           (anvil.free-sym? V Val)
           (let Fresh (gensym (protect a))
                Renamed (anvil.kl-subst Fresh V Body)
             [lambda Fresh (anvil.kl-subst Val X Renamed)])
           true [lambda V (anvil.kl-subst Val X Body)])
  Val X [let V Bind Body] ->
    (let NewBind (anvil.kl-subst Val X Bind)
      (cases (= V X) [let V NewBind Body]
             (anvil.free-sym? V Val)
             (let Fresh (gensym (protect a))
                  Renamed (anvil.kl-subst Fresh V Body)
               [let Fresh NewBind (anvil.kl-subst Val X Renamed)])
             true [let V NewBind (anvil.kl-subst Val X Body)]))
  Val X [H | T] -> [(anvil.kl-subst Val X H) | (anvil.kl-subst Val X T)])

(define anvil.bind-params
  [] [] Body _ -> Body
  [P | Ps] [A | As] Body DynVars ->
    (if (anvil.pure-term? A DynVars)
        (anvil.bind-params Ps As (anvil.kl-subst A P Body) DynVars)
        [let P A (anvil.bind-params Ps As Body DynVars)]))

(define anvil.zip-alist
  [] [] -> []
  [K | Ks] [V | Vs] -> [[K | V] | (anvil.zip-alist Ks Vs)])

(define anvil.apply-kl-subst
  Expr [] -> Expr
  Expr [[K | V] | Rest] -> (anvil.apply-kl-subst (anvil.kl-subst V K Expr) Rest))

\\ --- 4. Supercompiling Driver (1st Futamura Projection + Proved Laws) ---

\\ A list of constants, such as a program. There is nothing to do in it.
(define anvil.data?
  [cons A B] Env DynVars -> (and (anvil.data? A Env DynVars) (anvil.data? B Env DynVars))
  [protect _] _ _ -> true
  X _ _ -> true  where (anvil.literal? X)
  X Env DynVars -> (and (symbol? X) (and (not (element? X DynVars)) (empty? (assoc X Env)))))

(define anvil.sc
  0 Expr _ _ _ -> Expr
  _ X Env _ _ -> (anvil.lookup-env X Env) where (symbol? X)
  _ [protect X] _ _ _ -> [protect X]
  _ [cons A B] Env _ DynVars -> [cons A B]  where (anvil.data? [cons A B] Env DynVars)

  Fuel [and A B] Env Stack DynVars ->
    (let DA (anvil.sc Fuel A Env Stack DynVars)
      (cases (= DA false) false
             (= DA true) (anvil.sc Fuel B Env Stack DynVars)
             true
             (let DB (anvil.sc Fuel B (anvil.propagate-eq DA Env DynVars) Stack DynVars)
               (cases (and (= DB false) (anvil.sure-test? DA)) false
                      (= DB true) DA
                      true [and DA DB]))))

  Fuel [or A B] Env Stack DynVars ->
    (let DA (anvil.sc Fuel A Env Stack DynVars)
      (cases (= DA true) true
             (= DA false) (anvil.sc Fuel B Env Stack DynVars)
             true
             (let DB (anvil.sc Fuel B Env Stack DynVars)
               (cases (and (= DB true) (anvil.sure-test? DA)) true
                      (= DB false) DA
                      true [or DA DB]))))

  Fuel [if Cond Then Else] Env Stack DynVars ->
    (let DCond (anvil.sc Fuel Cond Env Stack DynVars)
      (cases (= DCond true)  (anvil.sc Fuel Then Env Stack DynVars)
             (= DCond false) (anvil.sc Fuel Else Env Stack DynVars)
             true
             (let PosEnv (anvil.propagate-eq DCond Env DynVars)
                  DThen  (anvil.sc Fuel Then PosEnv Stack DynVars)
                  DElse  (anvil.sc Fuel Else Env Stack DynVars)
               (if (and (= DThen DElse) (anvil.sure-test? DCond))
                   DThen
                   [if DCond DThen DElse]))))

  Fuel [cond | Clauses] Env Stack DynVars ->
    (anvil.sc-cond Fuel Clauses Env Stack DynVars)

  Fuel [let X Val Body] Env Stack DynVars ->
    (let DVal (anvil.sc Fuel Val Env Stack DynVars)
         InnerDyn (adjoin X DynVars)
      (if (and (anvil.pure-term? DVal DynVars)
               (or (not (cons? DVal))
                   (= (hd DVal) protect)
                   (<= (occurrences X Body) 1)))
          (anvil.sc Fuel (anvil.kl-subst DVal X Body) (anvil.forget X Env) Stack DynVars)
          (let DBody (anvil.sc Fuel Body (anvil.forget X Env) Stack InnerDyn)
            (if (= DBody X) DVal [let X DVal DBody]))))

  Fuel [lambda X Body] Env Stack DynVars ->
    [lambda X (anvil.sc Fuel Body (anvil.forget X Env) Stack (adjoin X DynVars))]

  Fuel [freeze Body] Env Stack DynVars ->
    [freeze (anvil.sc Fuel Body Env Stack DynVars)]

  Fuel [do A B] Env Stack DynVars ->
    [do (anvil.sc Fuel A Env Stack DynVars)
        (anvil.sc Fuel B Env Stack DynVars)]

  Fuel [Op | Args] Env Stack DynVars ->
    (let DArgs (map (/. A (anvil.sc Fuel A Env Stack DynVars)) Args)
         Folded (anvil.eval-pure [Op | DArgs] DynVars)
         Rewritten (if (cons? Folded)
                       (anvil.apply-laws Folded)
                       Folded)
      (if (not (= Rewritten Folded))
          (anvil.sc (- Fuel 1) Rewritten Env Stack DynVars)
          (anvil.sc-call Fuel Rewritten Env Stack DynVars)))

  _ X _ _ _ -> X)

(define anvil.sc-cond
  _ [] _ _ _ -> [simple-error "cond fallthrough"]
  Fuel [[Test Expr] | Rest] Env Stack DynVars ->
    (let DTest (anvil.sc Fuel Test Env Stack DynVars)
      (cases (= DTest true)  (anvil.sc Fuel Expr Env Stack DynVars)
             (= DTest false) (anvil.sc-cond Fuel Rest Env Stack DynVars)
             true
             (let PosEnv (anvil.propagate-eq DTest Env DynVars)
                  DExpr  (anvil.sc Fuel Expr PosEnv Stack DynVars)
                  DRest  (anvil.sc-cond Fuel Rest Env Stack DynVars)
               (if (and (= DExpr DRest) (anvil.sure-test? DTest))
                   DExpr
                   [if DTest DExpr DRest])))))

(define anvil.sc-call
  0 Expr _ _ _ -> Expr
  Fuel [F | Args] Env Stack DynVars ->
    (let FoldHit (if (element? F (value anvil.*unfoldable*))
                     (anvil.find-fold [F | Args] (append Stack (value anvil.*spec-cache*)))
                     [])
      (cases
        (cons? FoldHit) FoldHit

        (and (element? F (value anvil.*unfoldable*))
             (anvil.some? (/. A (anvil.has-static? A DynVars)) Args))
        (let Whistle (anvil.find-whistle [F | Args] Stack DynVars)
          (if (cons? Whistle)
              \\ Whistle blew! Generalize AncCall and Call via MSG if that abstracts
              \\ at least one static subterm, then specialize the generalized call once.
              (let AncCall (hd Whistle)
                   Gen (anvil.msg AncCall [F | Args] [])
                   GenExpr (hd Gen)
                   Bindings (reverse (hd (tl Gen)))
                   GenVars (union (map (fn hd) Bindings) DynVars)
                   AlreadySeen (anvil.find-fold GenExpr (append Stack (value anvil.*spec-cache*)))
                (cases
                  (and (cons? AlreadySeen) (anvil.safe-match? GenExpr Bindings))
                  (anvil.bind-in-order Bindings AlreadySeen)

                  (and (cons? Bindings)
                       (anvil.safe-match? GenExpr Bindings)
                       (not (= GenExpr [F | Args]))
                       (anvil.some? (/. A (anvil.has-static? A GenVars)) (tl GenExpr))
                       (= [] (anvil.find-whistle GenExpr Stack GenVars)))
                  (let Spec (anvil.unfold-and-memo (- Fuel 1) F (tl GenExpr) Env Stack GenVars)
                    (anvil.bind-in-order Bindings Spec))

                  true [F | Args]))
              (anvil.unfold-and-memo Fuel F Args Env Stack DynVars)))

        true [F | Args]))
  _ Atom _ _ _ -> Atom)

(define anvil.unfold-and-memo
  Fuel F Args Env Stack DynVars ->
    (anvil.unfold-defun (trap-error (ps F) (/. E [])) Fuel F Args Env Stack DynVars))

(define anvil.unfold-defun
  [defun F Params Body] Fuel F Args Env Stack DynVars ->
    (if (= (length Params) (length Args))
        (let Call [F | Args]
             \\ In the order of the call, so that arguments are still run in order.
             LiveVars (reverse (anvil.free-vars Call [] DynVars []))
             ResFn (gensym (intern (cn (str F) "_spec")))
             FreshParams (map (/. Unused (gensym (protect d))) LiveVars)
             ParamSubst (anvil.zip-alist LiveVars FreshParams)
             GenCall (anvil.apply-kl-subst Call ParamSubst)
             GenArgs (tl GenCall)
             Inlined (anvil.bind-params Params GenArgs Body FreshParams)
             NewStack [[GenCall ResFn FreshParams (anvil.annotate-size GenCall)] | Stack]
             SpecBody (anvil.sc (- Fuel 1) Inlined [] NewStack FreshParams)
          (if (= 0 (occurrences ResFn SpecBody))
              \\ Non-recursive specialization: inline directly with zero wrapper overhead!
              (anvil.apply-kl-subst SpecBody (anvil.zip-alist FreshParams LiveVars))
              (do (set anvil.*residual-defs*
                       [[defun ResFn FreshParams SpecBody] | (value anvil.*residual-defs*)])
                  (set anvil.*spec-cache*
                       [[GenCall ResFn FreshParams] | (value anvil.*spec-cache*)])
                  [ResFn | LiveVars])))
        [F | Args])
  _ _ F Args _ _ _ -> [F | Args])

\\ --- 5. Native `-m egraph` Bidirectional Saturation & Cost-Guided KLambda Extraction ---

(define anvil.kl-sum-costs
  [] Acc -> Acc
  [C | Cs] Acc -> (anvil.kl-sum-costs Cs (+ Acc C)))

\\ Cost model for KLambda AST extraction:
\\   leaves: 1 | cheap ops (+,-,cmp,hd,tl): 2 | mul/div: 4 | allocs (cons,append): 10 | calls: 12
(define anvil.kl-cost
  _ [] -> 1
  Op Costs ->
    (let Base (cases (element? Op [+ - and or not = < > <= >= hd tl cons? empty?]) 2
                     (element? Op [* /]) 4
                     (element? Op [cons append absvector]) 10
                     true 12)
      (+ Base (anvil.kl-sum-costs Costs 0))))

(define anvil.kl-cost-size
  _ [] -> 1
  _ Costs -> (+ 1 (anvil.kl-sum-costs Costs 0)))

(define anvil.kl-cost-min-alloc
  _ [] -> 1
  Op Costs ->
    (let Base (cases (element? Op [+ - and or not = < > <= >= hd tl cons? empty?]) 1
                     (element? Op [* /]) 4
                     (element? Op [cons append absvector]) 50
                     true 8)
      (+ Base (anvil.kl-sum-costs Costs 0))))

(define anvil.kl-cost-min-mul
  _ [] -> 1
  Op Costs ->
    (let Base (cases (element? Op [+ - and or not = < > <= >= hd tl cons? empty?]) 1
                     (element? Op [* /]) 20
                     (element? Op [cons append absvector]) 10
                     true 12)
      (+ Base (anvil.kl-sum-costs Costs 0))))

(define anvil.pure-op?
  Op -> (or (element? Op [+ - * = < > <= >= not cons cons? empty?
                          number? string? symbol? boolean? append])
            (element? Op (value anvil.*verified-fns*))))

(define anvil.pure-expr?
  [protect _] -> true
  X -> true where (not (cons? X))
  [Op | Args] -> (and (symbol? Op)
                      (anvil.pure-op? Op)
                      (every? (fn anvil.pure-expr?) Args)))

(define anvil.egraph-pure-expr?
  Expr -> (anvil.pure-expr? Expr))

(define anvil.bundle-active?
  -> (not (= (value anvil.*buri-bundle-dir*) "")))

(define anvil.egraph-extract-default
  Expr Rules ->
    (let G (egraph.new)
         Root (egraph.add G Expr)
         _ (egraph.saturate! G Rules 6 1000)
      (egraph.extract G Root (fn anvil.kl-cost))))

(define anvil.egraph-extract-profiles
  Expr Rules ->
    (let G (egraph.new)
         Root (egraph.add G Expr)
         _ (egraph.saturate! G Rules 6 1000)
         Default (egraph.extract G Root (fn anvil.kl-cost))
         Size (egraph.extract G Root (fn anvil.kl-cost-size))
         MinAlloc (egraph.extract G Root (fn anvil.kl-cost-min-alloc))
         MinMul (egraph.extract G Root (fn anvil.kl-cost-min-mul))
      [Default [["size" Size] ["min-alloc" MinAlloc] ["min-mul" MinMul]]]))

(define anvil.egraph-wrap
  Op ArgsResults ->
    [[Op | (map (fn hd) ArgsResults)]
     [Op | (map (/. R (hd (tl R))) ArgsResults)]
     [Op | (map (/. R (hd (tl (tl R)))) ArgsResults)]
     [Op | (map (/. R (hd (tl (tl (tl R))))) ArgsResults)]])

(define anvil.egraph-pass-all
  [protect X] _ -> [[protect X] [protect X] [protect X] [protect X]]
  [if C T E] Rules ->
    (anvil.egraph-wrap if [(anvil.egraph-pass-all C Rules)
                           (anvil.egraph-pass-all T Rules)
                           (anvil.egraph-pass-all E Rules)])
  [let X Val Body] Rules ->
    (anvil.egraph-wrap let [[X X X X]
                            (anvil.egraph-pass-all Val Rules)
                            (anvil.egraph-pass-all Body Rules)])
  [lambda X Body] Rules ->
    (anvil.egraph-wrap lambda [[X X X X]
                               (anvil.egraph-pass-all Body Rules)])
  [do A B] Rules ->
    (anvil.egraph-wrap do [(anvil.egraph-pass-all A Rules)
                           (anvil.egraph-pass-all B Rules)])
  [and A B] Rules ->
    (anvil.egraph-wrap and [(anvil.egraph-pass-all A Rules)
                            (anvil.egraph-pass-all B Rules)])
  [or A B] Rules ->
    (anvil.egraph-wrap or [(anvil.egraph-pass-all A Rules)
                           (anvil.egraph-pass-all B Rules)])
  [freeze Body] Rules ->
    (anvil.egraph-wrap freeze [(anvil.egraph-pass-all Body Rules)])
  Expr Rules ->
    (let Res (anvil.egraph-extract-profiles Expr Rules)
         Default (hd Res)
         Alts (hd (tl Res))
         Size (hd (tl (assoc "size" Alts)))
         MinAlloc (hd (tl (assoc "min-alloc" Alts)))
         MinMul (hd (tl (assoc "min-mul" Alts)))
         _ (if (not (= Default Expr))
               (anvil.bundle.record-egraph-rewrite Expr Default)
               skip)
      [Default Size MinAlloc MinMul])
    where (and (cons? Expr) (anvil.egraph-pure-expr? Expr))
  [Op | Args] Rules ->
    (anvil.egraph-wrap Op (map (/. A (anvil.egraph-pass-all A Rules)) Args))
  Expr _ -> [Expr Expr Expr Expr])

(define anvil.egraph-pass-default
  [protect X] _ -> [protect X]
  [if C T E] Rules ->
    [if (anvil.egraph-pass-default C Rules)
        (anvil.egraph-pass-default T Rules)
        (anvil.egraph-pass-default E Rules)]
  [let X Val Body] Rules ->
    [let X (anvil.egraph-pass-default Val Rules)
           (anvil.egraph-pass-default Body Rules)]
  [lambda X Body] Rules ->
    [lambda X (anvil.egraph-pass-default Body Rules)]
  [do A B] Rules ->
    [do (anvil.egraph-pass-default A Rules)
        (anvil.egraph-pass-default B Rules)]
  [and A B] Rules ->
    [and (anvil.egraph-pass-default A Rules)
         (anvil.egraph-pass-default B Rules)]
  [or A B] Rules ->
    [or (anvil.egraph-pass-default A Rules)
        (anvil.egraph-pass-default B Rules)]
  [freeze Body] Rules ->
    [freeze (anvil.egraph-pass-default Body Rules)]
  Expr Rules ->
    (let Default (anvil.egraph-extract-default Expr Rules)
         _ (if (not (= Default Expr))
               (anvil.bundle.record-egraph-rewrite Expr Default)
               skip)
      Default)
    where (and (cons? Expr) (anvil.egraph-pure-expr? Expr))
  [Op | Args] Rules ->
    [Op | (map (/. A (anvil.egraph-pass-default A Rules)) Args)]
  Expr _ -> Expr)

(define anvil.egraph-pass
  Expr Rules -> (anvil.egraph-pass-default Expr Rules))

(define anvil.egraph-optimize-default
  Expr ->
    (let UserRules (value anvil.*egraph-rules*)
      (if (empty? UserRules)
          Expr
          (anvil.egraph-pass-default Expr
            (append UserRules (anvil.structural-egraph-rules))))))

(define anvil.egraph-optimize
  Expr ->
    (let UserRules (value anvil.*egraph-rules*)
      (if (empty? UserRules)
          (do (set anvil.*last-egraph-alts* [])
              Expr)
          (let Rules (append UserRules (anvil.structural-egraph-rules))
            (if (anvil.bundle-active?)
                (let All (anvil.egraph-pass-all Expr Rules)
                     Default (hd All)
                     Size (hd (tl All))
                     MinAlloc (hd (tl (tl All)))
                     MinMul (hd (tl (tl (tl All))))
                     _ (set anvil.*last-egraph-alts*
                            [["size" Size] ["min-alloc" MinAlloc] ["min-mul" MinMul]])
                  Default)
                (do (set anvil.*last-egraph-alts* [])
                    (anvil.egraph-pass-default Expr Rules)))))))

(define anvil.egraph-optimize-variants
  Expr ->
    (let UserRules (value anvil.*egraph-rules*)
      (if (empty? UserRules)
          [["size" Expr] ["min-alloc" Expr] ["min-mul" Expr]]
          (let Rules (append UserRules (anvil.structural-egraph-rules))
               All (anvil.egraph-pass-all Expr Rules)
               Size (hd (tl All))
               MinAlloc (hd (tl (tl All)))
               MinMul (hd (tl (tl (tl All))))
            [["size" Size] ["min-alloc" MinAlloc] ["min-mul" MinMul]]))))

(define anvil.bundle.merge-variant
  ProfileName Def [] -> [[ProfileName [Def]]]
  ProfileName Def [[ProfileName Defs] | Rest] ->
    [[ProfileName (append Defs [Def])] | Rest]
  ProfileName Def [Entry | Rest] ->
    [Entry | (anvil.bundle.merge-variant ProfileName Def Rest)])

(define anvil.bundle.record-variant
  ProfileName Def ->
    (set anvil.*bundle-variants*
         (anvil.bundle.merge-variant ProfileName Def (value anvil.*bundle-variants*))))

(define anvil.record-egraph-variants
  _ _ _ _ _ _ [] -> skip
  F Params Body Opt1 Opt2 OptBody [[ProfileName AltExpr] | Rest] ->
    (let AltOptBody (if (or (= AltExpr Opt1) (= AltExpr Opt2))
                        OptBody
                        (anvil.sc (anvil.fuel-for AltExpr) AltExpr [] [] Params))
         _ (if (and (not (= AltOptBody OptBody))
                    (not (= AltOptBody Body)))
               (anvil.bundle.record-variant ProfileName [defun F Params AltOptBody])
               skip)
      (anvil.record-egraph-variants F Params Body Opt1 Opt2 OptBody Rest)))

(define anvil.optimize-residual
  [defun F Params Body] -> [defun F Params (anvil.guard-arith Body)]
    where (= (value anvil.*law-mode*) guard)
  [defun F Params Body] ->
    (let SavedTrace (value anvil.*egraph-trace*)
         SavedAlts (value anvil.*last-egraph-alts*)
         Opt (anvil.egraph-optimize-default Body)
         Final (if (= Opt Body) Body (anvil.sc (anvil.fuel-for Opt) Opt [] [] Params))
         _ (set anvil.*egraph-trace* SavedTrace)
         _ (set anvil.*last-egraph-alts* SavedAlts)
      [defun F Params Final])
  Def -> Def)

\\ Top-level entry: Supercompile F, register residual helpers via record-and-evaluate,
\\ and update F's KLambda definition in place before shen-jit.save-closed.
(define anvil.install-kl
  KL -> (eval-kl (shen.record-and-evaluate KL)))

(define anvil.supercompile-defun
  [defun F Params Body] ->
    (let _ (set anvil.*residual-defs* [])
         _ (set anvil.*spec-cache* [])
         _ (set anvil.*last-egraph-alts* [])
         _ (anvil.bundle.reset-egraph-trace)
         _ (set anvil.*law-notes* [])
         Guard (= (value anvil.*law-mode*) guard)
         Opt1 (anvil.sc-laws F Body Params)
         Opt2 (if Guard (anvil.guard-arith Opt1) (anvil.egraph-optimize Opt1))
         _ (if (or Guard (= Opt2 Opt1)) skip (anvil.law-note assumed))
         Alts (value anvil.*last-egraph-alts*)
         OptBody (if (or Guard (= Opt2 Opt1))
                     Opt2
                     (anvil.sc (anvil.fuel-for Opt2) Opt2 [] [] Params))
         _ (anvil.record-egraph-variants F Params Body Opt1 Opt2 OptBody Alts)
         ResDefs (map (fn anvil.optimize-residual) (reverse (value anvil.*residual-defs*)))
         _ (map (fn anvil.install-kl) ResDefs)
         Changed (not (= OptBody Body))
         SpecKL [defun F Params Body]
         FinalKL [defun F Params (if Changed OptBody Body)]
         H1 (if (not (= Opt1 Body))
                [[sc [defun F Params Body] [defun F Params Opt1]]]
                [])
         H2 (if (not (= Opt2 Opt1))
                [[egraph [defun F Params Opt1] [defun F Params Opt2]]]
                [])
         H3 (if (not (= OptBody Opt2))
                [[sc-post [defun F Params Opt2] [defun F Params OptBody]]]
                [])
         Hops (append H1 (append H2 H3))
         _ (anvil.bundle.record-target F Changed SpecKL FinalKL ResDefs
                                       (reverse (value anvil.*spec-cache*))
                                       (reverse (value anvil.*egraph-trace*)))
         _ (anvil.bundle.record-hops F Hops)
         _ (anvil.manifest.record-sc F (length ResDefs) Changed)
         _ (if Changed
               (do (anvil.install-kl FinalKL)
                   (output "[ANVIL] Supercompiled ~A (~A residual helpers)~%"
                           F (length ResDefs)))
               skip)
         _ (anvil.report-laws F)
      OptBody)
  _ -> skip)

(define anvil.supercompile-fn
  F -> (anvil.supercompile-defun (trap-error (ps F) (/. E []))))

\\ --- 6. Bottom-Up Call-Graph Target Auto-Discovery ---

(define anvil.prefix-at?
  Prefix Str I Len -> true where (= I Len)
  Prefix Str I Len ->
    (and (= (shen-jit.u8 Prefix I) (shen-jit.u8 Str I))
         (anvil.prefix-at? Prefix Str (+ I 1) Len)))

(define anvil.has-prefix?
  Prefix Str ->
    (let PLen (shen-jit.bytes-length Prefix)
      (and (>= (shen-jit.bytes-length Str) PLen)
           (anvil.prefix-at? Prefix Str 0 PLen))))

(define anvil.system-prefix?
  Name -> (or (anvil.has-prefix? "shen." Name)
              (anvil.has-prefix? "shen-jit." Name)
              (anvil.has-prefix? "thorn." Name)
              (anvil.has-prefix? "anvil." Name)
              (anvil.has-prefix? "plan." Name)
              (anvil.has-prefix? "egraph." Name)
              (anvil.has-prefix? "prop." Name)))

(define anvil.user-defun?
  F -> (and (symbol? F)
            (not (anvil.kl-reserved? F))
            (not (element? F (external shen)))
            (not (anvil.system-prefix? (str F)))
            (let KL (trap-error (ps F) (/. E []))
              (and (cons? KL) (= (hd KL) defun)))))

(define anvil.kl-callees
  [protect _] _ Acc -> Acc
  [fn F] Bound Acc ->
    (if (and (symbol? F) (not (element? F Bound)) (anvil.user-defun? F))
        (adjoin F Acc)
        Acc)
  [lambda X Body] Bound Acc -> (anvil.kl-callees Body [X | Bound] Acc)
  [let X Val Body] Bound Acc ->
    (anvil.kl-callees Body [X | Bound] (anvil.kl-callees Val Bound Acc))
  [cond | Clauses] Bound Acc -> (anvil.kl-callees-cond Clauses Bound Acc)
  [F | Args] Bound Acc ->
    (let Acc1 (if (and (symbol? F) (not (element? F Bound)) (anvil.user-defun? F))
                  (adjoin F Acc)
                  Acc)
      (anvil.kl-callees-list Args Bound Acc1))
  _ _ Acc -> Acc)

(define anvil.kl-callees-list
  [] _ Acc -> Acc
  [X | Xs] Bound Acc -> (anvil.kl-callees-list Xs Bound (anvil.kl-callees X Bound Acc)))

(define anvil.kl-callees-cond
  [] _ Acc -> Acc
  [[Test Body] | Rest] Bound Acc ->
    (anvil.kl-callees-cond Rest Bound
      (anvil.kl-callees Body Bound (anvil.kl-callees Test Bound Acc)))
  [_ | Rest] Bound Acc -> (anvil.kl-callees-cond Rest Bound Acc))

(define anvil.discover-dfs-list
  [] State -> State
  [F | Fs] State ->
    (anvil.discover-dfs-list Fs (anvil.discover-dfs F (hd State) (hd (tl State)))))

(define anvil.discover-dfs
  F Visited Order -> [Visited Order] where (element? F Visited)
  F Visited Order ->
    (let Visited1 [F | Visited]
         KL (trap-error (ps F) (/. E []))
      (if (and (cons? KL) (= (hd KL) defun))
          (let Params (hd (tl (tl KL)))
               Body (hd (tl (tl (tl KL))))
               Callees (reverse (anvil.kl-callees Body Params []))
               Res (anvil.discover-dfs-list Callees [Visited1 Order])
            [(hd Res) (append (hd (tl Res)) [F])])
          [Visited1 Order])))

\\ Discover all user defuns reachable from Entry in bottom-up post-order (callees first),
\\ excluding Entry itself so top-level runtime entrypoints are not folded into constants.
(define anvil.discover-targets
  Entry ->
    (let Res (anvil.discover-dfs Entry [] [])
      (remove Entry (hd (tl Res)))))
