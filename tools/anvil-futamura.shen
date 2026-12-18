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

(define anvil.propagate-eq
  [= X Y] Env DynVars -> [[X | Y] | Env]
    where (and (symbol? X) (element? X DynVars) (anvil.pure-term? Y DynVars))
  [= Y X] Env DynVars -> [[X | Y] | Env]
    where (and (symbol? X) (element? X DynVars) (anvil.pure-term? Y DynVars))
  [and A B] Env DynVars ->
    (anvil.propagate-eq B (anvil.propagate-eq A Env DynVars) DynVars)
  _ Env _ -> Env)

(define anvil.pure-num-op?
  Op -> (element? Op [+ - * > < >= <=]))

(define anvil.eval-pure
  [hd [cons A _]] _ -> A
  [tl [cons _ B]] _ -> B
  [cons? [cons _ _]] _ -> true
  [cons? []] _ -> false
  [cons? X] DynVars -> false where (anvil.static-atom? X DynVars)
  [empty? []] _ -> true
  [empty? [cons _ _]] _ -> false
  [not true] _ -> false
  [not false] _ -> true
  [= X X] _ -> true
  [= [cons _ _] []] _ -> false
  [= [] [cons _ _]] _ -> false
  [= [cons A B] [cons C D]] DynVars ->
    (let E1 (anvil.eval-pure [= A C] DynVars)
      (cases (= E1 false) false
             (= E1 true) (anvil.eval-pure [= B D] DynVars)
             true [= [cons A B] [cons C D]]))
  [= A B] DynVars -> (= A B)
    where (and (anvil.static-atom? A DynVars) (anvil.static-atom? B DynVars))
  [Op A B] _ -> (eval-kl [Op A B])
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

(define anvil.embed?
  S T DynVars -> true where (and (anvil.dyn-var? S DynVars) (anvil.dyn-var? T DynVars))
  S T _ -> true where (and (number? S) (number? T))
  S S _ -> true where (not (cons? S))
  S [F | TArgs] DynVars ->
    (or (anvil.some? (/. Ti (anvil.embed? S Ti DynVars)) TArgs)
        (anvil.embed-couple? S [F | TArgs] DynVars))
  _ _ _ -> false)

(define anvil.embed-couple?
  [F | SArgs] [F | TArgs] DynVars ->
    (and (= (length SArgs) (length TArgs))
         (anvil.embed-all? SArgs TArgs DynVars))
  _ _ _ -> false)

(define anvil.embed-all?
  [] [] _ -> true
  [S | Ss] [T | Ts] DynVars ->
    (and (anvil.embed? S T DynVars) (anvil.embed-all? Ss Ts DynVars))
  _ _ _ -> false)

\\ --- 3. Instance / Renaming Check, Whistle & MSG Generalization ---

(define anvil.find-fold
  _ [] -> []
  Call [[AncCall ResFn AncVars] | Rest] ->
    (let Subst (anvil.match AncCall Call AncVars [])
      (if (= Subst fail)
          (anvil.find-fold Call Rest)
          [ResFn | (map (/. V (anvil.apply-subst V Subst)) AncVars)])))

(define anvil.find-whistle
  _ [] _ -> []
  Call [[AncCall ResFn AncVars] | Rest] DynVars ->
    (if (and (= (hd Call) (hd AncCall))
             (anvil.embed? AncCall Call (union AncVars DynVars)))
        [AncCall ResFn AncVars]
        (anvil.find-whistle Call Rest DynVars)))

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

\\ Safe capture-avoiding substitution in KLambda ASTs (respects let/lambda shadowing).
(define anvil.kl-subst
  Val X Y -> Val where (= X Y)
  _ _ Y -> Y where (not (cons? Y))
  _ _ [protect E] -> [protect E]
  Val X [lambda V Body] ->
    (if (= V X) [lambda V Body] [lambda V (anvil.kl-subst Val X Body)])
  Val X [let V Bind Body] ->
    [let V (anvil.kl-subst Val X Bind)
           (if (= V X) Body (anvil.kl-subst Val X Body))]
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

(define anvil.sc
  0 Expr _ _ _ -> Expr
  _ X Env _ _ -> (anvil.lookup-env X Env) where (symbol? X)
  _ [protect X] _ _ _ -> [protect X]

  Fuel [and A B] Env Stack DynVars ->
    (let DA (anvil.sc (- Fuel 1) A Env Stack DynVars)
      (cases (= DA false) false
             (= DA true) (anvil.sc (- Fuel 1) B Env Stack DynVars)
             true
             (let DB (anvil.sc (- Fuel 1) B (anvil.propagate-eq DA Env DynVars) Stack DynVars)
               (cases (= DB false) false
                      (= DB true) DA
                      true [and DA DB]))))

  Fuel [or A B] Env Stack DynVars ->
    (let DA (anvil.sc (- Fuel 1) A Env Stack DynVars)
      (cases (= DA true) true
             (= DA false) (anvil.sc (- Fuel 1) B Env Stack DynVars)
             true
             (let DB (anvil.sc (- Fuel 1) B Env Stack DynVars)
               (cases (= DB true) true
                      (= DB false) DA
                      true [or DA DB]))))

  Fuel [if Cond Then Else] Env Stack DynVars ->
    (let DCond (anvil.sc (- Fuel 1) Cond Env Stack DynVars)
      (cases (= DCond true)  (anvil.sc (- Fuel 1) Then Env Stack DynVars)
             (= DCond false) (anvil.sc (- Fuel 1) Else Env Stack DynVars)
             true
             (let PosEnv (anvil.propagate-eq DCond Env DynVars)
                  DThen  (anvil.sc (- Fuel 1) Then PosEnv Stack DynVars)
                  DElse  (anvil.sc (- Fuel 1) Else Env Stack DynVars)
               (if (= DThen DElse) DThen [if DCond DThen DElse]))))

  Fuel [cond | Clauses] Env Stack DynVars ->
    (anvil.sc-cond (- Fuel 1) Clauses Env Stack DynVars)

  Fuel [let X Val Body] Env Stack DynVars ->
    (let DVal (anvil.sc (- Fuel 1) Val Env Stack DynVars)
         InnerDyn (adjoin X DynVars)
      (if (anvil.pure-term? DVal DynVars)
          (anvil.sc (- Fuel 1) (anvil.kl-subst DVal X Body) Env Stack DynVars)
          (let DBody (anvil.sc (- Fuel 1) Body Env Stack InnerDyn)
            (if (= DBody X) DVal [let X DVal DBody]))))

  Fuel [lambda X Body] Env Stack DynVars ->
    [lambda X (anvil.sc (- Fuel 1) Body (remove (assoc X Env) Env) Stack (adjoin X DynVars))]

  Fuel [freeze Body] Env Stack DynVars ->
    [freeze (anvil.sc (- Fuel 1) Body Env Stack DynVars)]

  Fuel [do A B] Env Stack DynVars ->
    [do (anvil.sc (- Fuel 1) A Env Stack DynVars)
        (anvil.sc (- Fuel 1) B Env Stack DynVars)]

  Fuel [Op | Args] Env Stack DynVars ->
    (let DArgs (map (/. A (anvil.sc (- Fuel 1) A Env Stack DynVars)) Args)
         Folded (anvil.eval-pure [Op | DArgs] DynVars)
         Rewritten (if (cons? Folded)
                       (anvil.rewrite-root Folded (value anvil.*rules*))
                       Folded)
      (if (not (= Rewritten Folded))
          (anvil.sc (- Fuel 1) Rewritten Env Stack DynVars)
          (anvil.sc-call (- Fuel 1) Rewritten Env Stack DynVars)))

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
               (if (= DExpr DRest) DExpr [if DTest DExpr DRest])))))

(define anvil.sc-call
  0 Expr _ _ _ -> Expr
  Fuel [F | Args] Env Stack DynVars ->
    (let FoldHit (anvil.find-fold [F | Args] (append Stack (value anvil.*spec-cache*)))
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
                  (cons? AlreadySeen)
                  (anvil.apply-kl-subst AlreadySeen Bindings)

                  (and (cons? Bindings)
                       (not (= GenExpr [F | Args]))
                       (anvil.some? (/. A (anvil.has-static? A GenVars)) (tl GenExpr))
                       (= [] (anvil.find-whistle GenExpr Stack GenVars)))
                  (let Spec (anvil.unfold-and-memo (- Fuel 1) F (tl GenExpr) Env Stack GenVars)
                    (anvil.apply-kl-subst Spec Bindings))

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
             LiveVars (anvil.free-vars Call [] DynVars [])
             ResFn (gensym (intern (cn (str F) "_spec")))
             FreshParams (map (/. Unused (gensym (protect d))) LiveVars)
             ParamSubst (anvil.zip-alist LiveVars FreshParams)
             GenCall (anvil.apply-kl-subst Call ParamSubst)
             GenArgs (tl GenCall)
             Inlined (anvil.bind-params Params GenArgs Body FreshParams)
             NewStack [[GenCall ResFn FreshParams] | Stack]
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

(define anvil.egraph-impure-op?
  Op -> (element? Op [if let lambda cond and or trap-error do freeze thaw protect
                      set output pr error simple-error defun load write-to-file open close]))

(define anvil.egraph-pure-expr?
  X -> true where (not (cons? X))
  [Op | Args] -> (and (symbol? Op)
                      (not (anvil.egraph-impure-op? Op))
                      (every? (fn anvil.egraph-pure-expr?) Args)))

(define anvil.egraph-pass
  [protect X] _ -> [protect X]
  [if C T E] Rules -> [if (anvil.egraph-pass C Rules)
                          (anvil.egraph-pass T Rules)
                          (anvil.egraph-pass E Rules)]
  [let X Val Body] Rules -> [let X (anvil.egraph-pass Val Rules)
                                   (anvil.egraph-pass Body Rules)]
  [lambda X Body] Rules -> [lambda X (anvil.egraph-pass Body Rules)]
  [do A B] Rules -> [do (anvil.egraph-pass A Rules) (anvil.egraph-pass B Rules)]
  [and A B] Rules -> [and (anvil.egraph-pass A Rules) (anvil.egraph-pass B Rules)]
  [or A B] Rules -> [or (anvil.egraph-pass A Rules) (anvil.egraph-pass B Rules)]
  [freeze Body] Rules -> [freeze (anvil.egraph-pass Body Rules)]
  Expr Rules -> (egraph.simplify Expr Rules 6 1000 (fn anvil.kl-cost))
    where (and (cons? Expr) (anvil.egraph-pure-expr? Expr))
  [Op | Args] Rules -> [Op | (map (/. A (anvil.egraph-pass A Rules)) Args)]
  Expr _ -> Expr)

(define anvil.egraph-optimize
  Expr ->
    (let UserRules (value anvil.*egraph-rules*)
      (if (empty? UserRules)
          Expr
          (let Rules (append UserRules (anvil.structural-egraph-rules))
            (anvil.egraph-pass Expr Rules)))))

(define anvil.optimize-residual
  [defun F Params Body] ->
    (let Opt (anvil.egraph-optimize Body)
         Final (if (= Opt Body) Body (anvil.sc (value anvil.*sc-fuel*) Opt [] [] Params))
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
         Opt1 (anvil.sc (value anvil.*sc-fuel*) Body [] [] Params)
         Opt2 (anvil.egraph-optimize Opt1)
         OptBody (if (= Opt2 Opt1)
                     Opt1
                     (anvil.sc (value anvil.*sc-fuel*) Opt2 [] [] Params))
         ResDefs (map (fn anvil.optimize-residual) (reverse (value anvil.*residual-defs*)))
         _ (map (fn anvil.install-kl) ResDefs)
         _ (if (not (= OptBody Body))
               (do (anvil.install-kl [defun F Params OptBody])
                   (output "[ANVIL] Supercompiled ~A (~A residual helpers)~%"
                           F (length ResDefs)))
               skip)
      OptBody)
  _ -> skip)

(define anvil.supercompile-fn
  F -> (anvil.supercompile-defun (trap-error (ps F) (/. E []))))
