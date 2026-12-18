\\ tools/anvil-complete.shen
\\ 1. Bounded Knuth-Bendix Completion (solves equational theories like groups.shen)
\\ 2. Equational implication prover (with local Skolem hypothesis completion)
\\ 3. Fast -m prop counterexample fuzzing & shrinking before proof search
\\ Depends on: tools/anvil-maude.shen (and -m prop when fuzzing is enabled)

\\ --- 1. Occurs-Checked Unification & Rule Canonicalization ---

(define anvil.deref-var
  X Subst ->
    (let Hit (assoc X Subst)
      (if (cons? Hit) (anvil.deref-var (tl Hit) Subst) X))
    where (symbol? X)
  [F | Args] Subst -> [F | (map (/. A (anvil.deref-var A Subst)) Args)]
  X _ -> X)

(define anvil.occurs?
  V X _ -> true where (= V X)
  V [_ | Args] Vars -> (anvil.some? (/. A (anvil.occurs? V A Vars)) Args)
  _ _ _ -> false)

(define anvil.unify
  X Y Vars Subst ->
    (let DX (anvil.deref-var X Subst)
         DY (anvil.deref-var Y Subst)
      (cases (= DX DY) Subst
             (anvil.var? DX Vars)
             (if (anvil.occurs? DX DY Vars) fail [[DX | DY] | Subst])
             (anvil.var? DY Vars)
             (if (anvil.occurs? DY DX Vars) fail [[DY | DX] | Subst])
             (and (cons? DX) (cons? DY) (= (hd DX) (hd DY)))
             (anvil.unify-list (tl DX) (tl DY) Vars Subst)
             true fail)))

(define anvil.unify-list
  [] [] _ Subst -> Subst
  [X | Xs] [Y | Ys] Vars Subst ->
    (let Next (anvil.unify X Y Vars Subst)
      (if (= Next fail) fail (anvil.unify-list Xs Ys Vars Next)))
  _ _ _ _ -> fail)

\\ Canonicalize variable names in first-occurrence order (v1, v2, ...) so
\\ alpha-equivalent derived rules deduplicate cleanly.
(define anvil.var-order
  X Vars Acc ->
    (if (and (anvil.var? X Vars) (not (element? X Acc)))
        (append Acc [X])
        Acc)
    where (not (cons? X))
  [_ | Args] Vars Acc -> (anvil.var-order-list Args Vars Acc)
  _ _ Acc -> Acc)

(define anvil.var-order-list
  [] _ Acc -> Acc
  [X | Xs] Vars Acc -> (anvil.var-order-list Xs Vars (anvil.var-order X Vars Acc)))

(define anvil.make-canon-map
  [] _ -> []
  [V | Vs] N -> [[V | (intern (cn "v" (str N)))] | (anvil.make-canon-map Vs (+ N 1))])

(define anvil.canon-rule
  LHS RHS Vars ->
    (let Ordered (anvil.var-order-list [LHS RHS] Vars [])
         Map (anvil.make-canon-map Ordered 1)
         NewVars (map (fn tl) Map)
      [(anvil.apply-subst LHS Map) (anvil.apply-subst RHS Map) NewVars]))

(define anvil.freshen-rule
  [LHS RHS Vars] ->
    (let Map (map (/. V [V | (gensym (protect k))]) Vars)
         NewVars (map (fn tl) Map)
      [(anvil.apply-subst LHS Map) (anvil.apply-subst RHS Map) NewVars]))

\\ --- 2. Critical Pair Generation & Bounded Completion ---

(define anvil.superpose-into
  _ Term _ _ -> [] where (not (cons? Term))
  [L1 R1 V1] [F | Args] R2 V2 ->
    (let AllVars (union V1 V2)
         RootSubst (anvil.unify L1 [F | Args] AllVars [])
         RootCP (if (= RootSubst fail)
                    []
                    [[(anvil.deref-var R1 RootSubst)
                      (anvil.deref-var R2 RootSubst)
                      AllVars]])
         ChildCPs (anvil.superpose-args [L1 R1 V1] F [] Args R2 AllVars)
      (append RootCP ChildCPs)))

(define anvil.superpose-args
  _ _ _ [] _ _ -> []
  Rule1 F Prefix [Arg | Suffix] R2 AllVars ->
    (let SubCPs (if (cons? Arg)
                    (anvil.superpose-sub Rule1 Arg
                      (/. Hole [F | (append (reverse Prefix) [Hole | Suffix])])
                      R2 AllVars)
                    [])
      (append SubCPs (anvil.superpose-args Rule1 F [Arg | Prefix] Suffix R2 AllVars))))

(define anvil.superpose-sub
  [L1 R1 V1] Sub Ctx R2 AllVars ->
    (let Subst (anvil.unify L1 Sub AllVars [])
         Here (if (= Subst fail)
                  []
                  [[(anvil.deref-var (Ctx R1) Subst)
                    (anvil.deref-var R2 Subst)
                    AllVars]])
         Deeper (if (cons? Sub)
                    (anvil.superpose-sub-args [L1 R1 V1] (hd Sub) [] (tl Sub)
                      (/. Inner (Ctx Inner)) R2 AllVars)
                    [])
      (append Here Deeper)))

(define anvil.superpose-sub-args
  _ _ _ [] _ _ _ -> []
  Rule1 F Prefix [A | Suffix] Ctx R2 AllVars ->
    (let Here (if (cons? A)
                  (anvil.superpose-sub Rule1 A
                    (/. Hole (Ctx [F | (append (reverse Prefix) [Hole | Suffix])]))
                    R2 AllVars)
                  [])
      (append Here (anvil.superpose-sub-args Rule1 F [A | Prefix] Suffix Ctx R2 AllVars))))

(define anvil.critical-pairs-pair
  Rule1 Rule2 ->
    (let F1 (anvil.freshen-rule Rule1)
         F2 (anvil.freshen-rule Rule2)
      (anvil.superpose-into F1 (hd F2) (hd (tl F2)) (hd (tl (tl F2))))))

(define anvil.all-critical-pairs
  Rules -> (anvil.cp-outer Rules Rules))

(define anvil.cp-outer
  [] _ -> []
  [R1 | Rest] All ->
    (append (anvil.cp-inner R1 All) (anvil.cp-outer Rest All)))

(define anvil.cp-inner
  _ [] -> []
  R1 [R2 | Rest] ->
    (append (anvil.critical-pairs-pair R1 R2) (anvil.cp-inner R1 Rest)))

(define anvil.term-size
  [_ | Args] -> (+ 1 (anvil.term-size-list Args))
  _ -> 1)

(define anvil.term-size-list
  [] -> 0
  [X | Xs] -> (+ (anvil.term-size X) (anvil.term-size-list Xs)))

(define anvil.admit-rule
  LHS RHS Vars ->
    (let Rule (anvil.canon-rule LHS RHS Vars)
         Old (value anvil.*rules*)
      (if (element? Rule Old)
          false
          (do (set anvil.*rules* [Rule | Old]) true))))

(set anvil.*kbc-converged* false)
(set anvil.*kbc-dropped* false)

(define anvil.admit-cps
  [] _ _ Added -> Added
  _ _ MaxRules Added ->
    (do (set anvil.*kbc-dropped* true) Added)
    where (>= (length (value anvil.*rules*)) MaxRules)
  [[A B Vars] | Rest] MaxSize MaxRules Added ->
    (let NA (anvil.normalize A [])
         NB (anvil.normalize B [])
      (cases (= NA NB) (anvil.admit-cps Rest MaxSize MaxRules Added)
             (> (max (anvil.term-size NA) (anvil.term-size NB)) MaxSize)
             (do (set anvil.*kbc-dropped* true)
                 (anvil.admit-cps Rest MaxSize MaxRules Added))
             (anvil.kbo> NA NB Vars)
             (anvil.admit-cps Rest MaxSize MaxRules
               (if (anvil.admit-rule NA NB Vars) (+ Added 1) Added))
             (anvil.kbo> NB NA Vars)
             (anvil.admit-cps Rest MaxSize MaxRules
               (if (anvil.admit-rule NB NA Vars) (+ Added 1) Added))
             true
             (do (set anvil.*kbc-dropped* true)
                 (anvil.admit-cps Rest MaxSize MaxRules Added)))))

(define anvil.with-rules
  Thunk ->
    (let SavedRules (value anvil.*rules*)
         SavedEgraph (value anvil.*egraph-rules*)
         Res (trap-error [ok (thaw Thunk)] (/. E [err (error-to-string E)]))
         _ (set anvil.*rules* SavedRules)
         _ (set anvil.*egraph-rules* SavedEgraph)
      (if (= (hd Res) ok)
          (hd (tl Res))
          (simple-error (hd (tl Res))))))

\\ Interreduce: normalize every RHS and drop rules whose LHS reduces to RHS under the rest.
(define anvil.interreduce-rules
  [] _ Acc -> (reverse Acc)
  [Rule | Rest] All Acc ->
    (let Others (remove Rule All)
         LHS (hd Rule)
         RHS (hd (tl Rule))
         Vars (hd (tl (tl Rule)))
         NormPair (anvil.with-rules
                    (freeze (do (set anvil.*rules* Others)
                                [(anvil.normalize LHS []) (anvil.normalize RHS [])])))
         NL (hd NormPair)
         NR (hd (tl NormPair))
      (cases (= NL NR)
             (anvil.interreduce-rules Rest Others Acc)
             (= NL LHS)
             (let NewRule (anvil.canon-rule LHS NR Vars)
               (anvil.interreduce-rules Rest All (adjoin NewRule Acc)))
             (anvil.kbo> NL NR Vars)
             (let NewRule (anvil.canon-rule NL NR Vars)
               (anvil.interreduce-rules Rest All (adjoin NewRule Acc)))
             (anvil.kbo> NR NL Vars)
             (let NewRule (anvil.canon-rule NR NL Vars)
               (anvil.interreduce-rules Rest All (adjoin NewRule Acc)))
             true
             (anvil.interreduce-rules Rest All (adjoin Rule Acc)))))

(define anvil.complete-loop
  0 _ _ -> (do (set anvil.*kbc-converged* false) (value anvil.*rules*))
  Rounds MaxSize MaxRules ->
    (let _ (set anvil.*kbc-dropped* false)
         CPs (anvil.all-critical-pairs (value anvil.*rules*))
         Added (anvil.admit-cps CPs MaxSize MaxRules 0)
      (if (= Added 0)
          (do (set anvil.*kbc-converged* (not (value anvil.*kbc-dropped*)))
              (value anvil.*rules*))
          (do (set anvil.*rules* (anvil.interreduce-rules (value anvil.*rules*) (value anvil.*rules*) []))
              (anvil.complete-loop (- Rounds 1) MaxSize MaxRules)))))

(define anvil.canon-all-rules
  [] -> []
  [[L R V] | Rest] -> (adjoin (anvil.canon-rule L R V) (anvil.canon-all-rules Rest)))

\\ Entry point: auto-configure KBO if unconfigured, ingest axioms, and run bounded completion.
(define anvil.complete-theory
  Axioms ->
    (do (set anvil.*kbc-converged* false)
        (set anvil.*kbc-dropped* false)
        (anvil.auto-kbo Axioms)
        (anvil.ingest-axioms Axioms)
        (set anvil.*rules* (anvil.canon-all-rules (value anvil.*rules*)))
        (anvil.complete-loop 6 12 48)))

\\ --- 3. Equational Implication Prover (Unlocks groups.shen) ---

(define anvil.prove-equational
  [all V Body] ->
    (let Skolem (gensym (protect c))
      (anvil.prove-equational (subst Skolem V Body)))
  [[A = B] => Goal] ->
    (anvil.prove-equational-hyp A B Goal)
  [[Pred A B] => Goal] ->
    (anvil.prove-equational-hyp A B Goal)
    where (element? Pred (value anvil.*eq-preds*))
  [[H1 & H2] => Goal] ->
    (anvil.prove-equational [H1 => [H2 => Goal]])
  [C = D] -> (= (anvil.normalize C []) (anvil.normalize D []))
  [Pred C D] -> (= (anvil.normalize C []) (anvil.normalize D []))
    where (element? Pred (value anvil.*eq-preds*))
  _ -> false)

(define anvil.prove-equational-hyp
  A B Goal ->
    (anvil.with-rules
      (freeze (do (anvil.try-orient A B [])
                  (set anvil.*rules* (anvil.canon-all-rules (value anvil.*rules*)))
                  (anvil.complete-loop 4 12 64)
                  (anvil.prove-equational Goal)))))

\\ --- 4. Fast Counterexample Pre-Flight via Shen/JIT `-m prop` ---

(define anvil.draw-val
  int S -> (let N (prop.draw-nat S 16)
                Q (shen-jit.quotient (+ N 1) 2)
             (if (= (shen-jit.remainder N 2) 0) Q (- 0 Q)))
  nat S -> (prop.draw-nat S 12)
  bool S -> (= (prop.draw-nat S 1) 1)
  sym S -> (nth (+ 1 (prop.draw-nat S 3)) [a b c d])
  [list Domain] S -> (anvil.draw-list Domain S (prop.draw-nat S 5))
  _ S -> (prop.draw-nat S 8))

(define anvil.draw-list
  _ _ 0 -> []
  Domain S N -> [(anvil.draw-val Domain S) | (anvil.draw-list Domain S (- N 1))])

(define anvil.draw-env
  [] _ -> []
  [[V Domain] | Rest] S ->
    [[V | (anvil.draw-val Domain S)] | (anvil.draw-env Rest S)])

(define anvil.quote-val
  [] -> []
  [H | T] -> [cons (anvil.quote-val H) (anvil.quote-val T)]
  X -> [protect X] where (symbol? X)
  X -> X)

(define anvil.quote-subst
  X Env -> (let Hit (assoc X Env)
             (if (cons? Hit) (anvil.quote-val (tl Hit)) X))
    where (symbol? X)
  [F | Args] Env -> [F | (map (/. A (anvil.quote-subst A Env)) Args)]
  X _ -> X)

(define anvil.eval-executable-formula
  [L = R] Env -> (= (eval (anvil.quote-subst L Env)) (eval (anvil.quote-subst R Env)))
  [P => Q] Env -> (if (anvil.eval-executable-formula P Env)
                      (anvil.eval-executable-formula Q Env)
                      true)
  [P & Q] Env -> (and (anvil.eval-executable-formula P Env)
                      (anvil.eval-executable-formula Q Env))
  [P v Q] Env -> (or (anvil.eval-executable-formula P Env)
                     (anvil.eval-executable-formula Q Env))
  [~ P] Env -> (not (anvil.eval-executable-formula P Env))
  Atom Env -> (eval (anvil.quote-subst Atom Env)))

(define anvil.fuzz-law
  Name TypedVars Body Seed Trials ->
    (let Gen (/. S (anvil.draw-env TypedVars S))
         Prop (/. Env (anvil.eval-executable-formula Body Env))
         Report (prop.check-seed (str Name) Seed Trials Gen Prop)
      (if (prop.failed? Report)
          (error "[ANVIL] Falsified ~A before proof search!~%~A~%Shrunk counterexample: ~S"
                 Name (prop.format Report) (prop.shrunk Report))
          (do (anvil.manifest.record-fuzz Name Seed Trials) true))))
