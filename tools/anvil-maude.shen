\\ tools/anvil-maude.shen
\\ Maude-style (B, E, R) equational core for ANVIL (Shen + THORN).
\\ Separates structural axioms (B: AC/assoc/comm), oriented rewrite rules
\\ (E: KBO-ordered deterministic normalizer), and search rules (R: THORN).

(set anvil.*ac-ops* [])
(set anvil.*assoc-ops* [])
(set anvil.*comm-ops* [])
(set anvil.*eq-preds* [= eq])
(set anvil.*rules* [])
(set anvil.*egraph-rules* [])
(set anvil.*weights* [])
(set anvil.*prec* [])
(set anvil.*maude-mode* false)

(define anvil.reset-theory
  -> (do (set anvil.*ac-ops* [])
         (set anvil.*assoc-ops* [])
         (set anvil.*comm-ops* [])
         (set anvil.*eq-preds* [= eq])
         (set anvil.*rules* [])
         (set anvil.*egraph-rules* [])
         (set anvil.*weights* [])
         (set anvil.*prec* [])
         (anvil.reset-guards)
         ok))

(define anvil.declare
  [ac | Ops] -> (set anvil.*ac-ops* (union Ops (value anvil.*ac-ops*)))
  [assoc | Ops] -> (set anvil.*assoc-ops* (union Ops (value anvil.*assoc-ops*)))
  [comm | Ops] -> (set anvil.*comm-ops* (union Ops (value anvil.*comm-ops*)))
  [eq-pred | Ops] -> (set anvil.*eq-preds* (union Ops (value anvil.*eq-preds*)))
  _ -> (error "expected [ac ...], [assoc ...], [comm ...], or [eq-pred ...]"))

(define anvil.set-weight
  Op W -> (let Old (remove (assoc Op (value anvil.*weights*)) (value anvil.*weights*))
            (set anvil.*weights* [[Op | W] | Old])))

(define anvil.set-prec
  Ops -> (set anvil.*prec* Ops))

(define anvil.some?
  _ [] -> false
  P [X | Xs] -> (or (P X) (anvil.some? P Xs)))

\\ --- 1. Total Term Ordering & Structural Layer B (AC / Assoc / Comm) ---

(define anvil.str<
  "" "" -> false
  "" _ -> true
  _ "" -> false
  A B -> (let CA (string->n A)
              CB (string->n B)
           (cases (< CA CB) true
                  (> CA CB) false
                  true (anvil.str< (tlstr A) (tlstr B)))))

(define anvil.term<
  X X -> false
  X Y -> (< X Y) where (and (number? X) (number? Y))
  X _ -> true where (number? X)
  _ Y -> false where (number? Y)
  X Y -> (anvil.str< (str X) (str Y)) where (and (symbol? X) (symbol? Y))
  X _ -> true where (symbol? X)
  _ Y -> false where (symbol? Y)
  X Y -> (anvil.str< X Y) where (and (string? X) (string? Y))
  X _ -> true where (string? X)
  _ Y -> false where (string? Y)
  [X | Xs] [Y | Ys] -> (if (= X Y) (anvil.term< Xs Ys) (anvil.term< X Y))
  _ _ -> false)

(define anvil.insert-sorted
  X [] -> [X]
  X [Y | Ys] -> [X Y | Ys] where (or (= X Y) (anvil.term< X Y))
  X [Y | Ys] -> [Y | (anvil.insert-sorted X Ys)])

(define anvil.sort-terms
  [] -> []
  [X | Xs] -> (anvil.insert-sorted X (anvil.sort-terms Xs)))

\\ Flatten nested [Op [Op a b] c] -> [a b c] and rebuild right-associated spine
(define anvil.flatten-op
  Op [Op X Y] -> (append (anvil.flatten-op Op X) (anvil.flatten-op Op Y))
  _ Term -> [Term])

(define anvil.rebuild-right
  _ [X] -> X
  Op [X | Xs] -> [Op X (anvil.rebuild-right Op Xs)])

(define anvil.canon-b
  Term B ->
    (let T (if (= B []) Term (shen.lazyderef Term B))
      (if (not (cons? T))
          T
          (let Head (hd T)
               Args (map (/. A (anvil.canon-b A B)) (tl T))
               Norm [Head | Args]
            (cases
              (and (element? Head (value anvil.*ac-ops*)) (= (length Args) 2))
              (anvil.rebuild-right Head (anvil.sort-terms (anvil.flatten-op Head Norm)))

              (and (element? Head (value anvil.*assoc-ops*)) (= (length Args) 2))
              (anvil.rebuild-right Head (anvil.flatten-op Head Norm))

              (and (element? Head (value anvil.*comm-ops*)) (= (length Args) 2))
              (let Sorted (anvil.sort-terms Args) [Head | Sorted])

              true Norm)))))

\\ --- 2. Admissible Knuth-Bendix Ordering (KBO) for Orienting E ---

\\ Variables in a rule are explicitly tracked in Vars (plus runtime Prolog pvars).
(define anvil.var?
  X Vars -> (or (shen.pvar? X) (element? X Vars)))

(define anvil.op-weight
  Op -> (let Hit (assoc Op (value anvil.*weights*))
          (if (cons? Hit) (tl Hit) 1)))

(define anvil.weight
  X Vars -> 1 where (anvil.var? X Vars)
  [F | Args] Vars -> (+ (anvil.op-weight F) (anvil.weight-list Args Vars))
  C _ -> (anvil.op-weight C))

(define anvil.weight-list
  [] _ -> 0
  [X | Xs] Vars -> (+ (anvil.weight X Vars) (anvil.weight-list Xs Vars)))

(define anvil.var-count
  V X Vars -> (if (= V X) 1 0) where (anvil.var? X Vars)
  V [_ | Args] Vars -> (anvil.var-count-list V Args Vars)
  _ _ _ -> 0)

(define anvil.var-count-list
  _ [] _ -> 0
  V [X | Xs] Vars -> (+ (anvil.var-count V X Vars) (anvil.var-count-list V Xs Vars)))

(define anvil.collect-vars
  X Vars Acc -> (adjoin X Acc) where (anvil.var? X Vars)
  [_ | Args] Vars Acc -> (anvil.collect-vars-list Args Vars Acc)
  _ _ Acc -> Acc)

(define anvil.collect-vars-list
  [] _ Acc -> Acc
  [X | Xs] Vars Acc -> (anvil.collect-vars-list Xs Vars (anvil.collect-vars X Vars Acc)))

\\ Collect uppercase Shen pattern variables (for defverified clause extraction).
(define anvil.collect-shen-vars
  X Acc -> (adjoin X Acc) where (variable? X)
  [X | Xs] Acc -> (anvil.collect-shen-vars Xs (anvil.collect-shen-vars X Acc))
  _ Acc -> Acc)

\\ KBO variable condition: every variable in R occurs at least as many times in L.
(define anvil.var-cond?
  L R Vars ->
    (every? (/. V (>= (anvil.var-count V L Vars) (anvil.var-count V R Vars)))
            (anvil.collect-vars R Vars [])))

(define anvil.prec-index
  _ [] _ -> -1
  X [X | _] I -> I
  X [_ | Xs] I -> (anvil.prec-index X Xs (+ I 1)))

(define anvil.prec>
  F F -> false
  F G ->
    (let PF (anvil.prec-index F (value anvil.*prec*) 0)
         PG (anvil.prec-index G (value anvil.*prec*) 0)
      (cases (and (>= PF 0) (>= PG 0)) (< PF PG)
             (>= PF 0) true
             (>= PG 0) false
             true (let WF (anvil.op-weight F)
                       WG (anvil.op-weight G)
                    (cases (= WF 0) true
                           (= WG 0) false
                           (> WF WG) true
                           (< WF WG) false
                           true (anvil.str< (str G) (str F)))))))

(define anvil.term-head
  [F | _] -> F
  C -> C)

\\ Standard KBO unary-zero check: f^k(x) > x for k >= 1.
(define anvil.unary-chain?
  X X -> true
  [F Arg] X -> (anvil.unary-chain? Arg X) where (= (anvil.op-weight F) 0)
  _ _ -> false)

(define anvil.kbo-lex>
  [] [] _ -> false
  [X | _] [Y | _] Vars -> true where (anvil.kbo> X Y Vars)
  [X | Xs] [X | Ys] Vars -> (anvil.kbo-lex> Xs Ys Vars)
  _ _ _ -> false)

(define anvil.kbo>
  L R Vars -> false where (or (= L R) (anvil.var? L Vars) (not (anvil.var-cond? L R Vars)))
  L R Vars ->
    (let WL (anvil.weight L Vars)
         WR (anvil.weight R Vars)
      (cases (> WL WR) true
             (< WL WR) false
             (anvil.var? R Vars) (anvil.unary-chain? L R)
             true
             (let HL (anvil.term-head L)
                  HR (anvil.term-head R)
               (if (= HL HR)
                   (if (and (cons? L) (cons? R))
                       (anvil.kbo-lex> (tl L) (tl R) Vars)
                       false)
                   (anvil.prec> HL HR))))))

\\ --- 3. One-Way Rigid Matching & Innermost Normalizer ---
\\ Target variables (including Prolog pvars and KLambda parameters) stay rigid.

(define anvil.match
  Pat Target Vars Subst ->
    (let Existing (assoc Pat Subst)
      (if (cons? Existing)
          (if (= (tl Existing) Target) Subst fail)
          [[Pat | Target] | Subst]))
    where (anvil.var? Pat Vars)
  [F | Ps] [F | Ts] Vars Subst -> (anvil.match-list Ps Ts Vars Subst)
  Pat Pat _ Subst -> Subst
  _ _ _ _ -> fail)

(define anvil.match-list
  [] [] _ Subst -> Subst
  [P | Ps] [T | Ts] Vars Subst ->
    (let Next (anvil.match P T Vars Subst)
      (if (= Next fail) fail (anvil.match-list Ps Ts Vars Next)))
  _ _ _ _ -> fail)

(define anvil.apply-subst
  X Subst -> (let Hit (assoc X Subst) (if (cons? Hit) (tl Hit) X))
    where (symbol? X)
  [F | Args] Subst -> [F | (map (/. A (anvil.apply-subst A Subst)) Args)]
  X _ -> X)

(define anvil.rewrite-root
  Term [] -> Term
  Term [[LHS RHS Vars] | Rules] ->
    (let Subst (anvil.match LHS Term Vars [])
      (if (= Subst fail)
          (anvil.rewrite-root Term Rules)
          (anvil.apply-subst RHS Subst))))

(define anvil.normalize-fuel
  0 Term _ -> Term
  Fuel Term B ->
    (let T0 (anvil.canon-b Term B)
         T1 (if (cons? T0)
                [(hd T0) | (map (/. A (anvil.normalize-fuel (- Fuel 1) A B)) (tl T0))]
                T0)
         T2 (anvil.rewrite-root T1 (value anvil.*rules*))
      (if (= T2 T1)
          (anvil.canon-b T2 [])
          (anvil.normalize-fuel (- Fuel 1) T2 []))))

(define anvil.normalize
  Term B -> (anvil.normalize-fuel 64 Term B))

\\ --- 4. Axiom Ingestion & Auto-KBO Heuristic ---

(define anvil.strip-all
  [all V Body] Vars -> (anvil.strip-all Body [V | Vars])
  [X = Y] Vars -> [X Y Vars]
  [Pred X Y] Vars -> [X Y Vars] where (element? Pred (value anvil.*eq-preds*))
  _ _ -> [])

(define anvil.add-rule
  LHS RHS Vars ->
    (let Rule [LHS RHS (anvil.collect-vars-list [LHS RHS] Vars [])]
      (set anvil.*rules* (adjoin Rule (value anvil.*rules*)))))

(define anvil.try-orient
  L R Vars ->
    (let NL (anvil.normalize L [])
         NR (anvil.normalize R [])
      (cases (= NL NR) skip
             (anvil.kbo> NL NR Vars) (anvil.add-rule NL NR Vars)
             (anvil.kbo> NR NL Vars) (anvil.add-rule NR NL Vars)
             true skip)))

\\ Collect [Op . Arity] pairs from equational terms to auto-configure unary KBO weight 0.
(define anvil.collect-ops
  X Vars Acc -> Acc where (anvil.var? X Vars)
  [F | Args] Vars Acc ->
    (anvil.collect-ops-list Args Vars (adjoin [F | (length Args)] Acc))
  _ _ Acc -> Acc)

(define anvil.collect-ops-list
  [] _ Acc -> Acc
  [X | Xs] Vars Acc -> (anvil.collect-ops-list Xs Vars (anvil.collect-ops X Vars Acc)))

(define anvil.unary-ops
  [] -> []
  [[F | 1] | Rest] -> (adjoin F (anvil.unary-ops Rest))
  [_ | Rest] -> (anvil.unary-ops Rest))

(define anvil.auto-kbo
  Axioms ->
    (if (and (= [] (value anvil.*weights*)) (= [] (value anvil.*prec*)))
        (let Ops (anvil.collect-axiom-ops Axioms [])
             Unaries (anvil.unary-ops Ops)
          (if (= (length Unaries) 1)
              (let U (hd Unaries)
                (do (anvil.set-weight U 0)
                    (anvil.set-prec [U])))
              skip))
        skip))

(define anvil.collect-axiom-ops
  [] Acc -> Acc
  [Ax | Axs] Acc ->
    (let Eq (anvil.strip-all Ax [])
         Next (if (cons? Eq)
                  (let L (hd Eq)
                       R (hd (tl Eq))
                       Vars (hd (tl (tl Eq)))
                    (anvil.collect-ops R Vars (anvil.collect-ops L Vars Acc)))
                  Acc)
      (anvil.collect-axiom-ops Axs Next)))

(define anvil.ingest-axioms
  [] -> (value anvil.*rules*)
  [Ax | Axs] ->
    (let Eq (anvil.strip-all Ax [])
         _ (if (cons? Eq)
               (anvil.try-orient (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq))))
               skip)
      (anvil.ingest-axioms Axs)))
