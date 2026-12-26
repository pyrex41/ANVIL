\\ tools/hol-egraph.shen
\\ Cycle-safe proof-producing e-graph with canonical union-find interning,
\\ pairwise congruence closure, BFS explanation extraction, and unified auto-eq
\\ tactic runner that replays every certificate through the trusted hol.* kernel.

(define hol-eg.uf-find
  Id UF ->
    (let Hit (hol.assoc-pair Id UF)
      (if (or (empty? Hit) (= (hd (tl Hit)) Id))
          Id
          (hol-eg.uf-find (hd (tl Hit)) UF))))

(define hol-eg.uf-union
  C1 C2 UF ->
    (let R1 (hol-eg.uf-find C1 UF)
         R2 (hol-eg.uf-find C2 UF)
      (if (= R1 R2) UF [[R1 R2] | UF])))

\\ State = [NextId UF T2I I2T JustEdges]
(define hol-eg.empty -> [0 [] [] [] []])

(define hol-eg.state-next  S -> (nth 1 S))
(define hol-eg.state-uf    S -> (nth 2 S))
(define hol-eg.state-t2i   S -> (nth 3 S))
(define hol-eg.state-i2t   S -> (nth 4 S))
(define hol-eg.state-edges S -> (nth 5 S))

(define hol-eg.lookup-term
  Id I2T -> (hd (tl (hol.assoc-pair Id I2T))))

(define hol-eg.intern
  Tm State ->
    (let N (hol-eg.state-next State)
         UF (hol-eg.state-uf State)
         T2I (hol-eg.state-t2i State)
         I2T (hol-eg.state-i2t State)
         J (hol-eg.state-edges State)
         Hit (hol.assoc-pair Tm T2I)
      (if (not (empty? Hit))
          [(hd (tl Hit)) State]
          (let Id N
               N2 (+ N 1)
            (if (and (cons? Tm) (= (hd Tm) app))
                (let F (hd (tl Tm))
                     X (hd (tl (tl Tm)))
                     R1 (hol-eg.intern F [N2 UF T2I I2T J])
                     IdF (hd R1)
                     S1 (hd (tl R1))
                     R2 (hol-eg.intern X S1)
                     IdX (hd R2)
                     S2 (hd (tl R2))
                     N3 (hol-eg.state-next S2)
                     UF3 (hol-eg.state-uf S2)
                     T2I3 (hol-eg.state-t2i S2)
                     I2T3 (hol-eg.state-i2t S2)
                     J3 (hol-eg.state-edges S2)
                     Node [app-node IdF IdX]
                  [Id [N3 UF3 [[Tm Id] | [[Node Id] | T2I3]] [[Id Tm] | I2T3] J3]])
                [Id [N2 UF [[Tm Id] | T2I] [[Id Tm] | I2T] J]])))))

(define hol-eg.merge
  C1 C2 Step State ->
    (let N (hol-eg.state-next State)
         UF (hol-eg.state-uf State)
         T2I (hol-eg.state-t2i State)
         I2T (hol-eg.state-i2t State)
         J (hol-eg.state-edges State)
         R1 (hol-eg.uf-find C1 UF)
         R2 (hol-eg.uf-find C2 UF)
      (if (= R1 R2)
          State
          [N (hol-eg.uf-union R1 R2 UF) T2I I2T [[edge C1 C2 Step] | J]])))

\\ --- Pattern Matching for Schematic Rewrite Rules ---

(define hol-eg.match-term
  Sub [var N Ty] Tm ->
    (if (not (= (hol.type-of Tm) Ty))
        fail
        (let Hit (hol.assoc-pair [var N Ty] Sub)
          (if (empty? Hit)
              [[[var N Ty] Tm] | Sub]
              (if (hol.alpha-eq? (hd (tl Hit)) Tm) Sub fail))))
  Sub [const N1 T1] [const N2 T2] ->
    (if (and (= N1 N2) (= T1 T2)) Sub fail)
  Sub [app F1 X1] [app F2 X2] ->
    (let S1 (hol-eg.match-term Sub F1 F2)
      (if (= S1 fail) fail (hol-eg.match-term S1 X1 X2)))
  _ _ _ -> fail)

(define hol-eg.apply-rule-to-term
  Tm RuleThm Dir State ->
    (let LR (hol.dest-eq (hol.thm-concl RuleThm))
         Pat (if (= Dir fwd) (hd LR) (hd (tl LR)))
         Tgt (if (= Dir fwd) (hd (tl LR)) (hd LR))
         Sub (hol-eg.match-term [] Pat Tm)
      (if (= Sub fail)
          State
          (let NewTm (hol.subst-term Sub Tgt)
               R1 (hol-eg.intern Tm State)
               Id1 (hd R1)
               S1 (hd (tl R1))
               R2 (hol-eg.intern NewTm S1)
               Id2 (hd R2)
               S2 (hd (tl R2))
            (hol-eg.merge Id1 Id2 [rule RuleThm Dir Sub] S2)))))

(define hol-eg.saturate-once
  _ [] State -> State
  Terms [Rule | Rules] State ->
    (let S1 (hol.foldl (/. Acc Tm (hol-eg.apply-rule-to-term Tm Rule fwd Acc)) State Terms)
         S2 (hol.foldl (/. Acc Tm (hol-eg.apply-rule-to-term Tm Rule rev Acc)) S1 Terms)
      (hol-eg.saturate-once Terms Rules S2)))

\\ --- Cycle-Safe BFS Explanation Extractor ---

(define hol-eg.invert-step
  [refl Tm] -> [refl Tm]
  [rule Thm fwd Sub] -> [rule Thm rev Sub]
  [rule Thm rev Sub] -> [rule Thm fwd Sub]
  [cong SF SX] -> [cong (hol-eg.invert-step SF) (hol-eg.invert-step SX)]
  Steps -> (reverse (map (fn hol-eg.invert-step) Steps)))

(define hol-eg.neighbors
  _ [] -> []
  Id [[edge A B Step] | Rest] ->
    (cases (= Id A) [[B Step] | (hol-eg.neighbors Id Rest)]
           (= Id B) [[A (hol-eg.invert-step Step)] | (hol-eg.neighbors Id Rest)]
           true (hol-eg.neighbors Id Rest)))

(define hol-eg.bfs-loop
  [] _ _ _ -> []
  [[Id Path] | Queue] Goal Edges Visited ->
    (cases (= Id Goal) Path
           (element? Id Visited) (hol-eg.bfs-loop Queue Goal Edges Visited)
           true
             (let Nexts (hol-eg.neighbors Id Edges)
                  Unvisited (hol.filter-list (/. N (not (element? (hd N) Visited))) Nexts)
                  Enq (map (/. N [(hd N) (append Path [(hd (tl N))])]) Unvisited)
               (hol-eg.bfs-loop (append Queue Enq) Goal Edges [Id | Visited]))))

(define hol-eg.bfs-explain-visited
  Start Goal Edges ->
    (if (= Start Goal)
        []
        (hol-eg.bfs-loop [[Start []]] Goal Edges [])))

\\ --- Congruence Closure Pass ---

(define hol-eg.app-nodes-of
  [] -> []
  [[[app-node IdF IdX] IdP] | Rest] -> [[IdF IdX IdP] | (hol-eg.app-nodes-of Rest)]
  [_ | Rest] -> (hol-eg.app-nodes-of Rest))

(define hol-eg.wrap-cert
  [S] -> S
  Steps -> Steps)

(define hol-eg.try-congruence-pair
  [F1 X1 P1] [F2 X2 P2] State ->
    (let UF (hol-eg.state-uf State)
         I2T (hol-eg.state-i2t State)
         J (hol-eg.state-edges State)
      (cases (= (hol-eg.uf-find P1 UF) (hol-eg.uf-find P2 UF))
               State
             (and (= (hol-eg.uf-find F1 UF) (hol-eg.uf-find F2 UF))
                  (= (hol-eg.uf-find X1 UF) (hol-eg.uf-find X2 UF)))
               (let StepF (if (= F1 F2)
                              [[refl (hol-eg.lookup-term F1 I2T)]]
                              (hol-eg.bfs-explain-visited F1 F2 J))
                    StepX (if (= X1 X2)
                              [[refl (hol-eg.lookup-term X1 I2T)]]
                              (hol-eg.bfs-explain-visited X1 X2 J))
                 (if (or (empty? StepF) (empty? StepX))
                     State
                     (hol-eg.merge P1 P2 [cong (hol-eg.wrap-cert StepF) (hol-eg.wrap-cert StepX)] State)))
             true State)))

(define hol-eg.congruence-against
  _ [] State -> State
  A [B | Rest] State -> (hol-eg.congruence-against A Rest (hol-eg.try-congruence-pair A B State)))

(define hol-eg.congruence-pass
  [] State -> State
  [A | Rest] State -> (hol-eg.congruence-pass Rest (hol-eg.congruence-against A Rest State)))

\\ --- Main Search Entrypoint & Unified Auto-Eq Tactic Runner ---

(define hol-eg.search-iters
  0 _ _ _ _ -> []
  K Lhs Rhs Rules State ->
    (let R1 (hol-eg.intern Lhs State)
         IdL (hd R1)
         S1 (hd (tl R1))
         R2 (hol-eg.intern Rhs S1)
         IdR (hd R2)
         S2 (hd (tl R2))
         UF (hol-eg.state-uf S2)
         I2T (hol-eg.state-i2t S2)
         J (hol-eg.state-edges S2)
      (if (= (hol-eg.uf-find IdL UF) (hol-eg.uf-find IdR UF))
          (hol-eg.bfs-explain-visited IdL IdR J)
          (let Terms (map (/. P (hd (tl P))) I2T)
               S3 (hol-eg.saturate-once Terms Rules S2)
               S4 (hol-eg.congruence-pass (hol-eg.app-nodes-of (hol-eg.state-t2i S3)) S3)
               UF4 (hol-eg.state-uf S4)
               J4 (hol-eg.state-edges S4)
            (if (= (hol-eg.uf-find IdL UF4) (hol-eg.uf-find IdR UF4))
                (hol-eg.bfs-explain-visited IdL IdR J4)
                (hol-eg.search-iters (- K 1) Lhs Rhs Rules S4))))))

(define hol-eg.run-egraph-search
  Lhs Rhs Rules -> (hol-eg.search-iters 4 Lhs Rhs Rules (hol-eg.empty)))

(define hol-eg.check-goal-thm
  GoalThm TargetEq ->
    (if (and (empty? (hol.thm-hyps GoalThm))
             (hol.alpha-eq? (hol.thm-concl GoalThm) TargetEq))
        GoalThm
        (error "hol-eg.auto-eq: proof did not match target goal")))

(define hol-eg.auto-eq
  Lhs Rhs Rules ThornTrace ->
    (let TargetEq (hol.mk-eq Lhs Rhs)
      (if (hol.alpha-eq? Lhs Rhs)
          (hol.r-refl Lhs)
          (let EGCert (hol-eg.run-egraph-search Lhs Rhs Rules)
            (if (not (empty? EGCert))
                (hol-eg.check-goal-thm (hol.replay-chain EGCert) TargetEq)
                (if (not (empty? ThornTrace))
                    (hol-eg.check-goal-thm (hol.replay-horn-proof ThornTrace) TargetEq)
                    (error "hol-eg.auto-eq: neither egraph nor THORN trace closed the goal")))))))

\\ --- Live ANVIL E-Graph & THORN Trace Bridges ---

(define hol-eg.hol-term?
  [var _ _] -> true
  [const _ _] -> true
  [app _ _] -> true
  [abs _ _ _] -> true
  _ -> false)

(define hol-eg.nat-literal
  0 -> (hol.zero-tm)
  N -> (if (and (integer? N) (> N 0))
           (hol.mk-suc (hol-eg.nat-literal (- N 1)))
           (error "hol-eg.kl-to-nat: expected non-negative integer, got ~S" N)))

\\ Translates an ANVIL KLambda arithmetic term (as recorded in anvil.*egraph-trace*)
\\ into a HOL nat term. Already-constructed HOL terms pass through unchanged.
(define hol-eg.kl-to-nat
  Tm -> Tm where (hol-eg.hol-term? Tm)
  N -> (hol-eg.nat-literal N) where (integer? N)
  X -> (hol.mk-var X nat) where (symbol? X)
  [+ A B] -> (hol.mk-add (hol-eg.kl-to-nat A) (hol-eg.kl-to-nat B))
  [* A B] -> (hol.mk-mul (hol-eg.kl-to-nat A) (hol-eg.kl-to-nat B))
  [suc A] -> (hol.mk-suc (hol-eg.kl-to-nat A))
  Tm -> (error "hol-eg.kl-to-nat: unsupported expression ~S" Tm))

\\ Builds a hol.replay-chain certificate for a single [From To] rewrite step.
(define hol-eg.cert-for-pair
  From To Rules ->
    (let Lhs (hol-eg.kl-to-nat From)
         Rhs (hol-eg.kl-to-nat To)
      (if (hol.alpha-eq? Lhs Rhs)
          [[refl Lhs]]
          (let Cert (hol-eg.run-egraph-search Lhs Rhs Rules)
            (if (empty? Cert)
                (error "hol-eg.replay-rewrite-trace: unjustified rewrite step ~S -> ~S" From To)
                Cert)))))

\\ Translates a list of independent ANVIL [From To] rewrite pairs (anvil.*egraph-trace*)
\\ into kernel-checked equality theorems, rejecting any unjustified rewrite step.
(define hol-eg.replay-rewrite-pairs
  [] _ -> (error "hol-eg.replay-rewrite-pairs: empty trace")
  [[From To]] Rules ->
    (let Lhs (hol-eg.kl-to-nat From)
         Rhs (hol-eg.kl-to-nat To)
         Cert (hol-eg.cert-for-pair From To Rules)
         Th (hol-eg.check-goal-thm (hol.replay-chain Cert) (hol.mk-eq Lhs Rhs))
      [Th])
  [[From To] | Rest] Rules ->
    (let Lhs (hol-eg.kl-to-nat From)
         Rhs (hol-eg.kl-to-nat To)
         Cert (hol-eg.cert-for-pair From To Rules)
         Th (hol-eg.check-goal-thm (hol.replay-chain Cert) (hol.mk-eq Lhs Rhs))
      [Th | (hol-eg.replay-rewrite-pairs Rest Rules)])
  [Bad | _] _ ->
    (error "hol-eg.replay-rewrite-pairs: malformed step ~S" Bad))

(define hol-eg.build-trace-cert
  [[From To]] Rules -> (hol-eg.cert-for-pair From To Rules)
  [[From To] | [[NextFrom NextTo] | Rest]] Rules ->
    (let Rhs (hol-eg.kl-to-nat To)
         NLhs (hol-eg.kl-to-nat NextFrom)
      (if (hol.alpha-eq? Rhs NLhs)
          (append (hol-eg.cert-for-pair From To Rules)
                  (hol-eg.build-trace-cert [[NextFrom NextTo] | Rest] Rules))
          (error "hol-eg.replay-rewrite-trace: discontinuous step ~S -> ~S" To NextFrom)))
  [Bad | _] _ ->
    (error "hol-eg.replay-rewrite-trace: malformed step ~S" Bad)
  Bad _ ->
    (error "hol-eg.replay-rewrite-trace: malformed trace ~S" Bad))

(define hol-eg.last-pair
  [P] -> P
  [_ | Rest] -> (hol-eg.last-pair Rest))

\\ Translates a chained ANVIL [From To] rewrite trace [[t0 t1] [t1 t2] ...]
\\ into a single hol.replay-chain certificate and returns the kernel-checked
\\ theorem |- t0 = tk. Rejects empty, discontinuous, malformed, or unjustified traces.
(define hol-eg.replay-rewrite-trace
  [] _ -> (error "hol-eg.replay-rewrite-trace: empty trace")
  Trace Rules ->
    (if (not (cons? Trace))
        (error "hol-eg.replay-rewrite-trace: expected trace list, got ~S" Trace)
        (let Cert (hol-eg.build-trace-cert Trace Rules)
             First (hd Trace)
             Last (hol-eg.last-pair Trace)
             Lhs (hol-eg.kl-to-nat (hd First))
             Rhs (hol-eg.kl-to-nat (hd (tl Last)))
          (hol-eg.check-goal-thm (hol.replay-chain Cert) (hol.mk-eq Lhs Rhs)))))

\\ Replays a THORN proof trace through hol.replay-horn-proof and verifies that
\\ the resulting theorem has no hypotheses and matches TargetFormula.
(define hol-eg.replay-thorn-trace
  [] _ -> (error "hol-eg.replay-thorn-trace: empty trace")
  Trace TargetFormula ->
    (let Th (hol.replay-horn-proof Trace)
      (if (and (empty? (hol.thm-hyps Th))
               (hol.alpha-eq? (hol.thm-concl Th) TargetFormula))
          Th
          (error "hol-eg.replay-thorn-trace: trace did not close target formula"))))

\\ --- Verified Linear Arithmetic (LIA) Equality & Certificate Replayer ---
\\ Inspired by shen-jit's lib/smt-proof.shen sparse sorted linear rows
\\ ([row Const [[VarName Coeff] ...]]). Every accepted certificate is
\\ replayed into a kernel-checked theorem via hol.prove-add-comm,
\\ hol.prove-add-assoc, hol.prove-add-right-zero, and Peano recursion rules.

(define hol-eg.str-lt-chars
  "" "" -> false
  "" _  -> true
  _  "" -> false
  S1 S2 ->
    (let C1 (string->n (pos S1 0))
         C2 (string->n (pos S2 0))
      (cases (< C1 C2) true
             (> C1 C2) false
             true (hol-eg.str-lt-chars (tlstr S1) (tlstr S2)))))

(define hol-eg.var-name-lt?
  N1 N2 -> (hol-eg.str-lt-chars (str N1) (str N2)))

(define hol-eg.var-lt?
  [var N1 _] [var N2 _] -> (hol-eg.var-name-lt? N1 N2))

(define hol-eg.lia-term-of-vars
  [] -> (hol.zero-tm)
  [V] -> V
  [V | Rest] -> (hol.mk-add V (hol-eg.lia-term-of-vars Rest)))

(define hol-eg.lia-wrap-suc
  0 Tm -> Tm
  K Tm -> (hol.mk-suc (hol-eg.lia-wrap-suc (- K 1) Tm)))

(define hol-eg.lia-wrap-suc-th
  0 Th -> Th
  K Th -> (hol.hol-ap-term (hol.suc-tm) (hol-eg.lia-wrap-suc-th (- K 1) Th)))

\\ Prove |- (suc^K T1) + T2 = suc^K (T1 + T2)
(define hol-eg.lia-peel-left-suc
  0 T1 T2 -> (hol.r-refl (hol.mk-add T1 T2))
  K T1 T2 ->
    (let Inner (hol-eg.lia-wrap-suc (- K 1) T1)
         S1 (hol.ax-add-suc Inner T2)
         S2 (hol.hol-ap-term (hol.suc-tm) (hol-eg.lia-peel-left-suc (- K 1) T1 T2))
      (hol.r-trans S1 S2)))

\\ Prove |- T1 + (suc^K T2) = suc^K (T1 + T2)
(define hol-eg.lia-peel-right-suc
  0 T1 T2 -> (hol.r-refl (hol.mk-add T1 T2))
  K T1 T2 ->
    (let Inner (hol-eg.lia-wrap-suc (- K 1) T2)
         S1 (hol.prove-add-right-suc T1 Inner)
         S2 (hol.hol-ap-term (hol.suc-tm) (hol-eg.lia-peel-right-suc (- K 1) T1 T2))
      (hol.r-trans S1 S2)))

\\ Insert variable V into sorted list Vars, returning [NewVars Thm]
\\ where Thm : |- V + term(Vars) = term(NewVars)
(define hol-eg.lia-insert-var
  V [] -> [[V] (hol.prove-add-right-zero V)]
  V [W | Rest] ->
    (if (or (= V W) (hol-eg.var-lt? V W))
        [[V | [W | Rest]] (hol.r-refl (hol.mk-add V (hol-eg.lia-term-of-vars [W | Rest])))]
        (if (empty? Rest)
            [[W V] (hol.prove-add-comm V W)]
            (let R (hol-eg.lia-term-of-vars Rest)
                 Sub (hol-eg.lia-insert-var V Rest)
                 NewRest (hd Sub)
                 SubTh (hd (tl Sub))
                 S1 (hol.hol-sym (hol.prove-add-assoc V W R))
                 S2 (hol.hol-ap-term-2 (hol.add-tm) (hol.prove-add-comm V W) (hol.r-refl R))
                 S3 (hol.prove-add-assoc W V R)
                 S4 (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl W) SubTh)
              [[W | NewRest] (hol.r-trans (hol.r-trans (hol.r-trans S1 S2) S3) S4)]))))

\\ Merge two sorted variable lists, returning [Merged Thm]
\\ where Thm : |- term(Vars1) + term(Vars2) = term(Merged)
(define hol-eg.lia-add-vars
  [] Vars2 -> [Vars2 (hol.ax-add-zero (hol-eg.lia-term-of-vars Vars2))]
  [V] Vars2 -> (hol-eg.lia-insert-var V Vars2)
  [V | Rest] Vars2 ->
    (let TRest (hol-eg.lia-term-of-vars Rest)
         T2 (hol-eg.lia-term-of-vars Vars2)
         MR (hol-eg.lia-add-vars Rest Vars2)
         MergedRest (hd MR)
         MRTh (hd (tl MR))
         S1 (hol.prove-add-assoc V TRest T2)
         S2 (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl V) MRTh)
         Ins (hol-eg.lia-insert-var V MergedRest)
         Final (hd Ins)
         InsTh (hd (tl Ins))
      [Final (hol.r-trans (hol.r-trans S1 S2) InsTh)]))

(define hol-eg.lia-nat-num?
  [const 0 nat] -> 0
  [app [const suc _] Inner] ->
    (let K (hol-eg.lia-nat-num? Inner)
      (if (< K 0) -1 (+ K 1)))
  _ -> -1)

\\ Normalize linear nat term Tm to [K Vars Thm]
\\ where Thm : |- Tm = suc^K term(Vars)
(define hol-eg.lia-normalize
  [const 0 nat] -> [0 [] (hol.r-refl (hol.zero-tm))]
  [var N nat] -> [0 [[var N nat]] (hol.r-refl [var N nat])]
  [app [const suc _] A] ->
    (let NA (hol-eg.lia-normalize A)
         K (nth 1 NA)
         Vars (nth 2 NA)
         ThA (nth 3 NA)
      [(+ K 1) Vars (hol.hol-ap-term (hol.suc-tm) ThA)])
  [app [app [const + _] A] B] ->
    (let NA (hol-eg.lia-normalize A)
         K1 (nth 1 NA)
         V1 (nth 2 NA)
         ThA (nth 3 NA)
         NB (hol-eg.lia-normalize B)
         K2 (nth 1 NB)
         V2 (nth 2 NB)
         ThB (nth 3 NB)
         T1 (hol-eg.lia-term-of-vars V1)
         T2 (hol-eg.lia-term-of-vars V2)
         S1 (hol.hol-ap-term-2 (hol.add-tm) ThA ThB)
         S2 (hol-eg.lia-peel-left-suc K1 T1 (hol-eg.lia-wrap-suc K2 T2))
         S3 (hol-eg.lia-wrap-suc-th K1 (hol-eg.lia-peel-right-suc K2 T1 T2))
         MV (hol-eg.lia-add-vars V1 V2)
         Merged (hd MV)
         MVTh (hd (tl MV))
         S4 (hol-eg.lia-wrap-suc-th (+ K1 K2) MVTh)
      [(+ K1 K2) Merged (hol.r-trans (hol.r-trans (hol.r-trans S1 S2) S3) S4)])
  [app [app [const * _] C] A] ->
    (let K (hol-eg.lia-nat-num? C)
      (if (= K 0)
          [0 [] (hol.ax-mul-zero A)]
          (if (> K 0)
              (let Prev (hol-eg.lia-wrap-suc (- K 1) (hol.zero-tm))
                   S1 (hol.ax-mul-suc Prev A)
                   Tail (hol-eg.lia-normalize (hol.mk-add A (hol.mk-mul Prev A)))
                [(nth 1 Tail) (nth 2 Tail) (hol.r-trans S1 (nth 3 Tail))])
              (error "hol-eg.lia-normalize: unsupported nonlinear multiplication"))))
  Tm -> (error "hol-eg.lia-normalize: unsupported linear nat term ~S" Tm))

\\ Convert sorted list of [var N nat] into sparse sorted [[N Coeff] ...]
(define hol-eg.lia-vars-to-row
  [] -> []
  [[var N nat] | Rest] ->
    (let Row (hol-eg.lia-vars-to-row Rest)
      (if (and (cons? Row) (= (hd (hd Row)) N))
          [[N (+ (hd (tl (hd Row))) 1)] | (tl Row)]
          [[N 1] | Row])))

\\ Validate a sparse sorted row [[VarName Coeff] ...] (positive coeffs, strictly ascending names)
(define hol-eg.valid-lia-row?
  [] -> true
  [[N C]] -> (and (symbol? N) (integer? C) (> C 0))
  [[N1 C1] | [[N2 C2] | Rest]] ->
    (and (symbol? N1) (integer? C1) (> C1 0)
         (hol-eg.var-name-lt? N1 N2)
         (hol-eg.valid-lia-row? [[N2 C2] | Rest]))
  _ -> false)

\\ Prove linear nat equality Lhs = Rhs and return a sealed kernel theorem |- Lhs = Rhs.
(define hol-eg.prove-nat-linear-eq
  LhsExpr RhsExpr ->
    (let Lhs (hol-eg.kl-to-nat LhsExpr)
         Rhs (hol-eg.kl-to-nat RhsExpr)
         NL (hol-eg.lia-normalize Lhs)
         NR (hol-eg.lia-normalize Rhs)
      (if (and (= (nth 1 NL) (nth 1 NR))
               (= (nth 2 NL) (nth 2 NR)))
          (hol-eg.check-goal-thm (hol.r-trans (nth 3 NL) (hol.hol-sym (nth 3 NR)))
                                 (hol.mk-eq Lhs Rhs))
          (error "hol-eg.prove-nat-linear-eq: expressions are not linearly equal"))))

\\ Replay a linear arithmetic equality certificate (norm | [row Const Terms])
\\ modeled on smt-proof.shen rows, producing a kernel-checked theorem |- Lhs = Rhs.
(define hol-eg.replay-lia-eq
  LhsExpr RhsExpr [norm] ->
    (hol-eg.prove-nat-linear-eq LhsExpr RhsExpr)
  LhsExpr RhsExpr [row Const Terms] ->
    (if (not (and (integer? Const) (>= Const 0) (hol-eg.valid-lia-row? Terms)))
        (error "hol-eg.replay-lia-eq: malformed linear row certificate")
        (let Lhs (hol-eg.kl-to-nat LhsExpr)
             Rhs (hol-eg.kl-to-nat RhsExpr)
             NL (hol-eg.lia-normalize Lhs)
             NR (hol-eg.lia-normalize Rhs)
             RowL (hol-eg.lia-vars-to-row (nth 2 NL))
             RowR (hol-eg.lia-vars-to-row (nth 2 NR))
          (if (and (= (nth 1 NL) Const) (= (nth 1 NR) Const)
                   (= RowL Terms) (= RowR Terms))
              (hol-eg.check-goal-thm (hol.r-trans (nth 3 NL) (hol.hol-sym (nth 3 NR)))
                                     (hol.mk-eq Lhs Rhs))
              (error "hol-eg.replay-lia-eq: certificate row does not match goal"))))
  _ _ Cert ->
    (error "hol-eg.replay-lia-eq: unsupported certificate ~S" Cert))
