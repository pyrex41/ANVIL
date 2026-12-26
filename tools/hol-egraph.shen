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
