\\ tools/anvil-planner.shen
\\ Automated E-Graph Congruence Closure + Disjunctive Case-Split Planner for THORN / ANVIL.
\\ Uses Shen/JIT's native `-m egraph` module for congruence closure & equivalence queries,
\\ synthesizes GEO169-style 1-hop micro-lemma chains, prunes dead branches via backward
\\ DAG reachability, and certifies every surviving lemma through THORN's `<-kb`.

\\ --- 1. Native `-m egraph` Bridge for Branch Congruence Closure ---

(define anvil.eg.build-branch
  Eqs ->
    (let G (egraph.new)
         _ (anvil.eg.union-eqs G Eqs)
         _ (egraph.rebuild! G)
      G))

(define anvil.eg.union-eqs
  _ [] -> skip
  G [[X = Y] | Rest] ->
    (do (egraph.union! G (egraph.add G X) (egraph.add G Y))
        (anvil.eg.union-eqs G Rest))
  G [_ | Rest] -> (anvil.eg.union-eqs G Rest))

(define anvil.eg.equiv?
  G X Y -> (egraph.equiv? G (egraph.add G X) (egraph.add G Y)))

\\ --- 2. Explanation DAG State ---
\\ State: [Expls Facts NextID]
\\   Expls:  [[Id Formula Deps Banner] ...]  (reverse chronological)
\\   Facts:  [[Formula | Id] ...]            (reverse chronological)
\\   NextID: fixnum starting at 1

(define anvil.plan.empty
  -> [[] [] 1])

(define anvil.plan.fact-id
  Formula Facts ->
    (let Hit (assoc Formula Facts)
      (if (cons? Hit) (tl Hit) -1)))

(define anvil.plan.record
  Formula Deps Kind [Expls Facts NextID] ->
    (if (> (anvil.plan.fact-id Formula Facts) -1)
        [Expls Facts NextID]
        (let Banner (if (= Kind "")
                        (make-string "Incidence consequence ~A." NextID)
                        Kind)
          [[[NextID Formula Deps Banner] | Expls]
           [[Formula | NextID] | Facts]
           (+ NextID 1)])))

\\ --- 3. Formula & Support Helpers ---

\\ Left-associate conjunctions: ((((A & B) & C) & D) => Goal)
(define anvil.left-conj
  [A] -> A
  [A B | Rest] -> (anvil.left-conj [[A & B] | Rest]))

(define anvil.make-imp
  [] Conc -> Conc
  Hyps Conc -> [(anvil.left-conj Hyps) => Conc])

(define anvil.flatten-conj
  [A & B] -> (append (anvil.flatten-conj A) (anvil.flatten-conj B))
  A -> [A])

(define anvil.hyps-hold?
  Ant Hyps -> (every? (/. H (element? H Hyps)) (anvil.flatten-conj Ant)))

(define anvil.keep-in
  _ [] -> []
  Set [X | Xs] ->
    (if (element? X Set) [X | (anvil.keep-in Set Xs)] (anvil.keep-in Set Xs)))

(define anvil.filter-eqs
  [] -> []
  [[X = Y] | Rest] -> [[X = Y] | (anvil.filter-eqs Rest)]
  [_ | Rest] -> (anvil.filter-eqs Rest))

(define anvil.filter-incs
  [] -> []
  [[incident P L] | Rest] -> [[incident P L] | (anvil.filter-incs Rest)]
  [_ | Rest] -> (anvil.filter-incs Rest))

\\ Extract all conclusions currently valid under branch assumptions Hyps.
(define anvil.active-concs
  [] _ -> []
  [[[Ant => Conc] | _] | Rest] Hyps ->
    (if (anvil.hyps-hold? Ant Hyps)
        (adjoin Conc (anvil.active-concs Rest Hyps))
        (anvil.active-concs Rest Hyps))
  [[Atom | _] | Rest] Hyps -> (adjoin Atom (anvil.active-concs Rest Hyps)))

(define anvil.known-atoms
  [_ Facts _] BaseFacts Hyps ->
    (union Hyps (union BaseFacts (anvil.active-concs Facts Hyps))))

\\ Find the minimal [UsedHyps DepIds] justifying Atom under current Hyps.
(define anvil.atom-support
  Atom Hyps BaseFacts Facts ->
    (cases (element? Atom BaseFacts) [[] []]
           (element? Atom Hyps) [[Atom] []]
           true (anvil.find-derived-support Atom Hyps Facts)))

(define anvil.find-derived-support
  _ _ [] -> fail
  Atom Hyps [[[Ant => Atom] | Id] | Rest] ->
    (if (anvil.hyps-hold? Ant Hyps)
        [(anvil.flatten-conj Ant) [Id]]
        (anvil.find-derived-support Atom Hyps Rest))
  Atom Hyps [[Atom | Id] | _] -> [[] [Id]]
  Atom Hyps [_ | Rest] -> (anvil.find-derived-support Atom Hyps Rest))

(define anvil.atoms-support
  [] _ _ _ AccH AccD -> [AccH AccD]
  [A | As] Hyps BaseFacts Facts AccH AccD ->
    (let Sup (anvil.atom-support A Hyps BaseFacts Facts)
      (if (= Sup fail)
          fail
          (anvil.atoms-support As Hyps BaseFacts Facts
            (union (hd Sup) AccH)
            (union (hd (tl Sup)) AccD)))))

(define anvil.lookup-expl
  _ [] -> []
  Id [[Id Formula Deps Banner] | _] -> [Id Formula Deps Banner]
  Id [_ | Rest] -> (anvil.lookup-expl Id Rest))

(define anvil.expl-hyps
  [_ [Ant => _] _ _] -> (anvil.flatten-conj Ant)
  _ -> [])

(define anvil.expl-deps
  [_ _ Deps _] -> Deps
  _ -> [])

\\ --- 4. Bounded 1-Hop Micro-Lemma Saturation under Branch Assumptions ---
\\ Emits explicit 1-hop symmetry, transitivity, point-congruence, line-congruence,
\\ and goal-trigger lemmas so THORN certifies each step in milliseconds with
\\ general rewriting disabled (thorn.*rewrite?* = false).

(define anvil.saturate-branch
  Hyps BaseFacts GoalRules State ->
    (anvil.saturate-fixpoint 4 Hyps BaseFacts GoalRules State))

(define anvil.saturate-fixpoint
  0 _ _ _ State -> State
  Fuel Hyps BaseFacts GoalRules State ->
    (let Before (nth 3 State)
         Atoms (anvil.known-atoms State BaseFacts Hyps)
         Eqs (anvil.filter-eqs Atoms)
         Incs (anvil.filter-incs Atoms)
         S0 (anvil.step-symmetry Hyps Eqs BaseFacts State)
         Atoms1 (anvil.known-atoms S0 BaseFacts Hyps)
         Eqs1 (anvil.filter-eqs Atoms1)
         S1 (anvil.step-transitivity Hyps Eqs1 Eqs1 BaseFacts S0)
         S2 (anvil.step-congruence-pt Hyps Eqs1 Incs BaseFacts S1)
         S3 (anvil.step-congruence-ln Hyps Eqs1 Incs BaseFacts S2)
         Atoms2 (anvil.known-atoms S3 BaseFacts Hyps)
         S4 (anvil.step-goal-rules Hyps Atoms2 BaseFacts GoalRules S3)
         After (nth 3 S4)
      (if (or (= Before After)
              (> (anvil.find-goal-for Hyps (nth 2 S4)) -1))
          S4
          (anvil.saturate-fixpoint (- Fuel 1) Hyps BaseFacts GoalRules S4))))

\\ Symmetry: (X = Y) => (Y = X)
(define anvil.step-symmetry
  _ [] _ State -> State
  Hyps [[X = Y] | Rest] BaseFacts State ->
    (if (= X Y)
        (anvil.step-symmetry Hyps Rest BaseFacts State)
        (let Sup (anvil.atom-support [X = Y] Hyps BaseFacts (nth 2 State))
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                      (if (= (anvil.atom-support [Y = X] Hyps BaseFacts (nth 2 State)) fail)
                          (anvil.plan.record (anvil.make-imp Used [Y = X]) Deps "" State)
                          State)))
          (anvil.step-symmetry Hyps Rest BaseFacts S1)))
  Hyps [_ | Rest] BaseFacts State -> (anvil.step-symmetry Hyps Rest BaseFacts State))

\\ Transitivity: (X = Y) & (Y = Z) => (X = Z)
(define anvil.step-transitivity
  _ [] _ _ State -> State
  Hyps [[X = Y] | Rest] AllEqs BaseFacts State ->
    (let S1 (anvil.trans-inner Hyps X Y AllEqs BaseFacts State)
      (anvil.step-transitivity Hyps Rest AllEqs BaseFacts S1))
  Hyps [_ | Rest] AllEqs BaseFacts State ->
    (anvil.step-transitivity Hyps Rest AllEqs BaseFacts State))

(define anvil.trans-inner
  _ _ _ [] _ State -> State
  Hyps X Y [[Y = Z] | Rest] BaseFacts State ->
    (if (or (= X Z) (not (= (anvil.atom-support [X = Z] Hyps BaseFacts (nth 2 State)) fail)))
        (anvil.trans-inner Hyps X Y Rest BaseFacts State)
        (let Sup (anvil.atoms-support [[X = Y] [Y = Z]] Hyps BaseFacts (nth 2 State) [] [])
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                      (anvil.plan.record (anvil.make-imp Used [X = Z]) Deps "" State)))
          (anvil.trans-inner Hyps X Y Rest BaseFacts S1)))
  Hyps X Y [_ | Rest] BaseFacts State ->
    (anvil.trans-inner Hyps X Y Rest BaseFacts State))

\\ Point congruence: (X = Y) & (incident Y L) => (incident X L)
(define anvil.step-congruence-pt
  _ [] _ _ State -> State
  Hyps [[X = Y] | Rest] Incs BaseFacts State ->
    (let S1 (anvil.cong-pt-inner Hyps X Y Incs BaseFacts State)
      (anvil.step-congruence-pt Hyps Rest Incs BaseFacts S1))
  Hyps [_ | Rest] Incs BaseFacts State ->
    (anvil.step-congruence-pt Hyps Rest Incs BaseFacts State))

(define anvil.cong-pt-inner
  _ _ _ [] _ State -> State
  Hyps X Y [[incident Y L] | Rest] BaseFacts State ->
    (if (not (= (anvil.atom-support [incident X L] Hyps BaseFacts (nth 2 State)) fail))
        (anvil.cong-pt-inner Hyps X Y Rest BaseFacts State)
        (let Sup (anvil.atoms-support [[X = Y] [incident Y L]] Hyps BaseFacts (nth 2 State) [] [])
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                      (anvil.plan.record (anvil.make-imp Used [incident X L]) Deps "" State)))
          (anvil.cong-pt-inner Hyps X Y Rest BaseFacts S1)))
  Hyps X Y [_ | Rest] BaseFacts State ->
    (anvil.cong-pt-inner Hyps X Y Rest BaseFacts State))

\\ Line congruence: (incident P L1) & (L1 = L2) => (incident P L2)
(define anvil.step-congruence-ln
  _ [] _ _ State -> State
  Hyps [[L1 = L2] | Rest] Incs BaseFacts State ->
    (let S1 (anvil.cong-ln-inner Hyps L1 L2 Incs BaseFacts State)
      (anvil.step-congruence-ln Hyps Rest Incs BaseFacts S1))
  Hyps [_ | Rest] Incs BaseFacts State ->
    (anvil.step-congruence-ln Hyps Rest Incs BaseFacts State))

(define anvil.cong-ln-inner
  _ _ _ [] _ State -> State
  Hyps L1 L2 [[incident P L1] | Rest] BaseFacts State ->
    (if (not (= (anvil.atom-support [incident P L2] Hyps BaseFacts (nth 2 State)) fail))
        (anvil.cong-ln-inner Hyps L1 L2 Rest BaseFacts State)
        (let Sup (anvil.atoms-support [[incident P L1] [L1 = L2]] Hyps BaseFacts (nth 2 State) [] [])
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                      (anvil.plan.record (anvil.make-imp Used [incident P L2]) Deps "" State)))
          (anvil.cong-ln-inner Hyps L1 L2 Rest BaseFacts S1)))
  Hyps L1 L2 [_ | Rest] BaseFacts State ->
    (anvil.cong-ln-inner Hyps L1 L2 Rest BaseFacts State))

\\ Goal triggers: fire `goal` as soon as all atoms in a trigger are justified.
(define anvil.step-goal-rules
  _ _ _ [] State -> State
  Hyps Atoms BaseFacts [Req | Rest] State ->
    (if (every? (/. A (element? A Atoms)) Req)
        (let Sup (anvil.atoms-support Req Hyps BaseFacts (nth 2 State) [] [])
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                      (anvil.plan.record (anvil.make-imp Used goal) Deps "" State)))
          (anvil.step-goal-rules Hyps Atoms BaseFacts Rest S1))
        (anvil.step-goal-rules Hyps Atoms BaseFacts Rest State)))

\\ --- 5. Disjunctive Case-Split Search (Guided by Native E-Graph) ---

(define anvil.candidate-splits
  Atoms ->
    (let Eqs (anvil.filter-eqs Atoms)
         Incs (anvil.filter-incs Atoms)
         G (anvil.eg.build-branch Eqs)
      (anvil.find-quads G Incs Incs [])))

(define anvil.find-quads
  _ [] _ Acc -> (reverse Acc)
  G [[incident P1 L1] | Rest] AllIncs Acc ->
    (let Acc1 (anvil.quads-p2 G P1 L1 AllIncs AllIncs Acc)
      (anvil.find-quads G Rest AllIncs Acc1)))

(define anvil.quads-p2
  _ _ _ [] _ Acc -> Acc
  G P1 L1 [[incident P2 L1] | Rest] AllIncs Acc ->
    (if (or (= P1 P2) (anvil.eg.equiv? G P1 P2))
        (anvil.quads-p2 G P1 L1 Rest AllIncs Acc)
        (let Acc1 (anvil.quads-l2 G P1 P2 L1 AllIncs AllIncs Acc)
          (anvil.quads-p2 G P1 L1 Rest AllIncs Acc1)))
  G P1 L1 [_ | Rest] AllIncs Acc ->
    (anvil.quads-p2 G P1 L1 Rest AllIncs Acc))

(define anvil.quads-l2
  _ _ _ _ [] _ Acc -> Acc
  G P1 P2 L1 [[incident P1 L2] | Rest] AllIncs Acc ->
    (if (or (= L1 L2)
            (anvil.eg.equiv? G L1 L2)
            (not (element? [incident P2 L2] AllIncs)))
        (anvil.quads-l2 G P1 P2 L1 Rest AllIncs Acc)
        (let Split [[P1 = P2] [L1 = L2]
                    [[incident P1 L1] [incident P1 L2] [incident P2 L1] [incident P2 L2]]]
          (if (anvil.split-seen? Split Acc)
              (anvil.quads-l2 G P1 P2 L1 Rest AllIncs Acc)
              (anvil.quads-l2 G P1 P2 L1 Rest AllIncs [Split | Acc]))))
  G P1 P2 L1 [_ | Rest] AllIncs Acc ->
    (anvil.quads-l2 G P1 P2 L1 Rest AllIncs Acc))

(define anvil.split-seen?
  _ [] -> false
  [[P1 = P2] [L1 = L2] _] [[[Q1 = Q2] [M1 = M2] _] | Rest] ->
    (or (and (or (and (= P1 Q1) (= P2 Q2)) (and (= P1 Q2) (= P2 Q1)))
             (or (and (= L1 M1) (= L2 M2)) (and (= L1 M2) (= L2 M1))))
        (anvil.split-seen? [[P1 = P2] [L1 = L2] []] Rest)))

(define anvil.find-goal-for
  _ [] -> -1
  Hyps [[[Ant => goal] | Id] | Rest] ->
    (if (anvil.hyps-hold? Ant Hyps) Id (anvil.find-goal-for Hyps Rest))
  Hyps [[goal | Id] | _] -> Id
  Hyps [_ | Rest] -> (anvil.find-goal-for Hyps Rest))

\\ Recursive case-splitting planner: returns [ClosedId UpdatedState] or [-1 UpdatedState].
(define anvil.plan-cases
  SplitDepth Hyps BaseFacts GoalRules State ->
    (let S1 (anvil.saturate-branch Hyps BaseFacts GoalRules State)
         DirectId (anvil.find-goal-for Hyps (nth 2 S1))
      (if (> DirectId -1)
          [DirectId S1]
          (if (<= SplitDepth 0)
              [-1 S1]
              (let Atoms (anvil.known-atoms S1 BaseFacts Hyps)
                   Splits (anvil.candidate-splits Atoms)
                (anvil.try-splits SplitDepth Splits Hyps BaseFacts GoalRules S1))))))

(define anvil.try-splits
  _ [] _ _ _ State -> [-1 State]
  Depth [[BrA BrB QuadIncs] | Rest] Hyps BaseFacts GoalRules State ->
    (anvil.try-one-split Depth BrA BrB QuadIncs Rest Hyps BaseFacts GoalRules State))

(define anvil.try-one-split
  Depth BrA BrB QuadIncs Rest Hyps BaseFacts GoalRules State ->
    (let ResA (anvil.plan-cases (- Depth 1) (append Hyps [BrA]) BaseFacts GoalRules State)
         IdA (hd ResA)
         SA (hd (tl ResA))
      (if (= IdA -1)
          (anvil.try-splits Depth Rest Hyps BaseFacts GoalRules SA)
          (let ResB (anvil.plan-cases (- Depth 1) (append Hyps [BrB]) BaseFacts GoalRules SA)
               IdB (hd ResB)
               SB (hd (tl ResB))
            (if (= IdB -1)
                (anvil.try-splits Depth Rest Hyps BaseFacts GoalRules SB)
                (let QuadSup (anvil.atoms-support QuadIncs Hyps BaseFacts (nth 2 SB) [] [])
                     SplitHyps (if (= QuadSup fail) Hyps (anvil.keep-in (hd QuadSup) Hyps))
                     QuadDeps (if (= QuadSup fail) [] (hd (tl QuadSup)))
                     SplitFormula (anvil.make-imp SplitHyps [BrA v BrB])
                     SC (anvil.plan.record SplitFormula QuadDeps
                          "Two common points force point coincidence or line coincidence." SB)
                     SplitId (anvil.plan.fact-id SplitFormula (nth 2 SC))
                     ExplsC (nth 1 SC)
                     HypsA (remove BrA (anvil.expl-hyps (anvil.lookup-expl IdA ExplsC)))
                     HypsB (remove BrB (anvil.expl-hyps (anvil.lookup-expl IdB ExplsC)))
                     AllUsed (anvil.keep-in (union SplitHyps (union HypsA HypsB)) Hyps)
                     MergeDeps [SplitId IdA IdB]
                     MergeFormula (anvil.make-imp AllUsed goal)
                     SD (anvil.plan.record MergeFormula MergeDeps
                          "Close both alternatives of this geometric case." SC)
                     MergeId (anvil.plan.fact-id MergeFormula (nth 2 SD))
                  [MergeId SD]))))))

\\ --- 6. Backward DAG Reachability Pruning & THORN Certification ---

(define anvil.reachable-ids
  [] _ Seen -> Seen
  [Id | Work] Expls Seen ->
    (if (element? Id Seen)
        (anvil.reachable-ids Work Expls Seen)
        (let Deps (anvil.expl-deps (anvil.lookup-expl Id Expls))
          (anvil.reachable-ids (append Deps Work) Expls [Id | Seen]))))

(define anvil.emit-surviving-lemmas
  [] _ -> ok
  [[Id Formula _ Banner] | Rest] KeepIds ->
    (do (if (element? Id KeepIds)
            (plan.lemma Banner Formula)
            skip)
        (anvil.emit-surviving-lemmas Rest KeepIds)))

(define anvil.auto-prove-cases
  SplitDepth InitialHyps BaseFacts GoalTriggers ->
    (let Res (anvil.plan-cases SplitDepth InitialHyps BaseFacts GoalTriggers (anvil.plan.empty))
         RootId (hd Res)
         FinalState (hd (tl Res))
      (if (= RootId -1)
          (error "[ANVIL] Planner could not close all case splits within depth ~A" SplitDepth)
          (let Expls (reverse (nth 1 FinalState))
               Keep (anvil.reachable-ids [RootId] Expls [])
               _ (output "[ANVIL] Explored ~A consequences; ~A needed for proof DAG.~%"
                         (- (nth 3 FinalState) 1) (length Keep))
            (anvil.emit-surviving-lemmas Expls Keep)))))
