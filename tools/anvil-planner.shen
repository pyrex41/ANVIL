\\ tools/anvil-planner.shen
\\ Generalized E-Graph Congruence Closure + Disjunctive Case-Split Planner for THORN / ANVIL.
\\ Extends Mark Tarver's THORN20 + (datatype plan) architecture directly:
\\   1. Extracts symmetry, transitivity, n-ary predicate congruence, disjunctive split rules,
\\      and goal triggers directly from any THORN KB.
\\   2. Uses Shen/JIT's native `-m egraph` for branch congruence closure & split pruning.
\\   3. Prunes dead branches via backward DAG reachability.
\\   4. Synthesizes a literal Tarver `(datatype plan)` with minimal `(kb-> Slice)` premise
\\      subsets per lemma, statically type-checks it with Shen's `(shen.typecheck ... plan)`,
\\      and certifies every minimal slice through THORN20 into `prf.txt`.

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
\\   Expls:  [[Id Formula DepIds BaseAxioms Banner] ...]  (reverse chronological)
\\   Facts:  [[Formula | Id] ...]                         (reverse chronological)
\\   NextID: fixnum starting at 1

(define anvil.plan.empty
  -> [[] [] 1])

(define anvil.plan.fact-id
  Formula Facts ->
    (let Hit (assoc Formula Facts)
      (if (cons? Hit) (tl Hit) -1)))

(define anvil.plan.record
  Formula Deps BaseAxs Kind [Expls Facts NextID] ->
    (if (> (anvil.plan.fact-id Formula Facts) -1)
        [Expls Facts NextID]
        (let Banner (if (= Kind "")
                        (make-string "Derived consequence ~A." NextID)
                        Kind)
          [[[NextID Formula Deps BaseAxs Banner] | Expls]
           [[Formula | NextID] | Facts]
           (+ NextID 1)])))

\\ --- 3. Formula, KB Rule Extraction & Support Helpers ---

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

(define anvil.ground-pred-atom?
  [X = Y] -> false
  [F | Args] -> (and (symbol? F)
                     (not (element? F [all exists ~ v & => <=>]))
                     (cons? Args))
  _ -> false)

(define anvil.filter-pred-atoms
  [] -> []
  [A | Rest] -> (if (anvil.ground-pred-atom? A)
                    [A | (anvil.filter-pred-atoms Rest)]
                    (anvil.filter-pred-atoms Rest)))

(define anvil.peel-vars
  [all V Body] Vars -> (anvil.peel-vars Body (append Vars [V]))
  Body Vars -> [Vars Body])

(define anvil.ground-fact?
  [all _ _] -> false
  [exists _ _] -> false
  [_ => _] -> false
  [_ <=> _] -> false
  [_ v _] -> false
  [_ & _] -> false
  [~ _] -> false
  _ -> true)

(define anvil.extract-base-facts
  [] -> []
  [Ax | Rest] ->
    (if (anvil.ground-fact? Ax)
        [Ax | (anvil.extract-base-facts Rest)]
        (anvil.extract-base-facts Rest)))

\\ Extract equality symmetry axiom from KB: [all x [all y [[x = y] => [y = x]]]]
(define anvil.find-sym-axiom
  [] -> []
  [Ax | Rest] ->
    (let P (anvil.peel-vars Ax [])
         Vs (hd P)
         M (hd (tl P))
      (if (and (= (length Vs) 2)
               (cons? M) (= (length M) 3) (= (hd (tl M)) =>)
               (let Ant (hd M) Conc (hd (tl (tl M)))
                 (and (cons? Ant) (= (length Ant) 3) (= (hd (tl Ant)) =)
                      (cons? Conc) (= (length Conc) 3) (= (hd (tl Conc)) =)
                      (= (hd Ant) (hd (tl (tl Conc))))
                      (= (hd (tl (tl Ant))) (hd Conc)))))
          [Ax]
          (anvil.find-sym-axiom Rest))))

\\ Extract equality transitivity axiom from KB: [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]]
(define anvil.find-trans-axiom
  [] -> []
  [Ax | Rest] ->
    (let P (anvil.peel-vars Ax [])
         Vs (hd P)
         M (hd (tl P))
      (if (and (= (length Vs) 3)
               (cons? M) (= (length M) 3) (= (hd (tl M)) =>)
               (let Prems (anvil.flatten-conj (hd M))
                    Conc (hd (tl (tl M)))
                 (and (= (length Prems) 2)
                      (cons? Conc) (= (length Conc) 3) (= (hd (tl Conc)) =)
                      (let E1 (hd Prems) E2 (hd (tl Prems))
                        (and (cons? E1) (= (length E1) 3) (= (hd (tl E1)) =)
                             (cons? E2) (= (length E2) 3) (= (hd (tl E2)) =)
                             (= (hd (tl (tl E1))) (hd E2))
                             (= (hd E1) (hd Conc))
                             (= (hd (tl (tl E2))) (hd (tl (tl Conc)))))))))
          [Ax]
          (anvil.find-trans-axiom Rest))))

\\ Find differing argument position (1-based) between two same-predicate atoms.
(define anvil.diff-arg-pos
  [] [] _ Diffs -> Diffs
  [A | As] [B | Bs] I Diffs ->
    (anvil.diff-arg-pos As Bs (+ I 1)
      (if (= A B) Diffs [[I A B] | Diffs]))
  _ _ _ _ -> [[0 fail fail] [0 fail fail]])

\\ Recognize a single-argument congruence axiom for any n-ary predicate P:
\\   [all ... [[[X = Y] & [P ... Y ...]] => [P ... X ...]]]  -> [P Idx rl Ax]
\\   [all ... [[[X = Y] & [P ... X ...]] => [P ... Y ...]]]  -> [P Idx lr Ax]
\\   (either conjunct order accepted)
(define anvil.match-cong-pair
  Eq Prem Conc Ax ->
    (if (and (cons? Eq) (= (length Eq) 3) (= (hd (tl Eq)) =)
             (anvil.ground-pred-atom? Prem) (anvil.ground-pred-atom? Conc)
             (= (hd Prem) (hd Conc)) (= (length Prem) (length Conc)))
        (let X (hd Eq)
             Y (hd (tl (tl Eq)))
             Diffs (anvil.diff-arg-pos (tl Prem) (tl Conc) 1 [])
          (if (= (length Diffs) 1)
              (let D (hd Diffs)
                   Idx (hd D)
                   From (hd (tl D))
                   To (hd (tl (tl D)))
                (cases (and (= From X) (= To Y)) [[(hd Prem) Idx lr Ax]]
                       (and (= From Y) (= To X)) [[(hd Prem) Idx rl Ax]]
                       true []))
              []))
        [])
  _ _ _ _ -> [])

(define anvil.extract-cong-rules
  [] -> []
  [Ax | Rest] ->
    (let P (anvil.peel-vars Ax [])
         M (hd (tl P))
         Found (if (and (cons? M) (= (length M) 3) (= (hd (tl M)) =>))
                   (let Prems (anvil.flatten-conj (hd M))
                        Conc (hd (tl (tl M)))
                     (if (= (length Prems) 2)
                         (let R1 (anvil.match-cong-pair (hd Prems) (hd (tl Prems)) Conc Ax)
                           (if (cons? R1)
                               R1
                               (anvil.match-cong-pair (hd (tl Prems)) (hd Prems) Conc Ax)))
                         []))
                   [])
      (append Found (anvil.extract-cong-rules Rest))))

\\ Extract disjunctive case-split rules: [all V1 ... [Premises => [D1 v D2]]]
\\ Returns list of [Vars Premises D1 D2 Ax].
(define anvil.extract-split-rules
  [] -> []
  [Ax | Rest] ->
    (let P (anvil.peel-vars Ax [])
         Vs (hd P)
         M (hd (tl P))
         Found (if (and (cons? M) (= (length M) 3) (= (hd (tl M)) =>)
                        (let Conc (hd (tl (tl M)))
                          (and (cons? Conc) (= (length Conc) 3) (= (hd (tl Conc)) v))))
                   [[Vs (anvil.flatten-conj (hd M))
                        (hd (hd (tl (tl M))))
                        (hd (tl (tl (hd (tl (tl M))))))
                        Ax]]
                   [])
      (append Found (anvil.extract-split-rules Rest))))

\\ Extract goal rules: [all V1 ... [Premises => GoalSym]]
\\ Returns list of [Vars Premises Ax].
(define anvil.extract-goal-rules
  [] _ -> []
  [Ax | Rest] GoalSym ->
    (let P (anvil.peel-vars Ax [])
         Vs (hd P)
         M (hd (tl P))
         Found (if (and (cons? M) (= (length M) 3) (= (hd (tl M)) =>)
                        (= (hd (tl (tl M))) GoalSym))
                   [[Vs (anvil.flatten-conj (hd M)) Ax]]
                   [])
      (append Found (anvil.extract-goal-rules Rest GoalSym))))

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

\\ Find minimal [UsedHyps DepIds BaseAxs] justifying Atom under current Hyps.
(define anvil.atom-support
  Atom Hyps BaseFacts Facts ->
    (cases (element? Atom BaseFacts) [[] [] [Atom]]
           (element? Atom Hyps) [[Atom] [] []]
           true (anvil.find-derived-support Atom Hyps Facts)))

(define anvil.find-derived-support
  _ _ [] -> fail
  Atom Hyps [[[Ant => Atom] | Id] | Rest] ->
    (if (anvil.hyps-hold? Ant Hyps)
        [(anvil.flatten-conj Ant) [Id] []]
        (anvil.find-derived-support Atom Hyps Rest))
  Atom Hyps [[Atom | Id] | _] -> [[] [Id] []]
  Atom Hyps [_ | Rest] -> (anvil.find-derived-support Atom Hyps Rest))

(define anvil.atoms-support
  [] _ _ _ AccH AccD AccB -> [AccH AccD AccB]
  [A | As] Hyps BaseFacts Facts AccH AccD AccB ->
    (let Sup (anvil.atom-support A Hyps BaseFacts Facts)
      (if (= Sup fail)
          fail
          (anvil.atoms-support As Hyps BaseFacts Facts
            (union (hd Sup) AccH)
            (union (hd (tl Sup)) AccD)
            (union (hd (tl (tl Sup))) AccB)))))

(define anvil.lookup-expl
  _ [] -> []
  Id [[Id Formula Deps BaseAxs Banner] | _] -> [Id Formula Deps BaseAxs Banner]
  Id [_ | Rest] -> (anvil.lookup-expl Id Rest))

(define anvil.expl-formula
  [_ Formula _ _ _] -> Formula
  _ -> [])

(define anvil.expl-hyps
  [_ [Ant => _] _ _ _] -> (anvil.flatten-conj Ant)
  _ -> [])

(define anvil.expl-deps
  [_ _ Deps _ _] -> Deps
  _ -> [])

\\ --- 4. Generalized 1-Hop Micro-Lemma Saturation under Branch Assumptions ---
\\ Context Ctx = [BaseFacts SymAx TransAx CongRules SplitRules GoalRules GoalSym]

(define anvil.saturate-branch
  Hyps Ctx State ->
    (anvil.saturate-fixpoint 4 Hyps Ctx State))

(define anvil.saturate-fixpoint
  0 _ _ State -> State
  Fuel Hyps Ctx State ->
    (let Before (nth 3 State)
         BaseFacts (nth 1 Ctx)
         SymAx (nth 2 Ctx)
         TransAx (nth 3 Ctx)
         CongRules (nth 4 Ctx)
         GoalRules (nth 6 Ctx)
         GoalSym (nth 7 Ctx)
         Atoms (anvil.known-atoms State BaseFacts Hyps)
         Eqs (anvil.filter-eqs Atoms)
         Preds (anvil.filter-pred-atoms Atoms)
         S0 (if (cons? SymAx)
                (anvil.step-symmetry Hyps Eqs BaseFacts (hd SymAx) State)
                State)
         Atoms1 (anvil.known-atoms S0 BaseFacts Hyps)
         Eqs1 (anvil.filter-eqs Atoms1)
         S1 (if (cons? TransAx)
                (anvil.step-transitivity Hyps Eqs1 Eqs1 BaseFacts (hd TransAx) S0)
                S0)
         S2 (anvil.step-congruence-any Hyps Eqs1 Preds CongRules BaseFacts S1)
         Atoms2 (anvil.known-atoms S2 BaseFacts Hyps)
         S3 (anvil.step-goal-rules Hyps Atoms2 BaseFacts GoalRules GoalSym S2)
         After (nth 3 S3)
      (if (or (= Before After)
              (> (anvil.find-goal-for Hyps GoalSym (nth 2 S3)) -1))
          S3
          (anvil.saturate-fixpoint (- Fuel 1) Hyps Ctx S3))))

\\ Symmetry: (X = Y) => (Y = X)
(define anvil.step-symmetry
  _ [] _ _ State -> State
  Hyps [[X = Y] | Rest] BaseFacts SymAx State ->
    (if (= X Y)
        (anvil.step-symmetry Hyps Rest BaseFacts SymAx State)
        (let Sup (anvil.atom-support [X = Y] Hyps BaseFacts (nth 2 State))
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                         BaseAxs (adjoin SymAx (hd (tl (tl Sup))))
                      (if (= (anvil.atom-support [Y = X] Hyps BaseFacts (nth 2 State)) fail)
                          (anvil.plan.record (anvil.make-imp Used [Y = X]) Deps BaseAxs "" State)
                          State)))
          (anvil.step-symmetry Hyps Rest BaseFacts SymAx S1)))
  Hyps [_ | Rest] BaseFacts SymAx State ->
    (anvil.step-symmetry Hyps Rest BaseFacts SymAx State))

\\ Transitivity: (X = Y) & (Y = Z) => (X = Z)
(define anvil.step-transitivity
  _ [] _ _ _ State -> State
  Hyps [[X = Y] | Rest] AllEqs BaseFacts TransAx State ->
    (let S1 (anvil.trans-inner Hyps X Y AllEqs BaseFacts TransAx State)
      (anvil.step-transitivity Hyps Rest AllEqs BaseFacts TransAx S1))
  Hyps [_ | Rest] AllEqs BaseFacts TransAx State ->
    (anvil.step-transitivity Hyps Rest AllEqs BaseFacts TransAx State))

(define anvil.trans-inner
  _ _ _ [] _ _ State -> State
  Hyps X Y [[Y = Z] | Rest] BaseFacts TransAx State ->
    (if (or (= X Z) (not (= (anvil.atom-support [X = Z] Hyps BaseFacts (nth 2 State)) fail)))
        (anvil.trans-inner Hyps X Y Rest BaseFacts TransAx State)
        (let Sup (anvil.atoms-support [[X = Y] [Y = Z]] Hyps BaseFacts (nth 2 State) [] [] [])
             S1 (if (= Sup fail)
                    State
                    (let Used (anvil.keep-in (hd Sup) Hyps)
                         Deps (hd (tl Sup))
                         BaseAxs (adjoin TransAx (hd (tl (tl Sup))))
                      (anvil.plan.record (anvil.make-imp Used [X = Z]) Deps BaseAxs "" State)))
          (anvil.trans-inner Hyps X Y Rest BaseFacts TransAx S1)))
  Hyps X Y [_ | Rest] BaseFacts TransAx State ->
    (anvil.trans-inner Hyps X Y Rest BaseFacts TransAx State))

\\ General n-ary predicate congruence driven by KB congruence rules [Pred Idx Dir Ax].
(define anvil.replace-nth
  1 Val [_ | Rest] -> [Val | Rest]
  I Val [H | Rest] -> [H | (anvil.replace-nth (- I 1) Val Rest)])

(define anvil.step-congruence-any
  _ _ _ [] _ State -> State
  Hyps Eqs Preds [[Pred Idx Dir CongAx] | Rest] BaseFacts State ->
    (let S1 (anvil.cong-rule-eqs Hyps Eqs Preds Pred Idx Dir CongAx BaseFacts State)
      (anvil.step-congruence-any Hyps Eqs Preds Rest BaseFacts S1)))

(define anvil.cong-rule-eqs
  _ [] _ _ _ _ _ _ State -> State
  Hyps [[X = Y] | Rest] Preds Pred Idx Dir CongAx BaseFacts State ->
    (let From (if (= Dir lr) X Y)
         To   (if (= Dir lr) Y X)
         S1 (anvil.cong-rule-preds Hyps [X = Y] From To Preds Pred Idx CongAx BaseFacts State)
      (anvil.cong-rule-eqs Hyps Rest Preds Pred Idx Dir CongAx BaseFacts S1))
  Hyps [_ | Rest] Preds Pred Idx Dir CongAx BaseFacts State ->
    (anvil.cong-rule-eqs Hyps Rest Preds Pred Idx Dir CongAx BaseFacts State))

(define anvil.cong-rule-preds
  _ _ _ _ [] _ _ _ _ State -> State
  Hyps Eq From To [[Pred | Args] | Rest] Pred Idx CongAx BaseFacts State ->
    (if (and (>= (length Args) Idx) (= (nth Idx Args) From))
        (let NewAtom [Pred | (anvil.replace-nth Idx To Args)]
             S1 (if (not (= (anvil.atom-support NewAtom Hyps BaseFacts (nth 2 State)) fail))
                    State
                    (let Sup (anvil.atoms-support [Eq [Pred | Args]] Hyps BaseFacts (nth 2 State) [] [] [])
                      (if (= Sup fail)
                          State
                          (let Used (anvil.keep-in (hd Sup) Hyps)
                               Deps (hd (tl Sup))
                               BaseAxs (adjoin CongAx (hd (tl (tl Sup))))
                            (anvil.plan.record (anvil.make-imp Used NewAtom) Deps BaseAxs "" State)))))
          (anvil.cong-rule-preds Hyps Eq From To Rest Pred Idx CongAx BaseFacts S1))
        (anvil.cong-rule-preds Hyps Eq From To Rest Pred Idx CongAx BaseFacts State))
  Hyps Eq From To [_ | Rest] Pred Idx CongAx BaseFacts State ->
    (anvil.cong-rule-preds Hyps Eq From To Rest Pred Idx CongAx BaseFacts State))

\\ Formula-aware matching & substitution (handles infix [X = Y] where X is in head position).
(define anvil.subst-formula
  X Subst -> (let Hit (assoc X Subst) (if (cons? Hit) (tl Hit) X))
    where (symbol? X)
  [H | T] Subst -> [(anvil.subst-formula H Subst) | (anvil.subst-formula T Subst)]
  X _ -> X)

(define anvil.match-formula
  [P1 = P2] [T1 = T2] Vars Subst ->
    (let S1 (anvil.match P1 T1 Vars Subst)
      (if (= S1 fail) fail (anvil.match P2 T2 Vars S1)))
  Pat Target Vars Subst -> (anvil.match Pat Target Vars Subst))

\\ Pattern matching for general multi-premise Horn / disjunctive / goal rules over ground Atoms.
(define anvil.match-premises
  [] _ _ Subst Matched -> [[Subst (reverse Matched)]]
  [P | Ps] Atoms Vars Subst Matched ->
    (anvil.match-one-prem P Ps Atoms Atoms Vars Subst Matched))

(define anvil.match-one-prem
  _ _ [] _ _ _ _ -> []
  P Ps [Atom | Rest] AllAtoms Vars Subst Matched ->
    (let NextSubst (anvil.match-formula P Atom Vars Subst)
         Here (if (= NextSubst fail)
                  []
                  (anvil.match-premises Ps AllAtoms Vars NextSubst [Atom | Matched]))
      (append Here (anvil.match-one-prem P Ps Rest AllAtoms Vars Subst Matched))))

\\ Goal rules: fire GoalSym as soon as any KB goal rule's premises match Atoms.
(define anvil.step-goal-rules
  _ _ _ [] _ State -> State
  Hyps Atoms BaseFacts [[Vars Prems GoalAx] | Rest] GoalSym State ->
    (let Matches (anvil.match-premises Prems Atoms Vars [] [])
         S1 (anvil.apply-goal-matches Hyps BaseFacts GoalAx GoalSym Matches State)
      (if (> (anvil.find-goal-for Hyps GoalSym (nth 2 S1)) -1)
          S1
          (anvil.step-goal-rules Hyps Atoms BaseFacts Rest GoalSym S1))))

(define anvil.apply-goal-matches
  _ _ _ _ [] State -> State
  Hyps BaseFacts GoalAx GoalSym [[_ MatchedAtoms] | Rest] State ->
    (let Sup (anvil.atoms-support MatchedAtoms Hyps BaseFacts (nth 2 State) [] [] [])
         S1 (if (= Sup fail)
                State
                (let Used (anvil.keep-in (hd Sup) Hyps)
                     Deps (hd (tl Sup))
                     BaseAxs (adjoin GoalAx (hd (tl (tl Sup))))
                  (anvil.plan.record (anvil.make-imp Used GoalSym) Deps BaseAxs "" State)))
      (if (> (anvil.find-goal-for Hyps GoalSym (nth 2 S1)) -1)
          S1
          (anvil.apply-goal-matches Hyps BaseFacts GoalAx GoalSym Rest S1))))

\\ --- 5. Generalized Disjunctive Case-Split Search (Guided by Native E-Graph) ---

(define anvil.disj-redundant?
  G Atoms [X = Y] -> (or (= X Y) (anvil.eg.equiv? G X Y) (element? [X = Y] Atoms))
  _ Atoms Lit -> (element? Lit Atoms))

(define anvil.split-seen?
  _ [] -> false
  [BrA BrB _ _] [[QA QB _ _] | Rest] ->
    (or (and (anvil.lit-same? BrA QA) (anvil.lit-same? BrB QB))
        (and (anvil.lit-same? BrA QB) (anvil.lit-same? BrB QA))
        (anvil.split-seen? [BrA BrB [] []] Rest)))

(define anvil.lit-same?
  [A = B] [C = D] -> (or (and (= A C) (= B D)) (and (= A D) (= B C)))
  A B -> (= A B))

(define anvil.collect-rule-splits
  _ _ _ _ _ [] Acc -> Acc
  G Atoms D1 D2 SplitAx [[Subst Matched] | Rest] Acc ->
    (let BrA (anvil.subst-formula D1 Subst)
         BrB (anvil.subst-formula D2 Subst)
      (if (or (anvil.disj-redundant? G Atoms BrA)
              (anvil.disj-redundant? G Atoms BrB)
              (anvil.split-seen? [BrA BrB [] []] Acc))
          (anvil.collect-rule-splits G Atoms D1 D2 SplitAx Rest Acc)
          (anvil.collect-rule-splits G Atoms D1 D2 SplitAx Rest
            [[BrA BrB Matched SplitAx] | Acc]))))

(define anvil.candidate-splits-rules
  _ _ [] Acc -> (reverse Acc)
  G Atoms [[Vars Prems D1 D2 SplitAx] | Rest] Acc ->
    (let Matches (anvil.match-premises Prems Atoms Vars [] [])
         Acc1 (anvil.collect-rule-splits G Atoms D1 D2 SplitAx Matches Acc)
      (anvil.candidate-splits-rules G Atoms Rest Acc1)))

(define anvil.candidate-splits
  Atoms SplitRules ->
    (let Eqs (anvil.filter-eqs Atoms)
         G (anvil.eg.build-branch Eqs)
      (anvil.candidate-splits-rules G Atoms SplitRules [])))

(define anvil.find-goal-for
  _ _ [] -> -1
  Hyps GoalSym [[[Ant => GoalSym] | Id] | Rest] ->
    (if (anvil.hyps-hold? Ant Hyps) Id (anvil.find-goal-for Hyps GoalSym Rest))
  Hyps GoalSym [[GoalSym | Id] | _] -> Id
  Hyps GoalSym [_ | Rest] -> (anvil.find-goal-for Hyps GoalSym Rest))

\\ Recursive case-splitting planner with clean branch rollback on failure.
(define anvil.plan-cases
  SplitDepth Hyps Ctx State ->
    (let S1 (anvil.saturate-branch Hyps Ctx State)
         BaseFacts (nth 1 Ctx)
         SplitRules (nth 5 Ctx)
         GoalSym (nth 7 Ctx)
         DirectId (anvil.find-goal-for Hyps GoalSym (nth 2 S1))
      (if (> DirectId -1)
          [DirectId S1]
          (if (<= SplitDepth 0)
              [-1 S1]
              (let Atoms (anvil.known-atoms S1 BaseFacts Hyps)
                   Splits (anvil.candidate-splits Atoms SplitRules)
                (anvil.try-splits SplitDepth Splits Hyps Ctx S1))))))

(define anvil.try-splits
  _ [] _ _ State -> [-1 State]
  Depth [[BrA BrB PremAtoms SplitAx] | Rest] Hyps Ctx State ->
    (anvil.try-one-split Depth BrA BrB PremAtoms SplitAx Rest Hyps Ctx State))

(define anvil.try-one-split
  Depth BrA BrB PremAtoms SplitAx Rest Hyps Ctx State ->
    (let ResA (anvil.plan-cases (- Depth 1) (append Hyps [BrA]) Ctx State)
         IdA (hd ResA)
         SA (hd (tl ResA))
      (if (= IdA -1)
          \\ Roll back dead lemmas from failed branch A!
          (anvil.try-splits Depth Rest Hyps Ctx State)
          (let ResB (anvil.plan-cases (- Depth 1) (append Hyps [BrB]) Ctx SA)
               IdB (hd ResB)
               SB (hd (tl ResB))
            (if (= IdB -1)
                \\ Roll back dead lemmas from failed branch B!
                (anvil.try-splits Depth Rest Hyps Ctx State)
                (let BaseFacts (nth 1 Ctx)
                     GoalSym (nth 7 Ctx)
                     PremSup (anvil.atoms-support PremAtoms Hyps BaseFacts (nth 2 SB) [] [] [])
                     SplitHyps (if (= PremSup fail) Hyps (anvil.keep-in (hd PremSup) Hyps))
                     PremDeps (if (= PremSup fail) [] (hd (tl PremSup)))
                     PremBase (if (= PremSup fail) [SplitAx] (adjoin SplitAx (hd (tl (tl PremSup)))))
                     SplitFormula (anvil.make-imp SplitHyps [BrA v BrB])
                     SC (anvil.plan.record SplitFormula PremDeps PremBase
                          "Case split from disjunctive axiom." SB)
                     SplitId (anvil.plan.fact-id SplitFormula (nth 2 SC))
                     ExplsC (nth 1 SC)
                     HypsA (remove BrA (anvil.expl-hyps (anvil.lookup-expl IdA ExplsC)))
                     HypsB (remove BrB (anvil.expl-hyps (anvil.lookup-expl IdB ExplsC)))
                     AllUsed (anvil.keep-in (union SplitHyps (union HypsA HypsB)) Hyps)
                     MergeDeps [SplitId IdA IdB]
                     MergeFormula (anvil.make-imp AllUsed GoalSym)
                     SD (anvil.plan.record MergeFormula MergeDeps []
                          "Close both alternatives of this case split." SC)
                     MergeId (anvil.plan.fact-id MergeFormula (nth 2 SD))
                  [MergeId SD]))))))

\\ --- 6. Backward DAG Pruning -> Minimal-Slice Tarver (datatype plan) -> THORN20 ---

(define anvil.reachable-ids
  [] _ Seen -> Seen
  [Id | Work] Expls Seen ->
    (if (element? Id Seen)
        (anvil.reachable-ids Work Expls Seen)
        (let Deps (anvil.expl-deps (anvil.lookup-expl Id Expls))
          (anvil.reachable-ids (append Deps Work) Expls [Id | Seen]))))

(define anvil.dep-formulas
  [] _ -> []
  [Id | Rest] Expls ->
    [(anvil.expl-formula (anvil.lookup-expl Id Expls)) | (anvil.dep-formulas Rest Expls)])

(define anvil.build-minimal-steps
  [] _ _ -> []
  [[Id Formula Deps BaseAxs Banner] | Rest] KeepIds AllExpls ->
    (if (element? Id KeepIds)
        (let DepForms (anvil.dep-formulas Deps AllExpls)
             Slice (union BaseAxs DepForms)
          [[Banner Slice Formula] | (anvil.build-minimal-steps Rest KeepIds AllExpls)])
        (anvil.build-minimal-steps Rest KeepIds AllExpls)))

(define anvil.make-kb-context
  KB GoalSym ->
    [(anvil.extract-base-facts KB)
     (anvil.find-sym-axiom KB)
     (anvil.find-trans-axiom KB)
     (anvil.extract-cong-rules KB)
     (anvil.extract-split-rules KB)
     (anvil.extract-goal-rules KB GoalSym)
     GoalSym])

\\ General entry point: automatically plans a proof from any THORN KB, prunes dead branches,
\\ compiles minimal premise slices into a Tarver (datatype plan), statically type-checks it
\\ via Shen's (shen.typecheck ... plan), and certifies every slice in THORN20.
(define anvil.auto-plan-kb
  SplitDepth InitialHyps KB GoalSym ->
    (let Ctx (anvil.make-kb-context KB GoalSym)
         Res (anvil.plan-cases SplitDepth InitialHyps Ctx (anvil.plan.empty))
         RootId (hd Res)
         FinalState (hd (tl Res))
      (if (= RootId -1)
          (error "[ANVIL] Planner could not close all case splits within depth ~A" SplitDepth)
          (let Expls (reverse (nth 1 FinalState))
               Keep (anvil.reachable-ids [RootId] Expls [])
               Steps (anvil.build-minimal-steps Expls Keep Expls)
               RootFormula (anvil.expl-formula (anvil.lookup-expl RootId Expls))
               _ (output "[ANVIL] Explored ~A consequences; ~A needed for proof DAG.~%"
                         (- (nth 3 FinalState) 1) (length Keep))
            (plan.execute-tarver-plan KB RootFormula Steps)))))

\\ Backwards-compatible wrapper used by examples/auto-geo169.shen (now powered by
\\ the generalized KB planner + Tarver (datatype plan) typechecker + minimal slices!).
(define anvil.auto-prove-cases
  SplitDepth InitialHyps _ _ ->
    (anvil.auto-plan-kb SplitDepth InitialHyps (value plan.*kb*) goal))
