\\ tools/hol-inductive.shen
\\ Inductively defined relations.
\\
\\ (hol.inductive Params Relations Rules) defines the smallest relations closed
\\ under the rules. Params are [Name Type] variables that stay fixed.
\\ Relations are [Name Type]. A rule is a formula A ==> ... ==> Rel x y whose
\\ variables are general. Premises may use the relations under and, ! and the
\\ right of ==>.
\\
\\   (hol.inductive [] [[even [nat -> bool]]]
\\                     [[even 0] [==> [even n] [even [suc [suc n]]]]])
\\
\\ It saves these theorems, named after the first relation:
\\   even.rules    the rules, as a conjunction
\\   even.induct   the relation implies anything closed under the rules
\\   even.strong   the same, where the premises also give the relation itself
\\   even.cases    how a fact can have come about

(define hol.inductive
  Params Rels Rules ->
    (let PVs (map (/. P [var (hd P) (hol.ty (hd (tl P)))]) Params)
         Names (map (fn hd) Rels)
         Written (map (/. R [var (hd R) (hol.ty (hd (tl R)))]) Rels)
         \\ In the theorems the variable for a relation has a mark after its name.
         RVs (map (/. V [var (concat (hd (tl V)) ') (hd (tl (tl V)))]) Written)
         Fms (map (/. R (hol.subst-term (hol.pairs Written RVs)
                          (hol.close-rule (append PVs Written) (hol.fm-in (append PVs Written) R))))
                  Rules)
         Closure (hol.conj-list Fms)
         Defs (hol.map2 (/. N V (hol.def-relation N PVs RVs Closure V)) Names RVs)
         Cs (hol.map2 (/. N V (hol.app-list [const N (hol.fun-list (map (/. P (hd (tl (tl P)))) PVs)
                                                                      (hd (tl (tl V))))] PVs)) Names RVs)
         ToC (hol.pairs RVs Cs)
         Inds (hol.map2 (/. V Def (hol.relation-implies PVs RVs Closure V Def)) RVs Defs)
         Name (hd Names)
         RuleThs (hol.map2 (/. Fm K (hol.prove-rule PVs RVs Closure ToC Inds Defs Fm K))
                           Fms (hol.upto 0 (length Fms)))
         Induct (hol.r-disch Closure (hol.conj-thms Inds))
         Strong (hol.strong-induct RVs Cs ToC Fms RuleThs Induct)
         Cases (hol.inversion RVs Cs ToC Fms Strong)
         Gen (/. Th (hol.gen PVs Th))
      (do (hol.save (concat Name .rules) (Gen (hol.conj-thms RuleThs)))
          (hol.save (concat Name .induct) (Gen (hol.gen RVs Induct)))
          (hol.save (concat Name .strong) (Gen (hol.gen RVs Strong)))
          (hol.save (concat Name .cases) (Gen Cases))
          Name)))

(define hol.pairs
  [] _ -> []
  [X | Xs] [Y | Ys] -> [[X Y] | (hol.pairs Xs Ys)])

(define hol.map2
  _ [] _ -> []
  F [X | Xs] [Y | Ys] -> [(F X Y) | (hol.map2 F Xs Ys)])

(define hol.upto
  N N -> []
  K N -> [K | (hol.upto (+ K 1) N)])

(define hol.close-rule
  Fixed Fm -> (hol.forall-list (hol.difference (reverse (hol.free-in-order [] Fm [])) Fixed) Fm))

\\ Free variables, the last to appear first.
(define hol.free-in-order
  Bound [var N Ty] Acc -> (if (or (element? [var N Ty] Bound) (element? [var N Ty] Acc))
                              Acc
                              [[var N Ty] | Acc])
  Bound [app F X] Acc -> (hol.free-in-order Bound X (hol.free-in-order Bound F Acc))
  Bound [abs N Ty B] Acc -> (hol.free-in-order [[var N Ty] | Bound] B Acc)
  _ _ Acc -> Acc)

(define hol.difference
  [] _ -> []
  [X | Xs] Ys -> (if (element? X Ys) (hol.difference Xs Ys) [X | (hol.difference Xs Ys)]))

(define hol.arg-types
  [fun A B] -> [A | (hol.arg-types B)]
  _ -> [])

\\ Variables x1 ... xn of the given types, apart from Avoid.
(define hol.arg-vars
  Base Avoid Tys -> (hol.arg-vars-h Base Avoid 1 Tys))

(define hol.arg-vars-h
  _ _ _ [] -> []
  Base Avoid K [Ty | Tys] ->
    (let V (hol.variant Avoid [var (concat Base K) Ty])
      [V | (hol.arg-vars-h Base [V | Avoid] (+ K 1) Tys)]))

(define hol.relation-args
  Closure [var _ Ty] -> (hol.arg-vars z (hol.fvars Closure) (hol.arg-types Ty)))

(define hol.def-relation
  Name PVs RVs Closure V ->
    (let Xs (hol.relation-args Closure V)
         Body (hol.forall-list RVs (hol.mk-imp Closure (hol.app-list V Xs)))
      (hol.def Name (hol.abs-list (append PVs Xs) Body))))

\\ |- f x y = body, from |- f = \x y. body
(define hol.unfold
  [] Def -> Def
  [X | Xs] Def -> (let S (hol.hol-ap-thm Def X)
                    (hol.unfold Xs (hol.r-trans S (hol.hol-beta-conv (hol.rhs S))))))

\\ Closure |- !xs. C xs ==> V xs
(define hol.relation-implies
  PVs RVs Closure V Def ->
    (let Xs (hol.relation-args Closure V)
         Eq (hol.unfold (append PVs Xs) Def)
         All (hol.r-eq-mp Eq (hol.r-assume (hol.lhs Eq)))
      (hol.gen Xs (hol.r-disch (hol.lhs Eq)
                    (hol.r-mp (hol.spec RVs All) (hol.r-assume Closure))))))

\\ Take the quantifiers and premises off a rule: [Vars Premises Conclusion].
(define hol.open-rule
  [app [const ! _] [abs N Ty B]] -> (let R (hol.open-rule B)
                                      [[[var N Ty] | (hd R)] | (tl R)])
  [app [app [const ==> _] A] B] -> (let R (hol.open-rule B)
                                     [[] [A | (hd (tl R))] (hd (tl (tl R)))])
  C -> [[] [] C])

\\ From a theorem that the premise Fm holds of the relations substituted by Sub,
\\ to one that it holds of others, where Leaf does the step at each relation.
\\ Fm is the premise in terms of the relation variables.
(define hol.monotone
  RVs Sub Leaf Fm Th -> Th  where (not (hol.mentions? RVs Fm))
  RVs Sub Leaf [app [const ! _] [abs N Ty B]] Th ->
    (let V (hol.variant (append (hol.fvars-list (hol.thm-hyps Th)) (hol.fvars (hol.thm-concl Th)))
                        [var N Ty])
         B1 (hol.subst-term [[[var N Ty] V]] B)
      (hol.forall-intro V (hol.monotone RVs Sub Leaf B1 (hol.forall-elim V Th))))
  RVs Sub Leaf [app [app [const conj _] A] B] Th ->
    (hol.conj-intro (hol.monotone RVs Sub Leaf A (hol.conj-eliml Th))
                    (hol.monotone RVs Sub Leaf B (hol.conj-elimr Th)))
  RVs Sub Leaf [app [app [const ==> _] A] B] Th ->
    (if (hol.mentions? RVs A)
        (error "hol.inductive: a relation may not appear on the left of ==>")
        (hol.r-disch A (hol.monotone RVs Sub Leaf B (hol.r-mp Th (hol.r-assume A)))))
  RVs Sub Leaf Fm Th ->
    (if (element? (hol.head Fm) RVs)
        (Leaf (hol.head Fm) (hol.args Fm) Th)
        (error "hol.inductive: cannot use a relation inside ~A" (hol.show Fm))))

(define hol.nth-of
  V [[V X] | _] -> X
  V [_ | R] -> (hol.nth-of V R))

(define hol.nth
  0 [X | _] -> X
  K [_ | Xs] -> (hol.nth (- K 1) Xs))

(define hol.conjunct-at
  0 1 Th -> Th
  0 _ Th -> (hol.conj-eliml Th)
  K N Th -> (hol.conjunct-at (- K 1) (- N 1) (hol.conj-elimr Th)))

\\ |- the rule, of the defined relations
(define hol.prove-rule
  PVs RVs Closure ToC Inds Defs Fm K ->
    (let R (hol.open-rule Fm)
         Vs (hd R)
         Prems (hd (tl R))
         C (hd (tl (tl R)))
         Leaves (hol.pairs RVs Inds)
         Leaf (/. V Args Th (hol.r-mp (hol.spec Args (hol.nth-of V Leaves)) Th))
         PremCs (map (/. P (hol.subst-term ToC P)) Prems)
         Given (hol.map2 (/. P PC (hol.monotone RVs ToC Leaf P (hol.r-assume PC))) Prems PremCs)
         Rule (hol.conjunct-at K (length (hol.conj-parts-all Closure)) (hol.r-assume Closure))
         Holds (hol.foldl (/. T P (hol.r-mp T P)) (hol.spec Vs Rule) Given)
         All (hol.gen RVs (hol.r-disch Closure Holds))
         Def (hol.nth-of (hol.head C) (hol.pairs RVs Defs))
         Eq (hol.unfold (append PVs (hol.args C)) Def)
      (hol.gen Vs (hol.disch-list PremCs (hol.r-eq-mp (hol.hol-sym Eq) All)))))

(define hol.conj-parts-all
  [app [app [const conj _] A] B] -> [A | (hol.conj-parts-all B)]
  A -> [A])

(define hol.disch-list
  [] Th -> Th
  [A | As] Th -> (hol.r-disch A (hol.disch-list As Th)))

\\ |- \xs. body applied to args, from |- body at args
(define hol.un-beta
  Tm Th -> (let C (hol.simp-conv [[] [] -1] Tm)
             (if (= C same) Th (hol.r-eq-mp (hol.hol-sym C) Th))))

\\ A premise in which every use of a relation V a becomes C a and V a.
(define hol.both
  RVs ToC Fm -> (let R (hol.head Fm)
                  (if (element? R RVs)
                      (hol.mk-and (hol.subst-term ToC Fm) Fm)
                      (hol.both-h RVs ToC Fm))))

(define hol.both-h
  RVs ToC [app F X] -> [app (hol.both RVs ToC F) (hol.both RVs ToC X)]
  RVs ToC [abs N Ty B] -> [abs N Ty (hol.both RVs ToC B)]
  _ _ Tm -> Tm)

(define hol.strong-rule
  RVs ToC Fm -> (let R (hol.open-rule Fm)
                  (hol.forall-list (hd R)
                    (hol.imp-list (map (/. P (hol.both RVs ToC P)) (hd (tl R)))
                                  (hd (tl (tl R)))))))

(define hol.strong-induct
  RVs Cs ToC Fms RuleThs Induct ->
    (let Strongs (map (/. F (hol.strong-rule RVs ToC F)) Fms)
         StrongC (hol.conj-list Strongs)
         Xss (map (/. V (hol.arg-vars z (hol.fvars StrongC) (hol.arg-types (hd (tl (tl V)))))) RVs)
         Sub (hol.pairs RVs
               (hol.map3 (/. V C Xs (hol.abs-list Xs (hol.mk-and (hol.app-list C Xs) (hol.app-list V Xs))))
                         RVs Cs Xss))
         Inst (hol.beta-thm (hol.r-inst Sub Induct))
         Left (/. V Args Th (hol.conj-eliml Th))
         StrongAs (hol.conjuncts-n (length Fms) (hol.r-assume StrongC))
         Steps (hol.map3 (/. Fm RuleTh StrongTh
                           (let R (hol.open-rule Fm)
                                Prems (hd (tl R))
                                Boths (map (/. P (hol.both RVs ToC P)) Prems)
                                AsB (map (/. B (hol.r-assume B)) Boths)
                                Cth (hol.foldl (/. T P (hol.r-mp T P)) (hol.spec (hd R) RuleTh)
                                      (hol.map2 (/. P A (hol.monotone RVs ToC Left P A)) Prems AsB))
                                Vth (hol.foldl (/. T P (hol.r-mp T P)) (hol.spec (hd R) StrongTh) AsB)
                             (hol.gen (hd R) (hol.disch-list Boths (hol.conj-intro Cth Vth)))))
                         Fms RuleThs StrongAs)
         Res (hol.conjuncts-n (length RVs) (hol.r-mp Inst (hol.conj-thms Steps)))
         Outs (hol.map3 (/. Th C Xs
                          (let Cx (hol.app-list C Xs)
                            (hol.gen Xs (hol.r-disch Cx
                              (hol.conj-elimr (hol.r-mp (hol.spec Xs Th) (hol.r-assume Cx)))))))
                        Res Cs Xss)
      (hol.r-disch StrongC (hol.conj-thms Outs))))

(define hol.map3
  _ [] _ _ -> []
  F [X | Xs] [Y | Ys] [Z | Zs] -> [(F X Y Z) | (hol.map3 F Xs Ys Zs)])

(define hol.conjuncts-n
  1 Th -> [Th]
  N Th -> [(hol.conj-eliml Th) | (hol.conjuncts-n (- N 1) (hol.conj-elimr Th))])

(define hol.exists-list
  [] B -> B
  [[var N Ty] | Vs] B -> (hol.mk-exists N Ty (hol.exists-list Vs B)))

\\ |- ?vs. B, from |- B, each variable its own witness
(define hol.exists-self
  [] Th -> Th
  [V | Vs] Th -> (let Inner (hol.exists-self Vs Th)
                   (hol.exists-intro (hol.exists-list [V] (hol.thm-concl Inner)) V Inner)))

(define hol.disj-list
  [A] -> A
  [A | As] -> (hol.mk-or A (hol.disj-list As)))

\\ |- the disjunction of Fms, from a theorem of the one at K
(define hol.disj-at
  0 [_] Th -> Th
  0 [_ | Fms] Th -> (hol.or-introl Th (hol.disj-list Fms))
  K [Fm | Fms] Th -> (hol.or-intror Fm (hol.disj-at (- K 1) Fms Th)))

(define hol.inversion
  RVs Cs ToC Fms Strong ->
    (let Xss (map (/. V (hol.arg-vars z (hol.fvars-list Fms) (hol.arg-types (hd (tl (tl V)))))) RVs)
         Opened (map (fn hol.open-rule) Fms)
         Ways (hol.map2 (/. V Xs (hol.ways ToC V Xs Opened)) RVs Xss)
         Targets (map (fn hol.disj-or-false) Ways)
         Sub (hol.pairs RVs (hol.map2 (fn hol.abs-list) Xss Targets))
         Inst (hol.beta-only Sub RVs Strong)
         Goals (hol.take-conj (length Fms) (hd (hol.dest-imp (hol.thm-concl Inst))))
         Left (/. V Args Th (hol.conj-eliml Th))
         Steps (hol.map2 (/. G K (hol.inversion-step RVs ToC Left Sub Ways Opened K G))
                         Goals (hol.upto 0 (length Fms)))
      (hol.r-mp Inst (hol.conj-thms Steps))))

(define hol.take-conj
  1 A -> [A]
  N [app [app [const conj _] A] B] -> [A | (hol.take-conj (- N 1) B)])

(define hol.beta-only
  Sub _ Th -> (hol.beta-thm (hol.r-inst Sub Th)))

(define hol.disj-or-false
  [] -> (hol.false-tm)
  Fms -> (hol.disj-list Fms))

\\ For each rule that concludes V, the formula that it was the last one used.
(define hol.ways
  _ _ _ [] -> []
  ToC V Xs [[Vs Prems C] | Rs] ->
    (if (= (hol.head C) V)
        [(hol.exists-list Vs
           (hol.conj-list (append (hol.map2 (/. X A (hol.mk-eq X A)) Xs (hol.args C))
                                  (map (/. P (hol.subst-term ToC P)) Prems))))
         | (hol.ways ToC V Xs Rs)]
        (hol.ways ToC V Xs Rs)))

(define hol.inversion-step
  RVs ToC Left Sub Ways Opened K Goal ->
    (let G (hol.open-rule Goal)
         R (hol.nth K Opened)
         Vs (hd R)
         Prems (hd (tl R))
         C (hd (tl (tl R)))
         N (length Prems)
         \\ The goal's premises are this rule's, with each relation made strong.
         Inst (hol.goal-premises N Vs Goal)
         Given (hol.map2 (/. P A (hol.monotone RVs ToC Left P (hol.r-assume A))) Prems Inst)
         Refls (map (/. A (hol.r-refl A)) (hol.args C))
         All (append Refls Given)
         Body (if (empty? All) (hol.logic-truth) (hol.conj-thms All))
         Mine (hol.nth-of (hol.head C) (hol.pairs RVs Ways))
         At (hol.rank-among (hol.head C) K Opened)
         Xs (hol.way-vars (hol.nth-of (hol.head C) Sub))
         Fms (map (/. W (hol.subst-term (hol.pairs Xs (hol.args C)) W)) Mine)
         Th (hol.disj-at At Fms (hol.exists-as (hol.nth At Fms) Vs Body))
      (hol.gen Vs (hol.disch-list Inst Th))))

(define hol.way-vars
  [abs N Ty B] -> [[var N Ty] | (hol.way-vars B)]
  _ -> [])

(define hol.goal-premises
  N [[var M Ty] | Vs] [app [const ! T] [abs X Ty B]] ->
    (hol.goal-premises N Vs (hol.subst-term [[[var X Ty] [var M Ty]]] B))
  0 [] _ -> []
  N [] [app [app [const ==> _] A] B] -> [A | (hol.goal-premises (- N 1) [] B)])

\\ |- Ex, where Ex is ?ys. B and the theorem is B at ys := ws
(define hol.exists-as
  _ [] Th -> Th
  Ex [W | Ws] Th ->
    (let Abs (hd (tl (hol.dest-forall (hol.dest-not Ex))))
         B (hol.subst-term [[[var (hd (tl Abs)) (hd (tl (tl Abs)))] W]]
                           (hol.dest-not (hd (tl (tl (tl Abs))))))
      (hol.exists-intro Ex W (hol.exists-as B Ws Th))))

\\ How many earlier rules conclude the same relation.
(define hol.rank-among
  _ 0 _ -> 0
  V K [[_ _ C] | Rs] -> (+ (if (= (hol.head C) V) 1 0) (hol.rank-among V (- K 1) Rs)))
