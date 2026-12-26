\\ tools/hol-kernel.shen
\\ LCF-style HOL Light kernel in pure Shen with conservative definitions,
\\ derived classical logic, strict Peano induction, e-graph proof replay,
\\ and THORN Horn-clause trace replay.

(set hol.*defs* [])
(set hol.*types* [])

(define hol.reset-kernel-state
  -> (do (set hol.*defs* [])
         (set hol.*types* [])
         ok))

\\ --- List Helpers ---

(define hol.assoc-pair
  _ [] -> []
  K [[K V] | _] -> [K V]
  K [_ | Xs] -> (hol.assoc-pair K Xs))

(define hol.some?
  _ [] -> false
  P [X | Xs] -> (if (P X) true (hol.some? P Xs)))

(define hol.filter-list
  _ [] -> []
  P [X | Xs] -> (if (P X) [X | (hol.filter-list P Xs)] (hol.filter-list P Xs)))

(define hol.foldl
  _ Acc [] -> Acc
  F Acc [X | Xs] -> (hol.foldl F (F Acc X) Xs))

(define hol.union-list
  [] Ys -> Ys
  [X | Xs] Ys -> (if (element? X Ys) (hol.union-list Xs Ys) [X | (hol.union-list Xs Ys)]))

(define hol.remove-item
  _ [] -> []
  X [X | Xs] -> (hol.remove-item X Xs)
  X [Y | Xs] -> [Y | (hol.remove-item X Xs)])

(define hol.subset?
  [] _ -> true
  [X | Xs] Ys -> (and (element? X Ys) (hol.subset? Xs Ys)))

\\ --- Types & Terms ---
\\ Types: bool | nat | int | rat | real | complex | [fun A B] | [tyvar Name]
\\ Terms: [var Name Ty] | [const Name Ty] | [app F X] | [abs Name Ty Body]

(define hol.ty-tyvars
  [tyvar N] -> [[tyvar N]]
  [fun A B] -> (hol.union-list (hol.ty-tyvars A) (hol.ty-tyvars B))
  _ -> [])

(define hol.term-tyvars
  [var _ Ty] -> (hol.ty-tyvars Ty)
  [const _ Ty] -> (hol.ty-tyvars Ty)
  [app F X] -> (hol.union-list (hol.term-tyvars F) (hol.term-tyvars X))
  [abs _ Ty B] -> (hol.union-list (hol.ty-tyvars Ty) (hol.term-tyvars B)))

(define hol.type-of
  [var _ Ty] -> Ty
  [const _ Ty] -> Ty
  [app F X] ->
    (let FT (hol.type-of F)
         XT (hol.type-of X)
      (cases (and (cons? FT) (= (hd FT) fun) (= (hd (tl FT)) XT))
             (hd (tl (tl FT)))
             true
             (error "hol.type-of: ill-typed application ~S to ~S" FT XT)))
  [abs _ Ty Body] -> [fun Ty (hol.type-of Body)]
  Tm -> (error "hol.type-of: invalid term ~S" Tm))

(define hol.mk-var N Ty -> [var N Ty])
(define hol.mk-const N Ty -> [const N Ty])
(define hol.mk-app
  F X -> (let Tm [app F X]
              _ (hol.type-of Tm)
           Tm))
(define hol.mk-abs N Ty B -> [abs N Ty B])

\\ --- Free Variables, Alpha Equivalence & Capture-Avoiding Substitution ---

(define hol.fvars
  [var N Ty] -> [[var N Ty]]
  [const _ _] -> []
  [app F X] -> (hol.union-list (hol.fvars F) (hol.fvars X))
  [abs N Ty B] -> (hol.remove-item [var N Ty] (hol.fvars B)))

(define hol.fresh-name
  N Avoid ->
    (let Cand (intern (cn (str N) "_p"))
      (if (hol.some? (/. V (= (hd (tl V)) Cand)) Avoid)
          (hol.fresh-name Cand Avoid)
          Cand)))

(define hol.subst-range-fvars
  [] -> []
  [[_ Tm] | Rest] -> (hol.union-list (hol.fvars Tm) (hol.subst-range-fvars Rest)))

(define hol.subst-term
  Sub [var N Ty] ->
    (let Hit (hol.assoc-pair [var N Ty] Sub)
      (if (empty? Hit) [var N Ty] (hd (tl Hit))))
  _ [const N Ty] -> [const N Ty]
  Sub [app F X] -> [app (hol.subst-term Sub F) (hol.subst-term Sub X)]
  Sub [abs N Ty B] ->
    (let Filtered (hol.filter-list (/. P (not (= (hd P) [var N Ty]))) Sub)
      (if (empty? Filtered)
          [abs N Ty B]
          (let FreeInRange (hol.subst-range-fvars Filtered)
            (if (element? [var N Ty] FreeInRange)
                (let N2 (hol.fresh-name N (hol.union-list FreeInRange (hol.fvars B)))
                     B2 (hol.subst-term [[[var N Ty] [var N2 Ty]]] B)
                  [abs N2 Ty (hol.subst-term Filtered B2)])
                [abs N Ty (hol.subst-term Filtered B)])))))

(define hol.subst-type
  Sub [tyvar N] ->
    (let Hit (hol.assoc-pair [tyvar N] Sub)
      (if (empty? Hit) [tyvar N] (hd (tl Hit))))
  Sub [fun A B] -> [fun (hol.subst-type Sub A) (hol.subst-type Sub B)]
  _ Ty -> Ty)

(define hol.subst-term-ty
  Sub [var N Ty] -> [var N (hol.subst-type Sub Ty)]
  Sub [const N Ty] -> [const N (hol.subst-type Sub Ty)]
  Sub [app F X] -> [app (hol.subst-term-ty Sub F) (hol.subst-term-ty Sub X)]
  Sub [abs N Ty B] ->
    (let NewTy (hol.subst-type Sub Ty)
         FreeB (hol.fvars B)
         Collides (hol.some? (/. V (and (not (= V [var N Ty]))
                                        (= (hd (tl V)) N)
                                        (= (hol.subst-type Sub (hd (tl (tl V)))) NewTy)))
                             FreeB)
      (if Collides
          (let N2 (hol.fresh-name N FreeB)
               B2 (hol.subst-term [[[var N Ty] [var N2 Ty]]] B)
            [abs N2 NewTy (hol.subst-term-ty Sub B2)])
          [abs N NewTy (hol.subst-term-ty Sub B)])))

(define hol.alpha-lookup
  [] V1 V2 -> (= V1 V2)
  [[B1 B2] | Rest] V1 V2 ->
    (cases (= V1 B1) (= V2 B2)
           (= V2 B2) false
           true (hol.alpha-lookup Rest V1 V2)))

(define hol.alpha-eq-env?
  Env [var N1 T1] [var N2 T2] ->
    (hol.alpha-lookup Env [var N1 T1] [var N2 T2])
  _ [const N1 T1] [const N2 T2] -> (and (= N1 N2) (= T1 T2))
  Env [app F1 X1] [app F2 X2] ->
    (and (hol.alpha-eq-env? Env F1 F2)
         (hol.alpha-eq-env? Env X1 X2))
  Env [abs N1 T1 B1] [abs N2 T2 B2] ->
    (and (= T1 T2)
         (hol.alpha-eq-env? [[[var N1 T1] [var N2 T2]] | Env] B1 B2))
  _ _ _ -> false)

(define hol.alpha-eq?
  T1 T2 -> (hol.alpha-eq-env? [] T1 T2))

\\ --- Equality & Implication Builders ---

(define hol.eq-const
  Ty -> [const = [fun Ty [fun Ty bool]]])

(define hol.mk-eq
  T1 T2 ->
    (let Ty (hol.type-of T1)
      (if (= Ty (hol.type-of T2))
          [app [app (hol.eq-const Ty) T1] T2]
          (error "hol.mk-eq: type mismatch"))))

(define hol.dest-eq
  [app [app [const = _] L] R] -> [L R]
  Tm -> (error "hol.dest-eq: not an equality: ~S" Tm))

(define hol.imp-tm
  -> [const ==> [fun bool [fun bool bool]]])

(define hol.mk-imp
  A B ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
        [app [app (hol.imp-tm) A] B]
        (error "hol.mk-imp: arguments must have type bool")))

\\ --- Theorem Accessors ---

(define hol.thm-hyps
  [thm H _] -> H)

(define hol.thm-concl
  [thm _ C] -> C)

(define hol.union-hyps
  [] Ys -> Ys
  [X | Xs] Ys ->
    (if (hol.some? (/. Y (hol.alpha-eq? X Y)) Ys)
        (hol.union-hyps Xs Ys)
        [X | (hol.union-hyps Xs Ys)]))

(define hol.remove-hyp
  _ [] -> []
  P [H | Hs] ->
    (if (hol.alpha-eq? P H)
        (hol.remove-hyp P Hs)
        [H | (hol.remove-hyp P Hs)]))

(define hol.check-subst
  [] -> ok
  [[[var _ Ty] Tm] | Rest] ->
    (if (= (hol.type-of Tm) Ty)
        (hol.check-subst Rest)
        (error "hol.r-inst: type mismatch in substitution for type ~S" Ty))
  [Bad | _] -> (error "hol.r-inst: invalid substitution entry ~S" Bad))

\\ --- The 10 HOL Light Primitive Inference Rules ---

\\ 1. REFL: |- t = t
(define hol.r-refl
  T -> [thm [] (hol.mk-eq T T)])

\\ 2. TRANS: A1 |- s = t, A2 |- t = u  ==>  A1 u A2 |- s = u
(define hol.r-trans
  [thm H1 C1] [thm H2 C2] ->
    (let LR1 (hol.dest-eq C1)
         LR2 (hol.dest-eq C2)
      (if (hol.alpha-eq? (hd (tl LR1)) (hd LR2))
          [thm (hol.union-hyps H1 H2) (hol.mk-eq (hd LR1) (hd (tl LR2)))]
          (error "hol.r-trans: middle terms not alpha-equivalent"))))

\\ 3. MK-COMB: A1 |- f = g, A2 |- x = y  ==>  A1 u A2 |- f x = g y
(define hol.r-mk-comb
  [thm H1 C1] [thm H2 C2] ->
    (let FG (hol.dest-eq C1)
         XY (hol.dest-eq C2)
         Lhs (hol.mk-app (hd FG) (hd XY))
         Rhs (hol.mk-app (hd (tl FG)) (hd (tl XY)))
      [thm (hol.union-hyps H1 H2) (hol.mk-eq Lhs Rhs)]))

\\ 4. ABS: A |- t1 = t2  ==>  A |- (\x. t1) = (\x. t2)  (x not free in A)
(define hol.r-abs
  [var N Ty] [thm H C] ->
    (if (hol.some? (/. A (element? [var N Ty] (hol.fvars A))) H)
        (error "hol.r-abs: variable free in assumptions")
        (let LR (hol.dest-eq C)
          [thm H (hol.mk-eq [abs N Ty (hd LR)] [abs N Ty (hd (tl LR))])])))

\\ 5. BETA: |- (\x. t) x = t
(define hol.r-beta
  [app [abs N Ty B] [var N Ty]] ->
    [thm [] (hol.mk-eq [app [abs N Ty B] [var N Ty]] B)]
  _ -> (error "hol.r-beta: expected (\\x. t) x"))

\\ 6. ASSUME: p |- p  (p : bool)
(define hol.r-assume
  P -> (if (= (hol.type-of P) bool)
           [thm [P] P]
           (error "hol.r-assume: not a boolean term")))

\\ 7. EQ-MP: A1 |- p = q, A2 |- p  ==>  A1 u A2 |- q
(define hol.r-eq-mp
  [thm H1 C1] [thm H2 C2] ->
    (let PQ (hol.dest-eq C1)
      (if (hol.alpha-eq? (hd PQ) C2)
          [thm (hol.union-hyps H1 H2) (hd (tl PQ))]
          (error "hol.r-eq-mp: left-hand side does not match"))))

\\ 8. DEDUCT-ANTISYM: A1 |- p, A2 |- q  ==>  (A1-{q}) u (A2-{p}) |- p = q
(define hol.r-deduct-antisym
  [thm H1 P] [thm H2 Q] ->
    [thm (hol.union-hyps (hol.remove-hyp Q H1) (hol.remove-hyp P H2))
         (hol.mk-eq P Q)])

\\ 9. INST: term substitution across hypotheses and conclusion
(define hol.r-inst
  Sub [thm H C] ->
    (let _ (hol.check-subst Sub)
      [thm (map (/. A (hol.subst-term Sub A)) H)
           (hol.subst-term Sub C)]))

(define hol.check-ty-subst
  [] -> ok
  [[[tyvar _] _] | Rest] -> (hol.check-ty-subst Rest)
  [Bad | _] -> (error "hol.r-inst-type: invalid type substitution entry ~S" Bad))

\\ 10. INST-TYPE: type-variable substitution across hypotheses and conclusion
(define hol.r-inst-type
  Sub [thm H C] ->
    (let _ (hol.check-ty-subst Sub)
      [thm (map (/. A (hol.subst-term-ty Sub A)) H)
           (hol.subst-term-ty Sub C)]))

\\ --- Conservative Definition Principles ---

(define hol.r-new-def
  Name Rhs ->
    (let Defs (value hol.*defs*)
      (cases (element? Name Defs)
               (error "hol.r-new-def: constant ~A already defined" Name)
             (not (empty? (hol.fvars Rhs)))
               (error "hol.r-new-def: RHS must be a closed term")
             (not (hol.subset? (hol.term-tyvars Rhs) (hol.ty-tyvars (hol.type-of Rhs))))
               (error "hol.r-new-def: RHS contains type variable not in result type")
             true
               (let Ty (hol.type-of Rhs)
                    C [const Name Ty]
                 (do (set hol.*defs* [Name | Defs])
                     [thm [] (hol.mk-eq C Rhs)])))))

(define hol.r-new-type-def
  TyName AbsName RepName InhabThm ->
    (let Types (value hol.*types*)
         Defs (value hol.*defs*)
      (cases (element? TyName Types)
               (error "hol.r-new-type-def: type ~A already defined" TyName)
             (element? AbsName Defs)
               (error "hol.r-new-type-def: constant ~A already defined" AbsName)
             (element? RepName Defs)
               (error "hol.r-new-type-def: constant ~A already defined" RepName)
             (= AbsName RepName)
               (error "hol.r-new-type-def: abs and rep names must be distinct")
             (not (empty? (hol.thm-hyps InhabThm)))
               (error "hol.r-new-type-def: non-emptiness theorem must have no hyps")
             (not (= (hol.type-of (hol.thm-concl InhabThm)) bool))
               (error "hol.r-new-type-def: conclusion must have type bool")
             true
               (let Concl (hol.thm-concl InhabThm)
                 (if (and (cons? Concl) (= (hd Concl) app))
                     (let P (hd (tl Concl))
                          Witness (hd (tl (tl Concl)))
                          RepTy (hol.type-of Witness)
                       (cases (not (empty? (hol.fvars P)))
                                (error "hol.r-new-type-def: predicate must be a closed term")
                              (not (hol.subset? (hol.term-tyvars P) (hol.ty-tyvars RepTy)))
                                (error "hol.r-new-type-def: predicate contains type variable not in representation type")
                              true
                                (let AbsConst [const AbsName [fun RepTy TyName]]
                                     RepConst [const RepName [fun TyName RepTy]]
                                     A (hol.mk-var a TyName)
                                     R (hol.mk-var r RepTy)
                                     AbsRep [thm [] (hol.mk-eq [app AbsConst [app RepConst A]] A)]
                                     RepAbs [thm [] (hol.mk-eq [app P R]
                                                               (hol.mk-eq [app RepConst [app AbsConst R]] R))]
                                  (do (set hol.*types* [TyName | Types])
                                      (set hol.*defs* [AbsName RepName | Defs])
                                      [AbsRep RepAbs]))))
                     (error "hol.r-new-type-def: expected conclusion of form (P witness)"))))))

\\ --- Derived Equality & Implication Rules ---

(define hol.hol-sym
  [thm H C] ->
    (let LR (hol.dest-eq C)
         S (hd LR)
         EqC (hol.eq-const (hol.type-of S))
         EqEq (hol.r-mk-comb (hol.r-refl EqC) [thm H C])
         Step (hol.r-mk-comb EqEq (hol.r-refl S))
      (hol.r-eq-mp Step (hol.r-refl S))))

(define hol.hol-cong ThmF ThmX -> (hol.r-mk-comb ThmF ThmX))
(define hol.hol-ap-term F Thm -> (hol.r-mk-comb (hol.r-refl F) Thm))
(define hol.hol-ap-term-2 F Thm1 Thm2 -> (hol.r-mk-comb (hol.r-mk-comb (hol.r-refl F) Thm1) Thm2))

(define hol.r-disch
  A [thm H C] ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of C) bool))
        [thm (hol.remove-hyp A H) (hol.mk-imp A C)]
        (error "hol.r-disch: non-boolean formula")))

(define hol.r-mp
  [thm H1 Imp] [thm H2 A] ->
    (if (and (cons? Imp)
             (= (hd Imp) app)
             (cons? (hd (tl Imp)))
             (= (hd (hd (tl Imp))) app)
             (= (hd (tl (hd (tl Imp)))) (hol.imp-tm)))
        (let Ant (hd (tl (tl (hd (tl Imp)))))
             Con (hd (tl (tl Imp)))
          (if (hol.alpha-eq? Ant A)
              [thm (hol.union-hyps H1 H2) Con]
              (error "hol.r-mp: antecedent does not match")))
        (error "hol.r-mp: first theorem is not an implication")))

\\ --- Classical Logic via r-new-def (zero extra axioms) ---

(define hol.def-true
  -> (let Id [abs p bool [var p bool]]
       (hol.r-new-def hol-true (hol.mk-eq Id Id))))

(define hol.prove-true
  TDef -> (let Id [abs p bool [var p bool]]
            (hol.r-eq-mp (hol.hol-sym TDef) (hol.r-refl Id))))

(define hol.def-and
  -> (let P [var p bool]
          Q [var q bool]
          F [var f [fun bool [fun bool bool]]]
          TC [const hol-true bool]
       (hol.r-new-def conj
         [abs p bool [abs q bool
           (hol.mk-eq [abs f [fun bool [fun bool bool]] [app [app F P] Q]]
                      [abs f [fun bool [fun bool bool]] [app [app F TC] TC]])]])))

(define hol.def-imp
  -> (let P [var p bool]
          Q [var q bool]
          AndC [const conj [fun bool [fun bool bool]]]
       (hol.r-new-def ==>
         [abs p bool [abs q bool
           (hol.mk-eq [app [app AndC P] Q] P)]])))

(define hol.def-forall
  -> (let ATy [tyvar tvar-a]
          P [var pv [fun ATy bool]]
          TC [const hol-true bool]
       (hol.r-new-def !
         [abs pv [fun ATy bool]
           (hol.mk-eq P [abs x ATy TC])])))

(define hol.def-false
  -> (let ForallBool [const ! [fun [fun bool bool] bool]]
       (hol.r-new-def hol-false [app ForallBool [abs p bool [var p bool]]])))

(define hol.def-not
  -> (let P [var p bool]
          ImpC [const ==> [fun bool [fun bool bool]]]
          FC [const hol-false bool]
       (hol.r-new-def ~
         [abs p bool [app [app ImpC P] FC]])))

\\ --- Natural Numbers, Strict Peano Induction & Arithmetic Lemmas ---

(define hol.zero-tm -> [const 0 nat])
(define hol.suc-tm -> [const suc [fun nat nat]])
(define hol.add-tm -> [const + [fun nat [fun nat nat]]])
(define hol.mul-tm -> [const * [fun nat [fun nat nat]]])

(define hol.mk-suc N -> [app (hol.suc-tm) N])
(define hol.mk-add A B -> [app [app (hol.add-tm) A] B])
(define hol.mk-mul A B -> [app [app (hol.mul-tm) A] B])

(define hol.ax-add-zero
  N -> [thm [] (hol.mk-eq (hol.mk-add (hol.zero-tm) N) N)])

(define hol.ax-add-suc
  M N -> [thm [] (hol.mk-eq (hol.mk-add (hol.mk-suc M) N) (hol.mk-suc (hol.mk-add M N)))])

(define hol.ax-mul-zero
  N -> [thm [] (hol.mk-eq (hol.mk-mul (hol.zero-tm) N) (hol.zero-tm))])

(define hol.ax-mul-suc
  M N -> [thm [] (hol.mk-eq (hol.mk-mul (hol.mk-suc M) N) (hol.mk-add N (hol.mk-mul M N)))])

(define hol.r-induct-nat
  Var BaseThm StepThm Target ->
    (let V (hol.mk-var Var nat)
         Z (hol.zero-tm)
         SV (hol.mk-suc V)
         BaseHyps (hol.thm-hyps BaseThm)
         StepHyps (hol.thm-hyps StepThm)
         _ (if (not (= (hol.type-of Target) nat))
               (error "hol.r-induct-nat: target must have type nat")
               ok)
         _ (if (not (empty? BaseHyps))
               (error "hol.r-induct-nat: base theorem must have no hypotheses")
               ok)
         _ (if (not (= (length StepHyps) 1))
               (error "hol.r-induct-nat: step theorem must have exactly one hypothesis P(n)")
               ok)
         PN (hd StepHyps)
         P0 (hol.subst-term [[V Z]] PN)
         PS (hol.subst-term [[V SV]] PN)
      (cases (not (hol.alpha-eq? (hol.thm-concl BaseThm) P0))
               (error "hol.r-induct-nat: base conclusion does not match P(0)")
             (not (hol.alpha-eq? (hol.thm-concl StepThm) PS))
               (error "hol.r-induct-nat: step conclusion does not match P(S n)")
             true
               [thm [] (hol.subst-term [[V Target]] PN)])))

(define hol.prove-add-right-zero
  Target ->
    (let VName (hol.fresh-name ind-n (hol.fvars Target))
         N (hol.mk-var VName nat)
         Z (hol.zero-tm)
         Base (hol.ax-add-zero Z)
         IH (hol.r-assume (hol.mk-eq (hol.mk-add N Z) N))
         S1 (hol.ax-add-suc N Z)
         S2 (hol.hol-ap-term (hol.suc-tm) IH)
         Step (hol.r-trans S1 S2)
      (hol.r-induct-nat VName Base Step Target)))

(define hol.prove-add-right-suc
  M N ->
    (let VName (hol.fresh-name ind-k (hol.union-list (hol.fvars M) (hol.fvars N)))
         K (hol.mk-var VName nat)
         B1 (hol.ax-add-zero (hol.mk-suc N))
         B2 (hol.hol-sym (hol.hol-ap-term (hol.suc-tm) (hol.ax-add-zero N)))
         Base (hol.r-trans B1 B2)
         IH (hol.r-assume (hol.mk-eq (hol.mk-add K (hol.mk-suc N)) (hol.mk-suc (hol.mk-add K N))))
         S1 (hol.ax-add-suc K (hol.mk-suc N))
         S2 (hol.hol-ap-term (hol.suc-tm) IH)
         S3 (hol.hol-sym (hol.hol-ap-term (hol.suc-tm) (hol.ax-add-suc K N)))
         Step (hol.r-trans (hol.r-trans S1 S2) S3)
      (hol.r-induct-nat VName Base Step M)))

(define hol.prove-add-comm
  M N ->
    (let VName (hol.fresh-name ind-m (hol.union-list (hol.fvars M) (hol.fvars N)))
         K (hol.mk-var VName nat)
         Base (hol.r-trans (hol.ax-add-zero N) (hol.hol-sym (hol.prove-add-right-zero N)))
         IH (hol.r-assume (hol.mk-eq (hol.mk-add K N) (hol.mk-add N K)))
         S1 (hol.ax-add-suc K N)
         S2 (hol.hol-ap-term (hol.suc-tm) IH)
         S3 (hol.hol-sym (hol.prove-add-right-suc N K))
         Step (hol.r-trans (hol.r-trans S1 S2) S3)
      (hol.r-induct-nat VName Base Step M)))

(define hol.prove-mul-right-zero
  M ->
    (let VName (hol.fresh-name ind-q (hol.fvars M))
         K (hol.mk-var VName nat)
         Z (hol.zero-tm)
         Base (hol.ax-mul-zero Z)
         IH (hol.r-assume (hol.mk-eq (hol.mk-mul K Z) Z))
         S1 (hol.ax-mul-suc K Z)
         S2 (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl Z) IH)
         S3 (hol.ax-add-zero Z)
         Step (hol.r-trans (hol.r-trans S1 S2) S3)
      (hol.r-induct-nat VName Base Step M)))

\\ --- E-Graph & THORN Proof-Certificate Replayers ---

(define hol.replay-step
  [refl Tm] -> (hol.r-refl Tm)
  [rule Thm fwd Sub] -> (hol.r-inst Sub Thm)
  [rule Thm rev Sub] -> (hol.hol-sym (hol.r-inst Sub Thm))
  [cong StepF StepX] -> (hol.r-mk-comb (hol.replay-step-or-chain StepF)
                                       (hol.replay-step-or-chain StepX)))

(define hol.replay-step-or-chain
  [H | T] -> (hol.replay-chain [H | T]) where (cons? H)
  Step -> (hol.replay-step Step))

(define hol.replay-chain
  [] -> (error "hol.replay-chain: empty certificate")
  [S] -> (hol.replay-step S)
  [S | Rest] -> (hol.r-trans (hol.replay-step S) (hol.replay-chain Rest)))

(define hol.env-get
  Id Env ->
    (let Hit (hol.assoc-pair Id Env)
      (if (empty? Hit)
          (error "hol.replay-horn: unknown step id ~A" Id)
          (hd (tl Hit)))))

(define hol.replay-horn-step
  Env [fact Id Thm] -> [[Id Thm] | Env]
  Env [assume Id Tm] -> [[Id (hol.r-assume Tm)] | Env]
  Env [inst Id RefId Sub] -> [[Id (hol.r-inst Sub (hol.env-get RefId Env))] | Env]
  Env [mp Id ImpId AntId] -> [[Id (hol.r-mp (hol.env-get ImpId Env) (hol.env-get AntId Env))] | Env]
  Env [eq-mp Id EqId LhsId] -> [[Id (hol.r-eq-mp (hol.env-get EqId Env) (hol.env-get LhsId Env))] | Env]
  Env [rewrite Id EqId Dir Sub] ->
    (let Base (hol.r-inst Sub (hol.env-get EqId Env))
         Res (if (= Dir fwd) Base (hol.hol-sym Base))
      [[Id Res] | Env])
  Env [trans Id LeftId RightId] ->
    [[Id (hol.r-trans (hol.env-get LeftId Env) (hol.env-get RightId Env))] | Env]
  Env [disch Id HypTm BodyId] ->
    [[Id (hol.r-disch HypTm (hol.env-get BodyId Env))] | Env])

(define hol.replay-horn-proof
  Steps ->
    (let FinalEnv (hol.foldl (fn hol.replay-horn-step) [] Steps)
      (if (empty? FinalEnv)
          (error "hol.replay-horn-proof: empty trace")
          (hd (tl (hd FinalEnv))))))
