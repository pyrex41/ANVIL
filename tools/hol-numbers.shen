\\ tools/hol-numbers.shen
\\ Number tower (int, rat, real via Cauchy sequences, complex) and analysis
\\ layer (limits, partial sums, Dirichlet series for zeta, RH statement)
\\ built on top of the sealed hol.* kernel.
\\
\\ int, rat, and complex are defined conservatively using hol.r-new-type-def
\\ (over Church pairs) and hol.r-new-def with zero axioms.
\\ The remaining genuinely axiomatic real-Cauchy and zeta-Dirichlet equations
\\ are introduced explicitly via hol.r-new-axiom (tracked in hol.axioms).

(set hol-num.*defs* [])

(define hol-num.cache-put
  Key Val -> (set hol-num.*defs* [[Key Val] | (value hol-num.*defs*)]))

(define hol-num.cache-get
  Key -> (let Hit (hol.assoc-pair Key (value hol-num.*defs*))
           (if (empty? Hit) [] (hd (tl Hit)))))

\\ --- Generic Church Pair Helpers & Beta Application Helpers ---

(define hol-num.pair-ty
  T -> [fun [fun T [fun T T]] T])

(define hol-num.pair-sel-ty
  T -> [fun T [fun T T]])

(define hol-num.mk-pair
  T A B ->
    (let PF (hol.fresh-name pf (hol.union-list (hol.fvars A) (hol.fvars B)))
         STy (hol-num.pair-sel-ty T)
      [abs PF STy [app [app [var PF STy] A] B]]))

(define hol-num.mk-pair-fst
  T P -> [app P [abs px T [abs py T [var px T]]]])

(define hol-num.mk-pair-snd
  T P -> [app P [abs px T [abs py T [var py T]]]])

(define hol-num.beta-apply-1
  DefThm Arg ->
    (let S1 (hol.hol-ap-thm DefThm Arg)
         B1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1)))))
      (hol.r-trans S1 B1)))

(define hol-num.beta-apply-2
  DefThm Arg1 Arg2 ->
    (let S1 (hol-num.beta-apply-1 DefThm Arg1)
      (hol-num.beta-apply-1 S1 Arg2)))

(define hol-num.prove-fst-pair
  T A B ->
    (let Pair (hol-num.mk-pair T A B)
         Fst (hol-num.mk-pair-fst T Pair)
         B1 (hol.hol-beta-conv Fst)
         Rhs1 (hd (tl (hol.dest-eq (hol.thm-concl B1))))
         SelA (hd (tl Rhs1))
         B2 (hol.hol-beta-conv SelA)
         B2App (hol.hol-ap-thm B2 B)
         B3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl B2App)))))
      (hol.r-trans B1 (hol.r-trans B2App B3))))

(define hol-num.prove-snd-pair
  T A B ->
    (let Pair (hol-num.mk-pair T A B)
         Snd (hol-num.mk-pair-snd T Pair)
         B1 (hol.hol-beta-conv Snd)
         Rhs1 (hd (tl (hol.dest-eq (hol.thm-concl B1))))
         SelA (hd (tl Rhs1))
         B2 (hol.hol-beta-conv SelA)
         B2App (hol.hol-ap-thm B2 B)
         B3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl B2App)))))
      (hol.r-trans B1 (hol.r-trans B2App B3))))

\\ Define TyName conservatively as the total subtype of Church pairs of BaseTy
(define hol-num.def-pair-type
  TyName AbsName RepName BaseTy WitnessElem ->
    (let _ (hol.init-logic)
         RepTy (hol-num.pair-ty BaseTy)
         Pred [abs r RepTy (hol.true-tm)]
         Witness (hol-num.mk-pair BaseTy WitnessElem WitnessElem)
         Inhab (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred Witness]))
                            (hol.logic-truth))
         PairThms (hol.r-new-type-def TyName AbsName RepName Inhab)
         AbsRep (hd PairThms)
         RepAbsRaw (hd (tl PairThms))
         RVar (hol.mk-var r RepTy)
         BetaPred (hol.hol-beta-conv [app Pred RVar])
         RepAbs (hol.r-eq-mp (hol.r-trans (hol.hol-sym BetaPred) RepAbsRaw)
                             (hol.logic-truth))
      [AbsRep RepAbs]))

(define hol-num.prove-rep-mk
  BaseTy MkDef RepAbs RepConst A B ->
    (let MkEq (hol-num.beta-apply-2 MkDef A B)
         Step1 (hol.hol-ap-term RepConst MkEq)
         Pair (hol-num.mk-pair BaseTy A B)
         RepTy (hol-num.pair-ty BaseTy)
         Step2 (hol.r-inst [[[var r RepTy] Pair]] RepAbs)
      (hol.r-trans Step1 Step2)))

(define hol-num.prove-fst-rep-mk
  BaseTy MkDef RepAbs RepConst A B ->
    (let RepMk (hol-num.prove-rep-mk BaseTy MkDef RepAbs RepConst A B)
         Sel [abs px BaseTy [abs py BaseTy [var px BaseTy]]]
         Step1 (hol.hol-ap-thm RepMk Sel)
         Step2 (hol-num.prove-fst-pair BaseTy A B)
      (hol.r-trans Step1 Step2)))

(define hol-num.prove-snd-rep-mk
  BaseTy MkDef RepAbs RepConst A B ->
    (let RepMk (hol-num.prove-rep-mk BaseTy MkDef RepAbs RepConst A B)
         Sel [abs px BaseTy [abs py BaseTy [var py BaseTy]]]
         Step1 (hol.hol-ap-thm RepMk Sel)
         Step2 (hol-num.prove-snd-pair BaseTy A B)
      (hol.r-trans Step1 Step2)))

\\ --- Integers (int) conservatively defined as Pairs of nat ---

(define hol-num.int-rep-ty -> (hol-num.pair-ty nat))
(define hol-num.abs-int-tm -> [const abs-int [fun (hol-num.int-rep-ty) int]])
(define hol-num.rep-int-tm -> [const rep-int [fun int (hol-num.int-rep-ty)]])

(define hol-num.mk-int-tm -> [const mk-int [fun nat [fun nat int]]])
(define hol-num.mk-int A B -> [app [app (hol-num.mk-int-tm) A] B])

(define hol-num.int-add-tm -> [const int+ [fun int [fun int int]]])
(define hol-num.int-neg-tm -> [const int-neg [fun int int]])
(define hol-num.int-mul-tm -> [const int* [fun int [fun int int]]])
(define hol-num.int-eq-tm  -> [const int= [fun int [fun int bool]]])

(define hol-num.mk-int-add X Y -> [app [app (hol-num.int-add-tm) X] Y])
(define hol-num.mk-int-neg X   -> [app (hol-num.int-neg-tm) X])
(define hol-num.mk-int-mul X Y -> [app [app (hol-num.int-mul-tm) X] Y])
(define hol-num.mk-int-eq  X Y -> [app [app (hol-num.int-eq-tm) X] Y])

(define hol-num.nat-to-int N -> (hol-num.mk-int N (hol.zero-tm)))

(define hol-num.ensure-int
  -> (if (element? int (hol.defined-types))
         ok
         (let PairThms (hol-num.def-pair-type int abs-int rep-int nat (hol.zero-tm))
              AbsRep (hd PairThms)
              RepAbs (hd (tl PairThms))
              A (hol.mk-var a nat)
              B (hol.mk-var b nat)
              X (hol.mk-var x int)
              Y (hol.mk-var y int)
              RX [app (hol-num.rep-int-tm) X]
              RY [app (hol-num.rep-int-tm) Y]
              FX (hol-num.mk-pair-fst nat RX)
              SX (hol-num.mk-pair-snd nat RX)
              FY (hol-num.mk-pair-fst nat RY)
              SY (hol-num.mk-pair-snd nat RY)
              MkDef (hol.r-new-def mk-int
                      [abs a nat [abs b nat
                        [app (hol-num.abs-int-tm) (hol-num.mk-pair nat A B)]]])
              EqDef (hol.r-new-def int=
                      [abs x int [abs y int
                        (hol.mk-eq (hol.mk-add FX SY) (hol.mk-add FY SX))]])
              AddDef (hol.r-new-def int+
                       [abs x int [abs y int
                         (hol-num.mk-int (hol.mk-add FX FY) (hol.mk-add SX SY))]])
              NegDef (hol.r-new-def int-neg
                       [abs x int
                         (hol-num.mk-int SX FX)])
              MulDef (hol.r-new-def int*
                       [abs x int [abs y int
                         (hol-num.mk-int
                           (hol.mk-add (hol.mk-mul FX FY) (hol.mk-mul SX SY))
                           (hol.mk-add (hol.mk-mul FX SY) (hol.mk-mul SX FY)))]])
           (do (hol-num.cache-put int-abs-rep AbsRep)
               (hol-num.cache-put int-rep-abs RepAbs)
               (hol-num.cache-put int-mk-def MkDef)
               (hol-num.cache-put int-eq-def EqDef)
               (hol-num.cache-put int-add-def AddDef)
               (hol-num.cache-put int-neg-def NegDef)
               (hol-num.cache-put int-mul-def MulDef)
               ok))))

(define hol-num.int-fst-th
  A B -> (hol-num.prove-fst-rep-mk nat
           (hol-num.cache-get int-mk-def)
           (hol-num.cache-get int-rep-abs)
           (hol-num.rep-int-tm) A B))

(define hol-num.int-snd-th
  A B -> (hol-num.prove-snd-rep-mk nat
           (hol-num.cache-get int-mk-def)
           (hol-num.cache-get int-rep-abs)
           (hol-num.rep-int-tm) A B))

(define hol-num.ax-int-eq
  A B C D ->
    (let _ (hol-num.ensure-int)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get int-eq-def)
                                      (hol-num.mk-int A B)
                                      (hol-num.mk-int C D))
         FA (hol-num.int-fst-th A B)
         SB (hol-num.int-snd-th A B)
         FC (hol-num.int-fst-th C D)
         SD (hol-num.int-snd-th C D)
         Lhs (hol.hol-ap-term-2 (hol.add-tm) FA SD)
         Rhs (hol.hol-ap-term-2 (hol.add-tm) FC SB)
         EqStep (hol.hol-ap-term-2 (hol.eq-const nat) Lhs Rhs)
      (hol.r-trans Unfold EqStep)))

(define hol-num.ax-int-add
  A B C D ->
    (let _ (hol-num.ensure-int)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get int-add-def)
                                      (hol-num.mk-int A B)
                                      (hol-num.mk-int C D))
         FA (hol-num.int-fst-th A B)
         SB (hol-num.int-snd-th A B)
         FC (hol-num.int-fst-th C D)
         SD (hol-num.int-snd-th C D)
         Sum1 (hol.hol-ap-term-2 (hol.add-tm) FA FC)
         Sum2 (hol.hol-ap-term-2 (hol.add-tm) SB SD)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-int-tm) Sum1 Sum2)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-int-neg
  A B ->
    (let _ (hol-num.ensure-int)
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get int-neg-def)
                                      (hol-num.mk-int A B))
         FA (hol-num.int-fst-th A B)
         SB (hol-num.int-snd-th A B)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-int-tm) SB FA)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-int-mul
  A B C D ->
    (let _ (hol-num.ensure-int)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get int-mul-def)
                                      (hol-num.mk-int A B)
                                      (hol-num.mk-int C D))
         FA (hol-num.int-fst-th A B)
         SB (hol-num.int-snd-th A B)
         FC (hol-num.int-fst-th C D)
         SD (hol-num.int-snd-th C D)
         AC (hol.hol-ap-term-2 (hol.mul-tm) FA FC)
         BD (hol.hol-ap-term-2 (hol.mul-tm) SB SD)
         AD (hol.hol-ap-term-2 (hol.mul-tm) FA SD)
         BC (hol.hol-ap-term-2 (hol.mul-tm) SB FC)
         Re (hol.hol-ap-term-2 (hol.add-tm) AC BD)
         Im (hol.hol-ap-term-2 (hol.add-tm) AD BC)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-int-tm) Re Im)
      (hol.r-trans Unfold MkStep)))

(define hol-num.prove-int-add-comm
  A B C D ->
    (let L1 (hol-num.ax-int-add A B C D)
         R1 (hol-num.ax-int-add C D A B)
         C1 (hol.prove-add-comm A C)
         C2 (hol.prove-add-comm B D)
         Cong (hol.hol-ap-term-2 (hol-num.mk-int-tm) C1 C2)
      (hol.r-trans L1 (hol.r-trans Cong (hol.hol-sym R1)))))

(define hol-num.prove-int-add-inv
  A B ->
    (let Neg (hol-num.ax-int-neg A B)
         ZeroInt (hol-num.mk-int (hol.zero-tm) (hol.zero-tm))
         AddStep (hol.hol-ap-term-2 (hol-num.int-add-tm) (hol.r-refl (hol-num.mk-int A B)) Neg)
         Def (hol-num.ax-int-add A B B A)
         SumEq (hol.r-trans AddStep Def)
         LHS (hol.r-trans (hol.prove-add-right-zero (hol.mk-add A B))
                          (hol.prove-add-comm A B))
         RHS (hol.hol-sym (hol.ax-add-zero (hol.mk-add B A)))
         NatEq (hol.r-trans LHS RHS)
         EqDef (hol-num.ax-int-eq (hol.mk-add A B) (hol.mk-add B A) (hol.zero-tm) (hol.zero-tm))
         SetoidEq (hol.r-eq-mp (hol.hol-sym EqDef) NatEq)
         LiftEq (hol.hol-sym (hol.hol-ap-term-2 (hol-num.int-eq-tm) SumEq (hol.r-refl ZeroInt)))
      (hol.r-eq-mp LiftEq SetoidEq)))

\\ --- Rationals (rat) conservatively defined as Pairs of int ---
\\ NOTE: Uses total pair predicate (\r. hol-true) pending non-zero denominator
\\ quotient restriction once existential quantification is added.

(define hol-num.rat-rep-ty -> (hol-num.pair-ty int))
(define hol-num.abs-rat-tm -> [const abs-rat [fun (hol-num.rat-rep-ty) rat]])
(define hol-num.rep-rat-tm -> [const rep-rat [fun rat (hol-num.rat-rep-ty)]])

(define hol-num.mk-rat-tm -> [const mk-rat [fun int [fun int rat]]])
(define hol-num.mk-rat P Q -> [app [app (hol-num.mk-rat-tm) P] Q])

(define hol-num.rat-add-tm -> [const rat+ [fun rat [fun rat rat]]])
(define hol-num.rat-mul-tm -> [const rat* [fun rat [fun rat rat]]])
(define hol-num.rat-eq-tm  -> [const rat= [fun rat [fun rat bool]]])

(define hol-num.mk-rat-add X Y -> [app [app (hol-num.rat-add-tm) X] Y])
(define hol-num.mk-rat-mul X Y -> [app [app (hol-num.rat-mul-tm) X] Y])
(define hol-num.mk-rat-eq  X Y -> [app [app (hol-num.rat-eq-tm) X] Y])

(define hol-num.int-one -> (hol-num.mk-int (hol.mk-suc (hol.zero-tm)) (hol.zero-tm)))
(define hol-num.int-to-rat P -> (hol-num.mk-rat P (hol-num.int-one)))

(define hol-num.ensure-rat
  -> (if (element? rat (hol.defined-types))
         ok
         (let _ (hol-num.ensure-int)
              PairThms (hol-num.def-pair-type rat abs-rat rep-rat int (hol-num.int-one))
              AbsRep (hd PairThms)
              RepAbs (hd (tl PairThms))
              P (hol.mk-var p int)
              Q (hol.mk-var q int)
              X (hol.mk-var x rat)
              Y (hol.mk-var y rat)
              RX [app (hol-num.rep-rat-tm) X]
              RY [app (hol-num.rep-rat-tm) Y]
              FX (hol-num.mk-pair-fst int RX)
              SX (hol-num.mk-pair-snd int RX)
              FY (hol-num.mk-pair-fst int RY)
              SY (hol-num.mk-pair-snd int RY)
              MkDef (hol.r-new-def mk-rat
                      [abs p int [abs q int
                        [app (hol-num.abs-rat-tm) (hol-num.mk-pair int P Q)]]])
              EqDef (hol.r-new-def rat=
                      [abs x rat [abs y rat
                        (hol-num.mk-int-eq (hol-num.mk-int-mul FX SY)
                                           (hol-num.mk-int-mul FY SX))]])
              AddDef (hol.r-new-def rat+
                       [abs x rat [abs y rat
                         (hol-num.mk-rat
                           (hol-num.mk-int-add (hol-num.mk-int-mul FX SY)
                                               (hol-num.mk-int-mul FY SX))
                           (hol-num.mk-int-mul SX SY))]])
              MulDef (hol.r-new-def rat*
                       [abs x rat [abs y rat
                         (hol-num.mk-rat
                           (hol-num.mk-int-mul FX FY)
                           (hol-num.mk-int-mul SX SY))]])
           (do (hol-num.cache-put rat-abs-rep AbsRep)
               (hol-num.cache-put rat-rep-abs RepAbs)
               (hol-num.cache-put rat-mk-def MkDef)
               (hol-num.cache-put rat-eq-def EqDef)
               (hol-num.cache-put rat-add-def AddDef)
               (hol-num.cache-put rat-mul-def MulDef)
               ok))))

(define hol-num.rat-fst-th
  P Q -> (hol-num.prove-fst-rep-mk int
           (hol-num.cache-get rat-mk-def)
           (hol-num.cache-get rat-rep-abs)
           (hol-num.rep-rat-tm) P Q))

(define hol-num.rat-snd-th
  P Q -> (hol-num.prove-snd-rep-mk int
           (hol-num.cache-get rat-mk-def)
           (hol-num.cache-get rat-rep-abs)
           (hol-num.rep-rat-tm) P Q))

(define hol-num.ax-rat-eq
  P Q R S ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-eq-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.rat-fst-th P Q)
         SQ (hol-num.rat-snd-th P Q)
         FR (hol-num.rat-fst-th R S)
         SS (hol-num.rat-snd-th R S)
         PS (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP SS)
         RQ (hol.hol-ap-term-2 (hol-num.int-mul-tm) FR SQ)
         EqStep (hol.hol-ap-term-2 (hol-num.int-eq-tm) PS RQ)
      (hol.r-trans Unfold EqStep)))

(define hol-num.ax-rat-add
  P Q R S ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-add-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.rat-fst-th P Q)
         SQ (hol-num.rat-snd-th P Q)
         FR (hol-num.rat-fst-th R S)
         SS (hol-num.rat-snd-th R S)
         PS (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP SS)
         RQ (hol.hol-ap-term-2 (hol-num.int-mul-tm) FR SQ)
         Num (hol.hol-ap-term-2 (hol-num.int-add-tm) PS RQ)
         Den (hol.hol-ap-term-2 (hol-num.int-mul-tm) SQ SS)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-rat-tm) Num Den)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-rat-mul
  P Q R S ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-mul-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.rat-fst-th P Q)
         SQ (hol-num.rat-snd-th P Q)
         FR (hol-num.rat-fst-th R S)
         SS (hol-num.rat-snd-th R S)
         Num (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP FR)
         Den (hol.hol-ap-term-2 (hol-num.int-mul-tm) SQ SS)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-rat-tm) Num Den)
      (hol.r-trans Unfold MkStep)))

\\ --- Reals (real) via Cauchy Sequences of rat ---
\\ Axiomatic placeholders tracked explicitly via hol.r-new-axiom in hol.axioms.

(define hol-num.mk-real-tm -> [const mk-real [fun [fun nat rat] real]])
(define hol-num.mk-real Seq -> [app (hol-num.mk-real-tm) Seq])

(define hol-num.rat-to-real
  Q -> (let N (hol.fresh-name n (hol.fvars Q))
         (hol-num.mk-real [abs N nat Q])))

(define hol-num.real-add-tm -> [const real+ [fun real [fun real real]]])
(define hol-num.real-neg-tm -> [const real-neg [fun real real]])
(define hol-num.real-mul-tm -> [const real* [fun real [fun real real]]])
(define hol-num.real-eq-tm  -> [const real= [fun real [fun real bool]]])
(define hol-num.real-lt-tm  -> [const real< [fun real [fun real bool]]])

(define hol-num.mk-real-add X Y -> [app [app (hol-num.real-add-tm) X] Y])
(define hol-num.mk-real-neg X   -> [app (hol-num.real-neg-tm) X])
(define hol-num.mk-real-mul X Y -> [app [app (hol-num.real-mul-tm) X] Y])
(define hol-num.mk-real-eq  X Y -> [app [app (hol-num.real-eq-tm) X] Y])
(define hol-num.mk-real-lt  X Y -> [app [app (hol-num.real-lt-tm) X] Y])

(define hol-num.cauchy-eq-tm -> [const cauchy-equiv [fun [fun nat rat] [fun [fun nat rat] bool]]])
(define hol-num.mk-cauchy-eq A B -> [app [app (hol-num.cauchy-eq-tm) A] B])

(define hol-num.real-zero -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.mk-int (hol.zero-tm) (hol.zero-tm)) (hol-num.int-one))))
(define hol-num.real-one  -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.int-one) (hol-num.int-one))))
(define hol-num.half-real -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.int-one) (hol-num.mk-int (hol.mk-suc (hol.mk-suc (hol.zero-tm))) (hol.zero-tm)))))

(define hol-num.ax-real-add
  A B ->
    (let N (hol.fresh-name n (hol.union-list (hol.fvars A) (hol.fvars B)))
      (hol.r-new-axiom real-add []
        (hol.mk-eq (hol-num.mk-real-add (hol-num.mk-real A) (hol-num.mk-real B))
                   (hol-num.mk-real [abs N nat (hol-num.mk-rat-add [app A [var N nat]] [app B [var N nat]])])))))

(define hol-num.ax-real-mul
  A B ->
    (let N (hol.fresh-name n (hol.union-list (hol.fvars A) (hol.fvars B)))
      (hol.r-new-axiom real-mul []
        (hol.mk-eq (hol-num.mk-real-mul (hol-num.mk-real A) (hol-num.mk-real B))
                   (hol-num.mk-real [abs N nat (hol-num.mk-rat-mul [app A [var N nat]] [app B [var N nat]])])))))

(define hol-num.ax-real-neg
  A ->
    (let N (hol.fresh-name n (hol.fvars A))
      (hol.r-new-axiom real-neg []
        (hol.mk-eq (hol-num.mk-real-neg (hol-num.mk-real A))
                   (hol-num.mk-real [abs N nat [app [const rat-neg [fun rat rat]] [app A [var N nat]]]])))))

(define hol-num.ax-real-eq
  A B ->
    (hol.r-new-axiom real-eq []
      (hol.mk-eq (hol-num.mk-real-eq (hol-num.mk-real A) (hol-num.mk-real B))
                 (hol-num.mk-cauchy-eq A B))))

\\ --- Complex Numbers (complex) conservatively defined as Pairs of real ---

(define hol-num.c-rep-ty -> (hol-num.pair-ty real))
(define hol-num.abs-c-tm -> [const abs-c [fun (hol-num.c-rep-ty) complex]])
(define hol-num.rep-c-tm -> [const rep-c [fun complex (hol-num.c-rep-ty)]])

(define hol-num.mk-c-tm -> [const mk-c [fun real [fun real complex]]])
(define hol-num.mk-c Re Im -> [app [app (hol-num.mk-c-tm) Re] Im])

(define hol-num.re-tm -> [const re [fun complex real]])
(define hol-num.im-tm -> [const im [fun complex real]])
(define hol-num.mk-re Z -> [app (hol-num.re-tm) Z])
(define hol-num.mk-im Z -> [app (hol-num.im-tm) Z])

(define hol-num.c-add-tm  -> [const c+ [fun complex [fun complex complex]]])
(define hol-num.c-neg-tm  -> [const c-neg [fun complex complex]])
(define hol-num.c-mul-tm  -> [const c* [fun complex [fun complex complex]]])
(define hol-num.c-conj-tm -> [const c-conj [fun complex complex]])
(define hol-num.c-eq-tm   -> [const c= [fun complex [fun complex bool]]])

(define hol-num.mk-c-add X Y -> [app [app (hol-num.c-add-tm) X] Y])
(define hol-num.mk-c-neg X   -> [app (hol-num.c-neg-tm) X])
(define hol-num.mk-c-mul X Y -> [app [app (hol-num.c-mul-tm) X] Y])
(define hol-num.mk-c-conj X  -> [app (hol-num.c-conj-tm) X])
(define hol-num.mk-c-eq X Y  -> [app [app (hol-num.c-eq-tm) X] Y])

(define hol-num.c-zero -> (hol-num.mk-c (hol-num.real-zero) (hol-num.real-zero)))
(define hol-num.c-one  -> (hol-num.mk-c (hol-num.real-one) (hol-num.real-zero)))
(define hol-num.c-i    -> (hol-num.mk-c (hol-num.real-zero) (hol-num.real-one)))

(define hol-num.ensure-complex
  -> (if (element? complex (hol.defined-types))
         ok
         (let PairThms (hol-num.def-pair-type complex abs-c rep-c real (hol-num.real-zero))
              AbsRep (hd PairThms)
              RepAbs (hd (tl PairThms))
              A (hol.mk-var a real)
              B (hol.mk-var b real)
              Z (hol.mk-var z complex)
              W (hol.mk-var w complex)
              RZ [app (hol-num.rep-c-tm) Z]
              RW [app (hol-num.rep-c-tm) W]
              ReZ (hol-num.mk-pair-fst real RZ)
              ImZ (hol-num.mk-pair-snd real RZ)
              ReW (hol-num.mk-pair-fst real RW)
              ImW (hol-num.mk-pair-snd real RW)
              MkDef (hol.r-new-def mk-c
                      [abs a real [abs b real
                        [app (hol-num.abs-c-tm) (hol-num.mk-pair real A B)]]])
              ReDef (hol.r-new-def re [abs z complex ReZ])
              ImDef (hol.r-new-def im [abs z complex ImZ])
              AddDef (hol.r-new-def c+
                       [abs z complex [abs w complex
                         (hol-num.mk-c (hol-num.mk-real-add ReZ ReW)
                                       (hol-num.mk-real-add ImZ ImW))]])
              MulDef (hol.r-new-def c*
                       [abs z complex [abs w complex
                         (hol-num.mk-c
                           (hol-num.mk-real-add (hol-num.mk-real-mul ReZ ReW)
                                                (hol-num.mk-real-neg (hol-num.mk-real-mul ImZ ImW)))
                           (hol-num.mk-real-add (hol-num.mk-real-mul ReZ ImW)
                                                (hol-num.mk-real-mul ImZ ReW)))]])
              ConjDef (hol.r-new-def c-conj
                        [abs z complex
                          (hol-num.mk-c ReZ (hol-num.mk-real-neg ImZ))])
           (do (hol-num.cache-put c-abs-rep AbsRep)
               (hol-num.cache-put c-rep-abs RepAbs)
               (hol-num.cache-put c-mk-def MkDef)
               (hol-num.cache-put c-re-def ReDef)
               (hol-num.cache-put c-im-def ImDef)
               (hol-num.cache-put c-add-def AddDef)
               (hol-num.cache-put c-mul-def MulDef)
               (hol-num.cache-put c-conj-def ConjDef)
               ok))))

(define hol-num.c-fst-th
  A B -> (hol-num.prove-fst-rep-mk real
           (hol-num.cache-get c-mk-def)
           (hol-num.cache-get c-rep-abs)
           (hol-num.rep-c-tm) A B))

(define hol-num.c-snd-th
  A B -> (hol-num.prove-snd-rep-mk real
           (hol-num.cache-get c-mk-def)
           (hol-num.cache-get c-rep-abs)
           (hol-num.rep-c-tm) A B))

(define hol-num.ax-re-mk
  A B ->
    (let _ (hol-num.ensure-complex)
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get c-re-def) (hol-num.mk-c A B))
      (hol.r-trans Unfold (hol-num.c-fst-th A B))))

(define hol-num.ax-im-mk
  A B ->
    (let _ (hol-num.ensure-complex)
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get c-im-def) (hol-num.mk-c A B))
      (hol.r-trans Unfold (hol-num.c-snd-th A B))))

(define hol-num.ax-c-add
  A B C D ->
    (let _ (hol-num.ensure-complex)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get c-add-def)
                                      (hol-num.mk-c A B)
                                      (hol-num.mk-c C D))
         FA (hol-num.c-fst-th A B)
         SB (hol-num.c-snd-th A B)
         FC (hol-num.c-fst-th C D)
         SD (hol-num.c-snd-th C D)
         Re (hol.hol-ap-term-2 (hol-num.real-add-tm) FA FC)
         Im (hol.hol-ap-term-2 (hol-num.real-add-tm) SB SD)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-c-tm) Re Im)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-c-mul
  A B C D ->
    (let _ (hol-num.ensure-complex)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get c-mul-def)
                                      (hol-num.mk-c A B)
                                      (hol-num.mk-c C D))
         FA (hol-num.c-fst-th A B)
         SB (hol-num.c-snd-th A B)
         FC (hol-num.c-fst-th C D)
         SD (hol-num.c-snd-th C D)
         AC (hol.hol-ap-term-2 (hol-num.real-mul-tm) FA FC)
         BD (hol.hol-ap-term-2 (hol-num.real-mul-tm) SB SD)
         NegBD (hol.hol-ap-term (hol-num.real-neg-tm) BD)
         AD (hol.hol-ap-term-2 (hol-num.real-mul-tm) FA SD)
         BC (hol.hol-ap-term-2 (hol-num.real-mul-tm) SB FC)
         Re (hol.hol-ap-term-2 (hol-num.real-add-tm) AC NegBD)
         Im (hol.hol-ap-term-2 (hol-num.real-add-tm) AD BC)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-c-tm) Re Im)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-c-conj
  A B ->
    (let _ (hol-num.ensure-complex)
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get c-conj-def) (hol-num.mk-c A B))
         FA (hol-num.c-fst-th A B)
         SB (hol-num.c-snd-th A B)
         NegB (hol.hol-ap-term (hol-num.real-neg-tm) SB)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-c-tm) FA NegB)
      (hol.r-trans Unfold MkStep)))

\\ --- Analysis Layer: Limits, Partial Sums, Dirichlet Series for zeta, RH ---

(define hol-num.c-tendsto-tm -> [const c-tendsto [fun [fun nat complex] [fun complex bool]]])
(define hol-num.mk-c-tendsto Seq Lim -> [app [app (hol-num.c-tendsto-tm) Seq] Lim])

(define hol-num.psum-tm -> [const partial-sum [fun [fun nat complex] [fun nat complex]]])
(define hol-num.mk-psum F N -> [app [app (hol-num.psum-tm) F] N])

(define hol-num.c-sums-tm -> [const c-sums [fun [fun nat complex] [fun complex bool]]])
(define hol-num.mk-c-sums F L -> [app [app (hol-num.c-sums-tm) F] L])

(define hol-num.c-summable-tm -> [const c-summable [fun [fun nat complex] bool]])
(define hol-num.mk-c-summable F -> [app (hol-num.c-summable-tm) F])

(define hol-num.c-tsum-tm -> [const c-tsum [fun [fun nat complex] complex]])
(define hol-num.mk-c-tsum F -> [app (hol-num.c-tsum-tm) F])

(define hol-num.c-pow-tm -> [const c-pow [fun complex [fun complex complex]]])
(define hol-num.c-div-tm -> [const c-div [fun complex [fun complex complex]]])
(define hol-num.nat-to-c-tm -> [const nat->c [fun nat complex]])

(define hol-num.mk-c-pow B E -> [app [app (hol-num.c-pow-tm) B] E])
(define hol-num.mk-c-div A B -> [app [app (hol-num.c-div-tm) A] B])
(define hol-num.mk-nat-to-c N -> [app (hol-num.nat-to-c-tm) N])

(define hol-num.zeta-tm -> [const zeta [fun complex complex]])
(define hol-num.mk-zeta S -> [app (hol-num.zeta-tm) S])

(define hol-num.zeta-term
  S N -> (hol-num.mk-c-div (hol-num.c-one)
                           (hol-num.mk-c-pow (hol-num.mk-nat-to-c (hol.mk-suc N)) S)))

(define hol-num.zeta-series
  S -> (let N (hol.fresh-name n (hol.fvars S))
         [abs N nat (hol-num.zeta-term S [var N nat])]))

(define hol-num.ax-zeta-dirichlet
  S -> (hol.r-new-axiom zeta-dirichlet
         [(hol-num.mk-real-lt (hol-num.real-one) (hol-num.mk-re S))]
         (hol.mk-eq (hol-num.mk-zeta S)
                    (hol-num.mk-c-tsum (hol-num.zeta-series S)))))

(define hol-num.is-nontrivial-zero-tm -> [const nontrivial-zero [fun complex bool]])
(define hol-num.mk-nontrivial-zero S -> [app (hol-num.is-nontrivial-zero-tm) S])

(define hol-num.rh-statement
  -> (let S (hol.mk-var s complex)
       [abs s complex
         (hol.mk-imp (hol-num.mk-nontrivial-zero S)
                     (hol-num.mk-real-eq (hol-num.mk-re S) (hol-num.half-real)))]))
