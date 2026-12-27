\\ tools/hol-numbers.shen
\\ Number tower (int, rat with non-zero denominator subtype, real via Cauchy
\\ sequences of rat, complex) and analysis layer (limits, partial sums,
\\ Dirichlet series for zeta, RH statement) built on top of the sealed hol.*
\\ kernel.
\\
\\ int, rat, real, and complex are ALL defined conservatively using
\\ hol.r-new-type-def and hol.r-new-def with zero number-tower axioms.
\\ The sole remaining analysis axiom is zeta-dirichlet (tracked in hol.axioms
\\ alongside the two foundational HOL axioms infinity and select).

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

(define hol-num.beta-apply-3
  DefThm Arg1 Arg2 Arg3 ->
    (let S1 (hol-num.beta-apply-2 DefThm Arg1 Arg2)
      (hol-num.beta-apply-1 S1 Arg3)))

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

(define hol-num.int-zero -> (hol-num.mk-int (hol.zero-tm) (hol.zero-tm)))
(define hol-num.int-one  -> (hol-num.mk-int (hol.mk-suc (hol.zero-tm)) (hol.zero-tm)))
(define hol-num.mk-int-nonzero Q -> (hol.mk-not (hol-num.mk-int-eq Q (hol-num.int-zero))))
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

(define hol-num.prove-int-eq-refl
  X ->
    (let _ (hol-num.ensure-int)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get int-eq-def) X X)
         EqLR (hol.dest-eq (hd (tl (hol.dest-eq (hol.thm-concl Unfold)))))
      (hol.r-eq-mp (hol.hol-sym Unfold) (hol.r-refl (hd EqLR)))))

(define hol-num.prove-int-zero-eq-zero
  -> (hol-num.prove-int-eq-refl (hol-num.int-zero)))

\\ |- ~ (int= int-one int-zero)
(define hol-num.prove-int-one-nonzero
  ->
    (let _ (hol-num.ensure-int)
         Z (hol.zero-tm)
         One (hol.mk-suc Z)
         EqDef (hol-num.ax-int-eq One Z Z Z)
         Lhs (hol.prove-add-right-zero One)
         Rhs (hol.ax-add-zero Z)
         NatEq (hol.hol-ap-term-2 (hol.eq-const nat) Lhs Rhs)
         FullEq (hol.r-trans EqDef NatEq)
         NotEq (hol.hol-ap-term (hol.not-tm) FullEq)
      (hol.r-eq-mp (hol.hol-sym NotEq) (hol.ax-suc-neq-zero Z))))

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
         ZeroInt (hol-num.int-zero)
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

\\ --- Rationals (rat) as non-zero denominator subtype of Pairs of int ---
\\ Predicate: (\r. ~ (int= (snd r) int-zero))
\\ Witness:   (mk-pair int int-one int-one), proved using derived ax-suc-neq-zero.

(define hol-num.rat-rep-ty -> (hol-num.pair-ty int))
(define hol-num.abs-rat-tm -> [const abs-rat [fun (hol-num.rat-rep-ty) rat]])
(define hol-num.rep-rat-tm -> [const rep-rat [fun rat (hol-num.rat-rep-ty)]])

(define hol-num.mk-rat-tm -> [const mk-rat [fun int [fun int rat]]])
(define hol-num.mk-rat P Q -> [app [app (hol-num.mk-rat-tm) P] Q])

(define hol-num.rat-add-tm -> [const rat+ [fun rat [fun rat rat]]])
(define hol-num.rat-neg-tm -> [const rat-neg [fun rat rat]])
(define hol-num.rat-mul-tm -> [const rat* [fun rat [fun rat rat]]])
(define hol-num.rat-eq-tm  -> [const rat= [fun rat [fun rat bool]]])

(define hol-num.mk-rat-add X Y -> [app [app (hol-num.rat-add-tm) X] Y])
(define hol-num.mk-rat-neg X   -> [app (hol-num.rat-neg-tm) X])
(define hol-num.mk-rat-mul X Y -> [app [app (hol-num.rat-mul-tm) X] Y])
(define hol-num.mk-rat-eq  X Y -> [app [app (hol-num.rat-eq-tm) X] Y])

(define hol-num.rat-zero -> (hol-num.mk-rat (hol-num.int-zero) (hol-num.int-one)))
(define hol-num.rat-one  -> (hol-num.mk-rat (hol-num.int-one) (hol-num.int-one)))
(define hol-num.int-to-rat P -> (hol-num.mk-rat P (hol-num.int-one)))

(define hol-num.rat-pred
  -> (let RepTy (hol-num.rat-rep-ty)
       [abs r RepTy
         (hol-num.mk-int-nonzero (hol-num.mk-pair-snd int [var r RepTy]))]))

(define hol-num.ensure-rat
  -> (if (element? rat (hol.defined-types))
         ok
         (let _ (hol-num.ensure-int)
              RepTy (hol-num.rat-rep-ty)
              Pred (hol-num.rat-pred)
              One (hol-num.int-one)
              Witness (hol-num.mk-pair int One One)
              BetaW (hol.hol-beta-conv [app Pred Witness])
              SndW (hol-num.prove-snd-pair int One One)
              EqW (hol.hol-ap-term-2 (hol-num.int-eq-tm) SndW (hol.r-refl (hol-num.int-zero)))
              NotEqW (hol.hol-ap-term (hol.not-tm) EqW)
              PredEq (hol.r-trans BetaW NotEqW)
              Inhab (hol.r-eq-mp (hol.hol-sym PredEq) (hol-num.prove-int-one-nonzero))
              PairThms (hol.r-new-type-def rat abs-rat rep-rat Inhab)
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
              NegDef (hol.r-new-def rat-neg
                       [abs x rat
                         (hol-num.mk-rat (hol-num.mk-int-neg FX) SX)])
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
               (hol-num.cache-put rat-neg-def NegDef)
               (hol-num.cache-put rat-mul-def MulDef)
               ok))))

\\ Every valid rat satisfies ~ (int= (snd (rep-rat x)) int-zero).
(define hol-num.prove-rat-rep-nonzero
  X ->
    (let _ (hol-num.ensure-rat)
         RepTy (hol-num.rat-rep-ty)
         RX [app (hol-num.rep-rat-tm) X]
         AbsRepX (hol.r-inst [[[var a rat] X]] (hol-num.cache-get rat-abs-rep))
         RepAbsX (hol.r-inst [[[var r RepTy] RX]] (hol-num.cache-get rat-rep-abs))
         RepEq (hol.hol-ap-term (hol-num.rep-rat-tm) AbsRepX)
         PredRX (hol.r-eq-mp (hol.hol-sym RepAbsX) RepEq)
         BetaP (hol.hol-beta-conv [app (hol-num.rat-pred) RX])
      (hol.r-eq-mp BetaP PredRX)))

\\ Proves ~ (rat-pred (mk-pair int P int-zero)): zero denominator is excluded.
(define hol-num.prove-rat-pred-zero-false
  P ->
    (let _ (hol-num.ensure-rat)
         Pred (hol-num.rat-pred)
         Zero (hol-num.int-zero)
         Pair (hol-num.mk-pair int P Zero)
         AppPred [app Pred Pair]
         BetaP (hol.hol-beta-conv AppPred)
         SndP (hol-num.prove-snd-pair int P Zero)
         EqP (hol.hol-ap-term-2 (hol-num.int-eq-tm) SndP (hol.r-refl Zero))
         NotEqP (hol.hol-ap-term (hol.not-tm) EqP)
         FullEq (hol.r-trans BetaP NotEqP)
         AssP (hol.r-assume AppPred)
         NotZZ (hol.r-eq-mp FullEq AssP)
         Bot (hol.not-elim NotZZ (hol-num.prove-int-zero-eq-zero))
      (hol.not-intro (hol.r-disch AppPred Bot))))

\\ Conditional on NonZeroQ : H |- ~ (int= Q int-zero)
(define hol-num.prove-rat-rep-mk
  P Q NonZeroQ ->
    (let _ (hol-num.ensure-rat)
         RepTy (hol-num.rat-rep-ty)
         Pair (hol-num.mk-pair int P Q)
         Pred (hol-num.rat-pred)
         BetaP (hol.hol-beta-conv [app Pred Pair])
         SndP (hol-num.prove-snd-pair int P Q)
         EqP (hol.hol-ap-term-2 (hol-num.int-eq-tm) SndP (hol.r-refl (hol-num.int-zero)))
         NotEqP (hol.hol-ap-term (hol.not-tm) EqP)
         FullEq (hol.r-trans BetaP NotEqP)
         PredPair (hol.r-eq-mp (hol.hol-sym FullEq) NonZeroQ)
         MkEq (hol-num.beta-apply-2 (hol-num.cache-get rat-mk-def) P Q)
         Step1 (hol.hol-ap-term (hol-num.rep-rat-tm) MkEq)
         RepAbsPair (hol.r-inst [[[var r RepTy] Pair]] (hol-num.cache-get rat-rep-abs))
         Step2 (hol.r-eq-mp RepAbsPair PredPair)
      (hol.r-trans Step1 Step2)))

(define hol-num.prove-rat-fst-mk
  P Q NonZeroQ ->
    (let RepMk (hol-num.prove-rat-rep-mk P Q NonZeroQ)
         Sel [abs px int [abs py int [var px int]]]
         Step1 (hol.hol-ap-thm RepMk Sel)
         Step2 (hol-num.prove-fst-pair int P Q)
      (hol.r-trans Step1 Step2)))

(define hol-num.prove-rat-snd-mk
  P Q NonZeroQ ->
    (let RepMk (hol-num.prove-rat-rep-mk P Q NonZeroQ)
         Sel [abs px int [abs py int [var py int]]]
         Step1 (hol.hol-ap-thm RepMk Sel)
         Step2 (hol-num.prove-snd-pair int P Q)
      (hol.r-trans Step1 Step2)))

(define hol-num.resolve-int-nonzero
  Q -> (if (hol.alpha-eq? Q (hol-num.int-one))
           (hol-num.prove-int-one-nonzero)
           (hol.r-assume (hol-num.mk-int-nonzero Q))))

(define hol-num.prove-rat-eq-nz
  P Q R S NonZeroQ NonZeroS ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-eq-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.prove-rat-fst-mk P Q NonZeroQ)
         SQ (hol-num.prove-rat-snd-mk P Q NonZeroQ)
         FR (hol-num.prove-rat-fst-mk R S NonZeroS)
         SS (hol-num.prove-rat-snd-mk R S NonZeroS)
         PS (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP SS)
         RQ (hol.hol-ap-term-2 (hol-num.int-mul-tm) FR SQ)
         EqStep (hol.hol-ap-term-2 (hol-num.int-eq-tm) PS RQ)
      (hol.r-trans Unfold EqStep)))

(define hol-num.prove-rat-add-nz
  P Q R S NonZeroQ NonZeroS ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-add-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.prove-rat-fst-mk P Q NonZeroQ)
         SQ (hol-num.prove-rat-snd-mk P Q NonZeroQ)
         FR (hol-num.prove-rat-fst-mk R S NonZeroS)
         SS (hol-num.prove-rat-snd-mk R S NonZeroS)
         PS (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP SS)
         RQ (hol.hol-ap-term-2 (hol-num.int-mul-tm) FR SQ)
         Num (hol.hol-ap-term-2 (hol-num.int-add-tm) PS RQ)
         Den (hol.hol-ap-term-2 (hol-num.int-mul-tm) SQ SS)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-rat-tm) Num Den)
      (hol.r-trans Unfold MkStep)))

(define hol-num.prove-rat-neg-nz
  P Q NonZeroQ ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get rat-neg-def)
                                      (hol-num.mk-rat P Q))
         FP (hol-num.prove-rat-fst-mk P Q NonZeroQ)
         SQ (hol-num.prove-rat-snd-mk P Q NonZeroQ)
         NegP (hol.hol-ap-term (hol-num.int-neg-tm) FP)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-rat-tm) NegP SQ)
      (hol.r-trans Unfold MkStep)))

(define hol-num.prove-rat-mul-nz
  P Q R S NonZeroQ NonZeroS ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-mul-def)
                                      (hol-num.mk-rat P Q)
                                      (hol-num.mk-rat R S))
         FP (hol-num.prove-rat-fst-mk P Q NonZeroQ)
         SQ (hol-num.prove-rat-snd-mk P Q NonZeroQ)
         FR (hol-num.prove-rat-fst-mk R S NonZeroS)
         SS (hol-num.prove-rat-snd-mk R S NonZeroS)
         Num (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP FR)
         Den (hol.hol-ap-term-2 (hol-num.int-mul-tm) SQ SS)
         MkStep (hol.hol-ap-term-2 (hol-num.mk-rat-tm) Num Den)
      (hol.r-trans Unfold MkStep)))

(define hol-num.ax-rat-eq
  P Q R S ->
    (let _ (hol-num.ensure-rat)
      (hol-num.prove-rat-eq-nz P Q R S
        (hol-num.resolve-int-nonzero Q)
        (hol-num.resolve-int-nonzero S))))

(define hol-num.ax-rat-add
  P Q R S ->
    (let _ (hol-num.ensure-rat)
      (hol-num.prove-rat-add-nz P Q R S
        (hol-num.resolve-int-nonzero Q)
        (hol-num.resolve-int-nonzero S))))

(define hol-num.ax-rat-neg
  P Q ->
    (let _ (hol-num.ensure-rat)
      (hol-num.prove-rat-neg-nz P Q
        (hol-num.resolve-int-nonzero Q))))

(define hol-num.ax-rat-mul
  P Q R S ->
    (let _ (hol-num.ensure-rat)
      (hol-num.prove-rat-mul-nz P Q R S
        (hol-num.resolve-int-nonzero Q)
        (hol-num.resolve-int-nonzero S))))

\\ rat= is reflexive on every valid rat value (zero hypotheses).
(define hol-num.prove-rat-eq-refl
  X ->
    (let _ (hol-num.ensure-rat)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get rat-eq-def) X X)
         Rhs (hd (tl (hol.dest-eq (hol.thm-concl Unfold))))
         Arg (hd (tl (tl Rhs)))
         ReflInt (hol-num.prove-int-eq-refl Arg)
      (hol.r-eq-mp (hol.hol-sym Unfold) ReflInt)))

\\ --- Reals (real) conservatively defined as Cauchy Sequences of rat ---
\\ Zero axioms! Defined via hol.r-new-type-def over [fun nat rat] with the
\\ constructive Cauchy predicate:
\\   nat-le m n   := ?k. m + k = n
\\   nat-lt m n   := ?k. m + suc k = n
\\   int-sq-lt (a,b) (c,d) := (a^2 + b^2 + 2cd) < (c^2 + d^2 + 2ab)
\\   rat-close e (p/q) (r/s) := int-sq-lt ((p*s - r*q) * (suc e)) (q*s)
\\   cauchy-seq f := !e. ?N. !m n. (N <= m /\ N <= n) ==> rat-close e (f m) (f n)
\\   cauchy-equiv f g := !e. ?N. !n. N <= n ==> rat-close e (f n) (g n)

(define hol-num.nat-le-tm       -> [const nat-le [fun nat [fun nat bool]]])
(define hol-num.nat-lt-tm       -> [const nat-lt [fun nat [fun nat bool]]])
(define hol-num.int-sq-lt-tm    -> [const int-sq-lt [fun int [fun int bool]]])
(define hol-num.rat-close-tm    -> [const rat-close [fun nat [fun rat [fun rat bool]]]])
(define hol-num.cauchy-seq-tm   -> [const cauchy-seq [fun [fun nat rat] bool]])
(define hol-num.cauchy-eq-tm    -> [const cauchy-equiv [fun [fun nat rat] [fun [fun nat rat] bool]]])

(define hol-num.mk-nat-le M N       -> [app [app (hol-num.nat-le-tm) M] N])
(define hol-num.mk-nat-lt M N       -> [app [app (hol-num.nat-lt-tm) M] N])
(define hol-num.mk-int-sq-lt U V    -> [app [app (hol-num.int-sq-lt-tm) U] V])
(define hol-num.mk-rat-close E X Y  -> [app [app [app (hol-num.rat-close-tm) E] X] Y])
(define hol-num.mk-cauchy-seq F     -> [app (hol-num.cauchy-seq-tm) F])
(define hol-num.mk-cauchy-eq A B    -> [app [app (hol-num.cauchy-eq-tm) A] B])

(define hol-num.abs-real-tm -> [const abs-real [fun [fun nat rat] real]])
(define hol-num.rep-real-tm -> [const rep-real [fun real [fun nat rat]]])
(define hol-num.mk-real-tm  -> [const mk-real [fun [fun nat rat] real]])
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

(define hol-num.real-zero -> (hol-num.rat-to-real (hol-num.rat-zero)))
(define hol-num.real-one  -> (hol-num.rat-to-real (hol-num.rat-one)))
(define hol-num.half-real -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.int-one) (hol-num.mk-int (hol.mk-suc (hol.mk-suc (hol.zero-tm))) (hol.zero-tm)))))

\\ Small proof helper: normalizes nat terms built from 0, suc 0, +, * to 0 or suc 0.
(define hol-num.prove-nat-norm-01
  [app [app [const + _] [const 0 nat]] B] ->
    (let S1 (hol.ax-add-zero B)
         S2 (hol-num.prove-nat-norm-01 B)
      (hol.r-trans S1 S2))
  [app [app [const + _] A] B] ->
    (let TA (hol-num.prove-nat-norm-01 A)
         TB (hol-num.prove-nat-norm-01 B)
         NA (hd (tl (hol.dest-eq (hol.thm-concl TA))))
         NB (hd (tl (hol.dest-eq (hol.thm-concl TB))))
         Cong (hol.hol-ap-term-2 (hol.add-tm) TA TB)
      (cases (= NA (hol.zero-tm))
               (hol.r-trans Cong (hol.ax-add-zero NB))
             (= NB (hol.zero-tm))
               (hol.r-trans Cong (hol.prove-add-right-zero NA))
             true Cong))
  [app [app [const * _] A] B] ->
    (let TA (hol-num.prove-nat-norm-01 A)
         TB (hol-num.prove-nat-norm-01 B)
         NA (hd (tl (hol.dest-eq (hol.thm-concl TA))))
         NB (hd (tl (hol.dest-eq (hol.thm-concl TB))))
         Cong (hol.hol-ap-term-2 (hol.mul-tm) TA TB)
         Z (hol.zero-tm)
         One (hol.mk-suc Z)
      (cases (= NA Z)
               (hol.r-trans Cong (hol.ax-mul-zero NB))
             (= NB Z)
               (hol.r-trans Cong (hol.prove-mul-right-zero NA))
             (and (= NA One) (= NB One))
               (let S1 (hol.ax-mul-suc Z One)
                    S2 (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl One) (hol.ax-mul-zero One))
                    S3 (hol.prove-add-right-zero One)
                 (hol.r-trans Cong (hol.r-trans (hol.r-trans S1 S2) S3)))
             true Cong))
  Tm -> (hol.r-refl Tm))

\\ Prove |- int-sq-lt (mk-int 0 0) (mk-int (suc 0) 0)
(define hol-num.prove-sq-lt-zero-one
  ->
    (let Z (hol.zero-tm)
         One (hol.mk-suc Z)
         IntZ (hol-num.int-zero)
         IntO (hol-num.int-one)
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get int-sq-lt-def) IntZ IntO)
         FA (hol-num.int-fst-th Z Z)
         SB (hol-num.int-snd-th Z Z)
         FC (hol-num.int-fst-th One Z)
         SD (hol-num.int-snd-th One Z)
         AA (hol.hol-ap-term-2 (hol.mul-tm) FA FA)
         BB (hol.hol-ap-term-2 (hol.mul-tm) SB SB)
         CD (hol.hol-ap-term-2 (hol.mul-tm) FC SD)
         CC (hol.hol-ap-term-2 (hol.mul-tm) FC FC)
         AB (hol.hol-ap-term-2 (hol.mul-tm) FA SB)
         L1 (hol.hol-ap-term-2 (hol.add-tm) AA BB)
         L2 (hol.hol-ap-term-2 (hol.add-tm) CD CD)
         Lhs (hol.hol-ap-term-2 (hol.add-tm) L1 L2)
         R1 (hol.hol-ap-term-2 (hol.add-tm) CC (hol.hol-ap-term-2 (hol.mul-tm) SD SD))
         R2 (hol.hol-ap-term-2 (hol.add-tm) AB AB)
         Rhs (hol.hol-ap-term-2 (hol.add-tm) R1 R2)
         LhsNorm (hol.r-trans Lhs (hol-num.prove-nat-norm-01 (hd (tl (hol.dest-eq (hol.thm-concl Lhs))))))
         RhsNorm (hol.r-trans Rhs (hol-num.prove-nat-norm-01 (hd (tl (hol.dest-eq (hol.thm-concl Rhs))))))
         LtDef (hol-num.beta-apply-2 (hol-num.cache-get nat-lt-def) Z One)
         GoalStep (hol.hol-ap-term-2 (hol-num.nat-lt-tm) LhsNorm RhsNorm)
         FullEq (hol.r-trans Unfold (hol.r-trans GoalStep LtDef))
         ExTm (hd (tl (hol.dest-eq (hol.thm-concl LtDef))))
         Wit (hol.ax-add-zero One)
         ExPrf (hol.exists-intro ExTm Z Wit)
      (hol.r-eq-mp (hol.hol-sym FullEq) ExPrf)))

\\ Prove |- rat-close E rat-zero rat-zero for any E : nat
(define hol-num.prove-rat-close-zero
  E ->
    (let Z (hol.zero-tm)
         One (hol.mk-suc Z)
         IntZ (hol-num.int-zero)
         IntO (hol-num.int-one)
         RatZ (hol-num.rat-zero)
         NZ1 (hol-num.prove-int-one-nonzero)
         Unfold (hol-num.beta-apply-3 (hol-num.cache-get rat-close-def) E RatZ RatZ)
         FP (hol-num.prove-rat-fst-mk IntZ IntO NZ1)
         SQ (hol-num.prove-rat-snd-mk IntZ IntO NZ1)
         PS0 (hol.hol-ap-term-2 (hol-num.int-mul-tm) FP SQ)
         PS1 (hol.r-trans PS0 (hol-num.ax-int-mul Z Z One Z))
         PS2 (hol.hol-ap-term-2 (hol-num.mk-int-tm)
               (hol-num.prove-nat-norm-01 (hd (tl (hol.dest-eq (hol.thm-concl (hol.r-refl (hol.mk-add (hol.mk-mul Z One) (hol.mk-mul Z Z))))))))
               (hol-num.prove-nat-norm-01 (hd (tl (hol.dest-eq (hol.thm-concl (hol.r-refl (hol.mk-add (hol.mk-mul Z Z) (hol.mk-mul Z One)))))))))
         PS (hol.r-trans PS1 PS2)
         NegPS (hol.r-trans (hol.hol-ap-term (hol-num.int-neg-tm) PS)
                            (hol-num.ax-int-neg Z Z))
         Num0 (hol.hol-ap-term-2 (hol-num.int-add-tm) PS NegPS)
         Num1 (hol.r-trans Num0 (hol-num.ax-int-add Z Z Z Z))
         ZAddZ (hol.ax-add-zero Z)
         Num (hol.r-trans Num1 (hol.hol-ap-term-2 (hol-num.mk-int-tm) ZAddZ ZAddZ))
         SucE (hol.mk-suc E)
         Scaled0 (hol.hol-ap-term-2 (hol-num.int-mul-tm) Num (hol.r-refl (hol-num.mk-int SucE Z)))
         Scaled1 (hol.r-trans Scaled0 (hol-num.ax-int-mul Z Z SucE Z))
         ScFst (hol-num.prove-nat-norm-01 (hol.mk-add (hol.mk-mul Z SucE) (hol.mk-mul Z Z)))
         ScSnd (hol-num.prove-nat-norm-01 (hol.mk-add (hol.mk-mul Z Z) (hol.mk-mul Z SucE)))
         Scaled (hol.r-trans Scaled1 (hol.hol-ap-term-2 (hol-num.mk-int-tm) ScFst ScSnd))
         Den0 (hol.hol-ap-term-2 (hol-num.int-mul-tm) SQ SQ)
         Den1 (hol.r-trans Den0 (hol-num.ax-int-mul One Z One Z))
         DenFst (hol-num.prove-nat-norm-01 (hol.mk-add (hol.mk-mul One One) (hol.mk-mul Z Z)))
         DenSnd (hol-num.prove-nat-norm-01 (hol.mk-add (hol.mk-mul One Z) (hol.mk-mul Z One)))
         Den (hol.r-trans Den1 (hol.hol-ap-term-2 (hol-num.mk-int-tm) DenFst DenSnd))
         SqEq (hol.hol-ap-term-2 (hol-num.int-sq-lt-tm) Scaled Den)
         FullEq (hol.r-trans Unfold SqEq)
      (hol.r-eq-mp (hol.hol-sym FullEq) (hol-num.prove-sq-lt-zero-one))))

\\ Prove |- cauchy-seq (\n. rat-zero)
(define hol-num.prove-cauchy-zero
  ->
    (let Z (hol.zero-tm)
         RatZ (hol-num.rat-zero)
         ZeroSeq [abs zseq-n nat RatZ]
         E (hol.mk-var ce nat)
         NW (hol.mk-var cnw nat)
         M (hol.mk-var cm nat)
         N (hol.mk-var cn nat)
         CloseZ (hol-num.prove-rat-close-zero E)
         BM (hol.hol-beta-conv [app ZeroSeq M])
         BN (hol.hol-beta-conv [app ZeroSeq N])
         CloseEq (hol.hol-ap-term-2
                   [app (hol-num.rat-close-tm) E]
                   (hol.hol-sym BM)
                   (hol.hol-sym BN))
         CloseMN (hol.r-eq-mp CloseEq CloseZ)
         Guard (hol.mk-and (hol-num.mk-nat-le Z M) (hol-num.mk-nat-le Z N))
         ImpMN (hol.r-disch Guard CloseMN)
         AllN (hol.forall-intro N ImpMN)
         AllMN (hol.forall-intro M AllN)
         BodyNW (hol.mk-forall cm nat
                  (hol.mk-forall cn nat
                    (hol.mk-imp (hol.mk-and (hol-num.mk-nat-le NW M) (hol-num.mk-nat-le NW N))
                                (hol-num.mk-rat-close E [app ZeroSeq M] [app ZeroSeq N]))))
         ExNW (hol.mk-exists cnw nat BodyNW)
         ExPrf (hol.exists-intro ExNW Z AllMN)
         AllE (hol.forall-intro E ExPrf)
         DefEq (hol-num.beta-apply-1 (hol-num.cache-get cauchy-seq-def) ZeroSeq)
      (hol.r-eq-mp (hol.hol-sym DefEq) AllE)))

(define hol-num.ensure-real
  -> (if (element? real (hol.defined-types))
         ok
         (let _ (hol-num.ensure-rat)
              M (hol.mk-var m nat)
              N (hol.mk-var n nat)
              K (hol.mk-var k nat)
              E (hol.mk-var e nat)
              NW (hol.mk-var nw nat)
              U (hol.mk-var u int)
              V (hol.mk-var v int)
              RU [app (hol-num.rep-int-tm) U]
              RV [app (hol-num.rep-int-tm) V]
              A (hol-num.mk-pair-fst nat RU)
              B (hol-num.mk-pair-snd nat RU)
              C (hol-num.mk-pair-fst nat RV)
              D (hol-num.mk-pair-snd nat RV)
              X (hol.mk-var rx rat)
              Y (hol.mk-var ry rat)
              RX [app (hol-num.rep-rat-tm) X]
              RY [app (hol-num.rep-rat-tm) Y]
              P (hol-num.mk-pair-fst int RX)
              Q (hol-num.mk-pair-snd int RX)
              R (hol-num.mk-pair-fst int RY)
              S (hol-num.mk-pair-snd int RY)
              Num (hol-num.mk-int-add (hol-num.mk-int-mul P S)
                                      (hol-num.mk-int-neg (hol-num.mk-int-mul R Q)))
              Den (hol-num.mk-int-mul Q S)
              F (hol.mk-var f [fun nat rat])
              G (hol.mk-var g [fun nat rat])
              NatLeDef (hol.r-new-def nat-le
                         [abs m nat [abs n nat
                           (hol.mk-exists k nat (hol.mk-eq (hol.mk-add M K) N))]])
              NatLtDef (hol.r-new-def nat-lt
                         [abs m nat [abs n nat
                           (hol.mk-exists k nat (hol.mk-eq (hol.mk-add M (hol.mk-suc K)) N))]])
              IntSqLtDef (hol.r-new-def int-sq-lt
                           [abs u int [abs v int
                             (hol-num.mk-nat-lt
                               (hol.mk-add (hol.mk-add (hol.mk-mul A A) (hol.mk-mul B B))
                                           (hol.mk-add (hol.mk-mul C D) (hol.mk-mul C D)))
                               (hol.mk-add (hol.mk-add (hol.mk-mul C C) (hol.mk-mul D D))
                                           (hol.mk-add (hol.mk-mul A B) (hol.mk-mul A B))))]])
              RatCloseDef (hol.r-new-def rat-close
                            [abs e nat [abs rx rat [abs ry rat
                              (hol-num.mk-int-sq-lt
                                (hol-num.mk-int-mul Num (hol-num.mk-int (hol.mk-suc E) (hol.zero-tm)))
                                Den)]]])
              CauchySeqDef (hol.r-new-def cauchy-seq
                             [abs f [fun nat rat]
                               (hol.mk-forall e nat
                                 (hol.mk-exists nw nat
                                   (hol.mk-forall m nat
                                     (hol.mk-forall n nat
                                       (hol.mk-imp (hol.mk-and (hol-num.mk-nat-le NW M)
                                                                (hol-num.mk-nat-le NW N))
                                                   (hol-num.mk-rat-close E [app F M] [app F N]))))))])
              CauchyEqDef (hol.r-new-def cauchy-equiv
                            [abs f [fun nat rat] [abs g [fun nat rat]
                              (hol.mk-forall e nat
                                (hol.mk-exists nw nat
                                  (hol.mk-forall n nat
                                    (hol.mk-imp (hol-num.mk-nat-le NW N)
                                                (hol-num.mk-rat-close E [app F N] [app G N])))))]])
              _ (hol-num.cache-put nat-le-def NatLeDef)
              _ (hol-num.cache-put nat-lt-def NatLtDef)
              _ (hol-num.cache-put int-sq-lt-def IntSqLtDef)
              _ (hol-num.cache-put rat-close-def RatCloseDef)
              _ (hol-num.cache-put cauchy-seq-def CauchySeqDef)
              _ (hol-num.cache-put cauchy-eq-def CauchyEqDef)
              Inhab (hol-num.prove-cauchy-zero)
              PairThms (hol.r-new-type-def real abs-real rep-real Inhab)
              AbsRep (hd PairThms)
              RepAbs (hd (tl PairThms))
              MkRealDef (hol.r-new-def mk-real
                          [abs f [fun nat rat]
                            [app (hol-num.abs-real-tm) F]])
              RXr (hol.mk-var x real)
              RYr (hol.mk-var y real)
              RepX [app (hol-num.rep-real-tm) RXr]
              RepY [app (hol-num.rep-real-tm) RYr]
              RealAddDef (hol.r-new-def real+
                           [abs x real [abs y real
                             (hol-num.mk-real
                               [abs n nat (hol-num.mk-rat-add [app RepX N] [app RepY N])])]])
              RealMulDef (hol.r-new-def real*
                           [abs x real [abs y real
                             (hol-num.mk-real
                               [abs n nat (hol-num.mk-rat-mul [app RepX N] [app RepY N])])]])
              RealNegDef (hol.r-new-def real-neg
                           [abs x real
                             (hol-num.mk-real
                               [abs n nat (hol-num.mk-rat-neg [app RepX N])])])
              RealEqDef (hol.r-new-def real=
                          [abs x real [abs y real
                            (hol-num.mk-cauchy-eq RepX RepY)]])
           (do (hol-num.cache-put real-abs-rep AbsRep)
               (hol-num.cache-put real-rep-abs RepAbs)
               (hol-num.cache-put real-mk-def MkRealDef)
               (hol-num.cache-put real-add-def RealAddDef)
               (hol-num.cache-put real-mul-def RealMulDef)
               (hol-num.cache-put real-neg-def RealNegDef)
               (hol-num.cache-put real-eq-def RealEqDef)
               ok))))

\\ Conditional on H |- cauchy-seq Seq: proves H |- rep-real (mk-real Seq) = Seq
(define hol-num.prove-real-rep-mk
  Seq CauchyThm ->
    (let _ (hol-num.ensure-real)
         MkEq (hol-num.beta-apply-1 (hol-num.cache-get real-mk-def) Seq)
         Step1 (hol.hol-ap-term (hol-num.rep-real-tm) MkEq)
         RepAbsS (hol.r-inst [[[var r [fun nat rat]] Seq]] (hol-num.cache-get real-rep-abs))
         Step2 (hol.r-eq-mp RepAbsS CauchyThm)
      (hol.r-trans Step1 Step2)))

(define hol-num.ax-real-add
  A B ->
    (let _ (hol-num.ensure-real)
         RepA (hol-num.prove-real-rep-mk A (hol.r-assume (hol-num.mk-cauchy-seq A)))
         RepB (hol-num.prove-real-rep-mk B (hol.r-assume (hol-num.mk-cauchy-seq B)))
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get real-add-def)
                                      (hol-num.mk-real A)
                                      (hol-num.mk-real B))
         Body (hd (tl (hol.dest-eq (hol.thm-concl Unfold))))
         AbsBody (hd (tl (tl Body)))
         NName (hd (tl AbsBody))
         NTy (hd (tl (tl AbsBody)))
         NV [var NName NTy]
         TermA (hol.hol-ap-thm RepA NV)
         TermB (hol.hol-ap-thm RepB NV)
         SumEq (hol.hol-ap-term-2 (hol-num.rat-add-tm) TermA TermB)
         LamEq (hol.r-abs NV SumEq)
      (hol.r-trans Unfold (hol.hol-ap-term (hol-num.mk-real-tm) LamEq))))

(define hol-num.ax-real-mul
  A B ->
    (let _ (hol-num.ensure-real)
         RepA (hol-num.prove-real-rep-mk A (hol.r-assume (hol-num.mk-cauchy-seq A)))
         RepB (hol-num.prove-real-rep-mk B (hol.r-assume (hol-num.mk-cauchy-seq B)))
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get real-mul-def)
                                      (hol-num.mk-real A)
                                      (hol-num.mk-real B))
         Body (hd (tl (hol.dest-eq (hol.thm-concl Unfold))))
         AbsBody (hd (tl (tl Body)))
         NName (hd (tl AbsBody))
         NTy (hd (tl (tl AbsBody)))
         NV [var NName NTy]
         TermA (hol.hol-ap-thm RepA NV)
         TermB (hol.hol-ap-thm RepB NV)
         ProdEq (hol.hol-ap-term-2 (hol-num.rat-mul-tm) TermA TermB)
         LamEq (hol.r-abs NV ProdEq)
      (hol.r-trans Unfold (hol.hol-ap-term (hol-num.mk-real-tm) LamEq))))

(define hol-num.ax-real-neg
  A ->
    (let _ (hol-num.ensure-real)
         RepA (hol-num.prove-real-rep-mk A (hol.r-assume (hol-num.mk-cauchy-seq A)))
         Unfold (hol-num.beta-apply-1 (hol-num.cache-get real-neg-def)
                                      (hol-num.mk-real A))
         Body (hd (tl (hol.dest-eq (hol.thm-concl Unfold))))
         AbsBody (hd (tl (tl Body)))
         NName (hd (tl AbsBody))
         NTy (hd (tl (tl AbsBody)))
         NV [var NName NTy]
         TermA (hol.hol-ap-thm RepA NV)
         NegEq (hol.hol-ap-term (hol-num.rat-neg-tm) TermA)
         LamEq (hol.r-abs NV NegEq)
      (hol.r-trans Unfold (hol.hol-ap-term (hol-num.mk-real-tm) LamEq))))

(define hol-num.ax-real-eq
  A B ->
    (let _ (hol-num.ensure-real)
         RepA (hol-num.prove-real-rep-mk A (hol.r-assume (hol-num.mk-cauchy-seq A)))
         RepB (hol-num.prove-real-rep-mk B (hol.r-assume (hol-num.mk-cauchy-seq B)))
         Unfold (hol-num.beta-apply-2 (hol-num.cache-get real-eq-def)
                                      (hol-num.mk-real A)
                                      (hol-num.mk-real B))
         EqStep (hol.hol-ap-term-2 (hol-num.cauchy-eq-tm) RepA RepB)
      (hol.r-trans Unfold EqStep)))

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
         (let _ (hol-num.ensure-real)
              PairThms (hol-num.def-pair-type complex abs-c rep-c real (hol-num.real-zero))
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
