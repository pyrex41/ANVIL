\\ tools/hol-kernel.shen
\\ LCF-style HOL Light kernel in pure Shen with Morris-style closure-sealed
\\ theorems (zero leaked sentinels), lexical kernel state (defs/types/axioms/
\\ logic), conservative definitions with circularity and Cantor guards, derived
\\ classical logic (including derived r-disch and r-mp), strict Peano induction
\\ schema, tracked axioms, e-graph proof replay, and THORN Horn-clause replay.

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

(define hol.builtin-consts -> [= 0 suc + *])
(define hol.builtin-types -> [bool nat fun tyvar])

(define hol.ty-tyvars
  [tyvar N] -> [[tyvar N]]
  [fun A B] -> (hol.union-list (hol.ty-tyvars A) (hol.ty-tyvars B))
  _ -> [])

(define hol.ty-base-types
  [tyvar _] -> []
  [fun A B] -> (hol.union-list (hol.ty-base-types A) (hol.ty-base-types B))
  T -> [T])

(define hol.term-tyvars
  [var _ Ty] -> (hol.ty-tyvars Ty)
  [const _ Ty] -> (hol.ty-tyvars Ty)
  [app F X] -> (hol.union-list (hol.term-tyvars F) (hol.term-tyvars X))
  [abs _ Ty B] -> (hol.union-list (hol.ty-tyvars Ty) (hol.term-tyvars B)))

(define hol.term-consts
  [var _ _] -> []
  [const N _] -> [N]
  [app F X] -> (hol.union-list (hol.term-consts F) (hol.term-consts X))
  [abs _ _ B] -> (hol.term-consts B))

(define hol.term-types
  [var _ Ty] -> (hol.ty-base-types Ty)
  [const _ Ty] -> (hol.ty-base-types Ty)
  [app F X] -> (hol.union-list (hol.term-types F) (hol.term-types X))
  [abs _ Ty B] -> (hol.union-list (hol.ty-base-types Ty) (hol.term-types B)))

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

(define hol.fvars-list
  [] -> []
  [T | Ts] -> (hol.union-list (hol.fvars T) (hol.fvars-list Ts)))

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

\\ --- Logic Constant & Formula Builders ---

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

(define hol.true-tm  -> [const hol-true bool])
(define hol.false-tm -> [const hol-false bool])
(define hol.and-tm   -> [const conj [fun bool [fun bool bool]]])
(define hol.imp-tm   -> [const ==> [fun bool [fun bool bool]]])
(define hol.not-tm   -> [const ~ [fun bool bool]])
(define hol.forall-tm Ty -> [const ! [fun [fun Ty bool] bool]])

(define hol.mk-and
  A B ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
        [app [app (hol.and-tm) A] B]
        (error "hol.mk-and: arguments must have type bool")))

(define hol.dest-and
  [app [app [const conj _] A] B] -> [A B]
  Tm -> (error "hol.dest-and: not a conjunction: ~S" Tm))

(define hol.mk-imp
  A B ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
        [app [app (hol.imp-tm) A] B]
        (error "hol.mk-imp: arguments must have type bool")))

(define hol.dest-imp
  [app [app [const ==> _] A] B] -> [A B]
  Tm -> (error "hol.dest-imp: not an implication: ~S" Tm))

(define hol.mk-forall
  N Ty Body ->
    (if (= (hol.type-of Body) bool)
        [app (hol.forall-tm Ty) [abs N Ty Body]]
        (error "hol.mk-forall: body must have type bool")))

(define hol.dest-forall
  [app [const ! [fun [fun Ty bool] bool]] P] -> [Ty P]
  Tm -> (error "hol.dest-forall: not a universal quantification: ~S" Tm))

(define hol.mk-not
  A ->
    (if (= (hol.type-of A) bool)
        [app (hol.not-tm) A]
        (error "hol.mk-not: argument must have type bool")))

(define hol.dest-not
  [app [const ~ _] A] -> A
  Tm -> (error "hol.dest-not: not a negation: ~S" Tm))

(define hol.mk-exists
  N Ty Body ->
    (hol.mk-not (hol.mk-forall N Ty (hol.mk-not Body))))

\\ --- Natural Number Term Builders ---

(define hol.zero-tm -> [const 0 nat])
(define hol.suc-tm -> [const suc [fun nat nat]])
(define hol.add-tm -> [const + [fun nat [fun nat nat]]])
(define hol.mul-tm -> [const * [fun nat [fun nat nat]]])

(define hol.mk-suc N -> [app (hol.suc-tm) N])
(define hol.mk-add A B -> [app [app (hol.add-tm) A] B])
(define hol.mk-mul A B -> [app [app (hol.mul-tm) A] B])

\\ --- Theorem Helpers ---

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

(define hol.check-ty-subst
  [] -> ok
  [[[tyvar _] _] | Rest] -> (hol.check-ty-subst Rest)
  [Bad | _] -> (error "hol.r-inst-type: invalid type substitution entry ~S" Bad))

(define hol.every-bool?
  [] -> true
  [X | Xs] -> (and (= (hol.type-of X) bool) (hol.every-bool? Xs)))

\\ --- Sealed Trusted Core (Morris 1973 dynamic sealer + lexical state) ---
\\ Box, NoVal, State, MkThm, and OpenThm are strictly lexical and never exported.
\\   State[0] = defined constants (pre-seeded with hol.builtin-consts)
\\   State[1] = defined types     (pre-seeded with hol.builtin-types)
\\   State[2] = tracked axioms
\\   State[3] = cached classical logic theorems
\\ A theorem value is a zero-argument thunk that deposits [Hyps Concl] into
\\ the private Box and returns ok (no sentinel token is ever returned or passed
\\ to untrusted code). Box is always reset to NoVal on both normal and error
\\ exits. Forged lists, atoms, arbitrary thunks/closures, and calls with bogus
\\ arguments are all rejected.
\\ NOTE: In dynamic Shen, runtime closure sealing and lexical state are
\\ strictly stronger than bare [thm H C] lists and writable globals, but still
\\ weaker than ML static abstract module types.

(let Box (absvector 1)
     NoVal (/. X X)
     State (absvector 4)
     _ (address-> Box 0 NoVal)
     _ (address-> State 0 (hol.builtin-consts))
     _ (address-> State 1 (hol.builtin-types))
     _ (address-> State 2 [])
     _ (address-> State 3 [])
     MkThm (/. H C
             (let Pair [H C]
               (freeze (do (address-> Box 0 Pair) ok))))
     OpenThm (/. Th
               (trap-error
                 (do (address-> Box 0 NoVal)
                     (let _ (thaw Th)
                          Val (<-address Box 0)
                       (do (address-> Box 0 NoVal)
                           (if (not (= Val NoVal))
                               Val
                               (error "hol: invalid or forged theorem")))))
                 (/. E (do (address-> Box 0 NoVal)
                           (error "hol: invalid or forged theorem")))))
     RecordAxiom (/. Name
                   (let Axs (<-address State 2)
                     (if (element? Name Axs)
                         ok
                         (do (address-> State 2 [Name | Axs]) ok))))
     LogicGet (/. Key
                (let Hit (hol.assoc-pair Key (<-address State 3))
                  (if (empty? Hit) [] (hd (tl Hit)))))
     LogicPut (/. Key Val
                (address-> State 3 [[Key Val] | (<-address State 3)]))
     NewDef (/. Name Rhs
              (let Defs (<-address State 0)
                (cases (not (symbol? Name))
                         (error "hol.r-new-def: constant name must be a symbol")
                       (element? Name Defs)
                         (error "hol.r-new-def: constant ~A already defined or built-in" Name)
                       (element? Name (hol.term-consts Rhs))
                         (error "hol.r-new-def: circular definition of ~A" Name)
                       (not (empty? (hol.fvars Rhs)))
                         (error "hol.r-new-def: RHS must be a closed term")
                       (not (hol.subset? (hol.term-tyvars Rhs) (hol.ty-tyvars (hol.type-of Rhs))))
                         (error "hol.r-new-def: RHS contains type variable not in result type")
                       true
                         (let Ty (hol.type-of Rhs)
                              C [const Name Ty]
                           (do (address-> State 0 [Name | Defs])
                               (MkThm [] (hol.mk-eq C Rhs)))))))
     Refl (/. T (MkThm [] (hol.mk-eq T T)))
     MkComb (/. Th1 Th2
              (let P1 (OpenThm Th1)
                   P2 (OpenThm Th2)
                   FG (hol.dest-eq (hd (tl P1)))
                   XY (hol.dest-eq (hd (tl P2)))
                   Lhs (hol.mk-app (hd FG) (hd XY))
                   Rhs (hol.mk-app (hd (tl FG)) (hd (tl XY)))
                (MkThm (hol.union-hyps (hd P1) (hd P2))
                       (hol.mk-eq Lhs Rhs))))
     EqMp (/. Th1 Th2
            (let P1 (OpenThm Th1)
                 P2 (OpenThm Th2)
                 PQ (hol.dest-eq (hd (tl P1)))
              (if (hol.alpha-eq? (hd PQ) (hd (tl P2)))
                  (MkThm (hol.union-hyps (hd P1) (hd P2)) (hd (tl PQ)))
                  (error "hol.r-eq-mp: left-hand side does not match"))))
     Sym (/. Th
           (let LR (hol.dest-eq (hd (tl (OpenThm Th))))
                S (hd LR)
                EqC (hol.eq-const (hol.type-of S))
                EqEq (MkComb (Refl EqC) Th)
                Step (MkComb EqEq (Refl S))
             (EqMp Step (Refl S))))
     ProveTrue (/. TDef
                 (let Id [abs p bool [var p bool]]
                   (EqMp (Sym TDef) (Refl Id))))
     DefTrue (freeze
               (let Id [abs p bool [var p bool]]
                    TDef (NewDef hol-true (hol.mk-eq Id Id))
                    TThm (ProveTrue TDef)
                 (do (LogicPut t-def TDef)
                     (LogicPut t-thm TThm)
                     TDef)))
     DefAnd (freeze
              (let P [var p bool]
                   Q [var q bool]
                   F [var f [fun bool [fun bool bool]]]
                   TC (hol.true-tm)
                   Def (NewDef conj
                         [abs p bool [abs q bool
                           (hol.mk-eq [abs f [fun bool [fun bool bool]] [app [app F P] Q]]
                                      [abs f [fun bool [fun bool bool]] [app [app F TC] TC]])]])
                (do (LogicPut and-def Def)
                    Def)))
     DefImp (freeze
              (let P [var p bool]
                   Q [var q bool]
                   AndC (hol.and-tm)
                   Def (NewDef ==>
                         [abs p bool [abs q bool
                           (hol.mk-eq [app [app AndC P] Q] P)]])
                (do (LogicPut imp-def Def)
                    Def)))
     DefForall (freeze
                 (let ATy [tyvar tvar-a]
                      P [var pv [fun ATy bool]]
                      TC (hol.true-tm)
                      Def (NewDef !
                            [abs pv [fun ATy bool]
                              (hol.mk-eq P [abs x ATy TC])])
                   (do (LogicPut forall-def Def)
                       Def)))
     DefFalse (freeze
                (let ForallBool (hol.forall-tm bool)
                     Def (NewDef hol-false [app ForallBool [abs p bool [var p bool]]])
                  (do (LogicPut false-def Def)
                      Def)))
     DefNot (freeze
              (let P [var p bool]
                   ImpC (hol.imp-tm)
                   FC (hol.false-tm)
                   Def (NewDef ~
                         [abs p bool [app [app ImpC P] FC]])
                (do (LogicPut not-def Def)
                    Def)))
  (do
    \\ Read-only kernel state accessors (return immutable lists)
    (set hol.*fn-defined-consts* (freeze (<-address State 0)))
    (set hol.*fn-defined-types* (freeze (<-address State 1)))
    (set hol.*fn-axioms* (freeze (<-address State 2)))
    (set hol.*fn-logic-get* LogicGet)

    \\ Test-only reset (invalidates prior theorem definitions/assumptions)
    (set hol.*fn-reset-kernel-state*
      (freeze (do (address-> State 0 (hol.builtin-consts))
                  (address-> State 1 (hol.builtin-types))
                  (address-> State 2 [])
                  (address-> State 3 [])
                  ok)))

    \\ Theorem accessors
    (set hol.*fn-thm-hyps* (/. Th (hd (OpenThm Th))))
    (set hol.*fn-thm-concl* (/. Th (hd (tl (OpenThm Th)))))

    \\ 1. REFL: |- t = t
    (set hol.*fn-r-refl* Refl)

    \\ 2. TRANS: A1 |- s = t, A2 |- t = u  ==>  A1 u A2 |- s = u
    (set hol.*fn-r-trans*
      (/. Th1 Th2
        (let P1 (OpenThm Th1)
             P2 (OpenThm Th2)
             LR1 (hol.dest-eq (hd (tl P1)))
             LR2 (hol.dest-eq (hd (tl P2)))
          (if (hol.alpha-eq? (hd (tl LR1)) (hd LR2))
              (MkThm (hol.union-hyps (hd P1) (hd P2))
                     (hol.mk-eq (hd LR1) (hd (tl LR2))))
              (error "hol.r-trans: middle terms not alpha-equivalent")))))

    \\ 3. MK-COMB: A1 |- f = g, A2 |- x = y  ==>  A1 u A2 |- f x = g y
    (set hol.*fn-r-mk-comb* MkComb)

    \\ 4. ABS: A |- t1 = t2  ==>  A |- (\x. t1) = (\x. t2)  (x not free in A)
    (set hol.*fn-r-abs*
      (/. V Th
        (if (and (cons? V) (= (hd V) var))
            (let N (hd (tl V))
                 Ty (hd (tl (tl V)))
                 P (OpenThm Th)
                 H (hd P)
                 C (hd (tl P))
              (if (hol.some? (/. A (element? [var N Ty] (hol.fvars A))) H)
                  (error "hol.r-abs: variable free in assumptions")
                  (let LR (hol.dest-eq C)
                    (MkThm H (hol.mk-eq [abs N Ty (hd LR)] [abs N Ty (hd (tl LR))])))))
            (error "hol.r-abs: expected variable"))))

    \\ 5. BETA: |- (\x. t) x = t
    (set hol.*fn-r-beta*
      (/. Tm
        (if (and (cons? Tm) (= (hd Tm) app)
                 (cons? (hd (tl Tm))) (= (hd (hd (tl Tm))) abs)
                 (cons? (hd (tl (tl Tm)))) (= (hd (hd (tl (tl Tm)))) var)
                 (= (hd (tl (hd (tl Tm)))) (hd (tl (hd (tl (tl Tm))))))
                 (= (hd (tl (tl (hd (tl Tm))))) (hd (tl (tl (hd (tl (tl Tm))))))))
            (let N (hd (tl (hd (tl Tm))))
                 Ty (hd (tl (tl (hd (tl Tm)))))
                 B (hd (tl (tl (tl (hd (tl Tm))))))
              (MkThm [] (hol.mk-eq [app [abs N Ty B] [var N Ty]] B)))
            (error "hol.r-beta: expected (\\x. t) x"))))

    \\ 6. ASSUME: p |- p  (p : bool)
    (set hol.*fn-r-assume*
      (/. P
        (if (= (hol.type-of P) bool)
            (MkThm [P] P)
            (error "hol.r-assume: not a boolean term"))))

    \\ 7. EQ-MP: A1 |- p = q, A2 |- p  ==>  A1 u A2 |- q
    (set hol.*fn-r-eq-mp* EqMp)

    \\ 8. DEDUCT-ANTISYM: A1 |- p, A2 |- q  ==>  (A1-{q}) u (A2-{p}) |- p = q
    (set hol.*fn-r-deduct-antisym*
      (/. Th1 Th2
        (let P1 (OpenThm Th1)
             P2 (OpenThm Th2)
             H1 (hd P1)
             P (hd (tl P1))
             H2 (hd P2)
             Q (hd (tl P2))
          (MkThm (hol.union-hyps (hol.remove-hyp Q H1) (hol.remove-hyp P H2))
                 (hol.mk-eq P Q)))))

    \\ 9. INST: term substitution across hypotheses and conclusion
    (set hol.*fn-r-inst*
      (/. Sub Th
        (let _ (hol.check-subst Sub)
             P (OpenThm Th)
          (MkThm (map (/. A (hol.subst-term Sub A)) (hd P))
                 (hol.subst-term Sub (hd (tl P)))))))

    \\ 10. INST-TYPE: type-variable substitution across hypotheses and conclusion
    (set hol.*fn-r-inst-type*
      (/. Sub Th
        (let _ (hol.check-ty-subst Sub)
             P (OpenThm Th)
          (MkThm (map (/. A (hol.subst-term-ty Sub A)) (hd P))
                 (hol.subst-term-ty Sub (hd (tl P)))))))

    \\ Conservative Constant Definition
    (set hol.*fn-r-new-def* NewDef)

    \\ Conservative Type Definition (0-ary user types: closes Cantor exploit)
    (set hol.*fn-r-new-type-def*
      (/. TyName AbsName RepName InhabThm
        (let Types (<-address State 1)
             Defs (<-address State 0)
             Inhab (OpenThm InhabThm)
             InhabH (hd Inhab)
             Concl (hd (tl Inhab))
          (cases (not (and (symbol? TyName) (symbol? AbsName) (symbol? RepName)))
                   (error "hol.r-new-type-def: type, abs, and rep names must be symbols")
                 (element? TyName Types)
                   (error "hol.r-new-type-def: type ~A already defined or built-in" TyName)
                 (element? AbsName Defs)
                   (error "hol.r-new-type-def: constant ~A already defined or built-in" AbsName)
                 (element? RepName Defs)
                   (error "hol.r-new-type-def: constant ~A already defined or built-in" RepName)
                 (= AbsName RepName)
                   (error "hol.r-new-type-def: abs and rep names must be distinct")
                 (not (empty? InhabH))
                   (error "hol.r-new-type-def: non-emptiness theorem must have no hyps")
                 (not (= (hol.type-of Concl) bool))
                   (error "hol.r-new-type-def: conclusion must have type bool")
                 true
                   (if (and (cons? Concl) (= (hd Concl) app))
                       (let P (hd (tl Concl))
                            Witness (hd (tl (tl Concl)))
                            RepTy (hol.type-of Witness)
                            PConsts (hol.term-consts P)
                            PTypes (hol.term-types P)
                         (cases (not (empty? (hol.fvars P)))
                                  (error "hol.r-new-type-def: predicate must be a closed term")
                                (not (empty? (hol.ty-tyvars RepTy)))
                                  (error "hol.r-new-type-def: representation type must be monomorphic")
                                (not (empty? (hol.term-tyvars P)))
                                  (error "hol.r-new-type-def: predicate must not contain type variables")
                                (or (element? AbsName PConsts) (element? RepName PConsts))
                                  (error "hol.r-new-type-def: circular occurrence of abs/rep in predicate")
                                (or (element? TyName PTypes) (element? TyName (hol.ty-base-types RepTy)))
                                  (error "hol.r-new-type-def: circular occurrence of type ~A" TyName)
                                true
                                  (let AbsConst [const AbsName [fun RepTy TyName]]
                                       RepConst [const RepName [fun TyName RepTy]]
                                       A (hol.mk-var a TyName)
                                       R (hol.mk-var r RepTy)
                                       AbsRep (MkThm [] (hol.mk-eq [app AbsConst [app RepConst A]] A))
                                       RepAbs (MkThm [] (hol.mk-eq [app P R]
                                                                   (hol.mk-eq [app RepConst [app AbsConst R]] R)))
                                    (do (address-> State 1 [TyName | Types])
                                        (address-> State 0 [AbsName RepName | Defs])
                                        [AbsRep RepAbs]))))
                       (error "hol.r-new-type-def: expected conclusion of form (P witness)"))))))

    \\ Explicit Tracked Axiom Introduction (auditable via hol.axioms)
    (set hol.*fn-r-new-axiom*
      (/. Name Hyps Concl
        (cases (not (symbol? Name))
                 (error "hol.r-new-axiom: axiom name must be a symbol")
               (not (hol.every-bool? Hyps))
                 (error "hol.r-new-axiom: all hypotheses must have type bool")
               (not (= (hol.type-of Concl) bool))
                 (error "hol.r-new-axiom: conclusion must have type bool")
               true
                 (do (RecordAxiom Name)
                     (MkThm Hyps Concl)))))

    \\ Primitive Peano Induction Schema (for nat)
    (set hol.*fn-r-induct-nat*
      (/. Var BaseThm StepThm Target
        (let V (hol.mk-var Var nat)
             Z (hol.zero-tm)
             SV (hol.mk-suc V)
             BaseP (OpenThm BaseThm)
             StepP (OpenThm StepThm)
             BaseHyps (hd BaseP)
             StepHyps (hd StepP)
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
          (cases (not (hol.alpha-eq? (hd (tl BaseP)) P0))
                   (error "hol.r-induct-nat: base conclusion does not match P(0)")
                 (not (hol.alpha-eq? (hd (tl StepP)) PS))
                   (error "hol.r-induct-nat: step conclusion does not match P(S n)")
                 true
                   (MkThm [] (hol.subst-term [[V Target]] PN))))))

    \\ Classical logic definitions (stored in lexical State[3])
    (set hol.*fn-prove-true* ProveTrue)
    (set hol.*fn-def-true* DefTrue)
    (set hol.*fn-def-and* DefAnd)
    (set hol.*fn-def-imp* DefImp)
    (set hol.*fn-def-forall* DefForall)
    (set hol.*fn-def-false* DefFalse)
    (set hol.*fn-def-not* DefNot)
    (set hol.*fn-init-logic*
      (freeze (do
                (if (empty? (LogicGet t-def)) (thaw DefTrue) ok)
                (if (empty? (LogicGet and-def)) (thaw DefAnd) ok)
                (if (empty? (LogicGet imp-def)) (thaw DefImp) ok)
                (if (empty? (LogicGet forall-def)) (thaw DefForall) ok)
                (if (empty? (LogicGet false-def)) (thaw DefFalse) ok)
                (if (empty? (LogicGet not-def)) (thaw DefNot) ok)
                (<-address State 3))))
    ok))

\\ --- Public Read-Only State Accessors & Test Reset ---

(define hol.defined-consts -> (thaw (value hol.*fn-defined-consts*)))
(define hol.defined-types -> (thaw (value hol.*fn-defined-types*)))
(define hol.axioms -> (thaw (value hol.*fn-axioms*)))
(define hol.reset-kernel-state -> (thaw (value hol.*fn-reset-kernel-state*)))

\\ --- Public Kernel Accessors, 10 Primitive Rules, Definitions & Induction ---

(define hol.thm-hyps Th -> ((value hol.*fn-thm-hyps*) Th))
(define hol.thm-concl Th -> ((value hol.*fn-thm-concl*) Th))

(define hol.r-refl T -> ((value hol.*fn-r-refl*) T))
(define hol.r-trans Th1 Th2 -> ((value hol.*fn-r-trans*) Th1 Th2))
(define hol.r-mk-comb Th1 Th2 -> ((value hol.*fn-r-mk-comb*) Th1 Th2))
(define hol.r-abs V Th -> ((value hol.*fn-r-abs*) V Th))
(define hol.r-beta Tm -> ((value hol.*fn-r-beta*) Tm))
(define hol.r-assume P -> ((value hol.*fn-r-assume*) P))
(define hol.r-eq-mp Th1 Th2 -> ((value hol.*fn-r-eq-mp*) Th1 Th2))
(define hol.r-deduct-antisym Th1 Th2 -> ((value hol.*fn-r-deduct-antisym*) Th1 Th2))
(define hol.r-inst Sub Th -> ((value hol.*fn-r-inst*) Sub Th))
(define hol.r-inst-type Sub Th -> ((value hol.*fn-r-inst-type*) Sub Th))

(define hol.r-new-def Name Rhs -> ((value hol.*fn-r-new-def*) Name Rhs))
(define hol.r-new-type-def TyName AbsName RepName InhabThm ->
  ((value hol.*fn-r-new-type-def*) TyName AbsName RepName InhabThm))
(define hol.r-new-axiom Name Hyps Concl -> ((value hol.*fn-r-new-axiom*) Name Hyps Concl))
(define hol.r-induct-nat Var BaseThm StepThm Target ->
  ((value hol.*fn-r-induct-nat*) Var BaseThm StepThm Target))

\\ --- Derived Equality Rules ---

(define hol.hol-sym
  Th ->
    (let LR (hol.dest-eq (hol.thm-concl Th))
         S (hd LR)
         EqC (hol.eq-const (hol.type-of S))
         EqEq (hol.r-mk-comb (hol.r-refl EqC) Th)
         Step (hol.r-mk-comb EqEq (hol.r-refl S))
      (hol.r-eq-mp Step (hol.r-refl S))))

(define hol.hol-cong ThmF ThmX -> (hol.r-mk-comb ThmF ThmX))
(define hol.hol-ap-term F Thm -> (hol.r-mk-comb (hol.r-refl F) Thm))
(define hol.hol-ap-thm Thm X -> (hol.r-mk-comb Thm (hol.r-refl X)))
(define hol.hol-ap-term-2 F Thm1 Thm2 ->
  (hol.r-mk-comb (hol.r-mk-comb (hol.r-refl F) Thm1) Thm2))

(define hol.hol-beta-conv
  [app [abs N Ty B] Arg] ->
    (let Base (hol.r-beta [app [abs N Ty B] [var N Ty]])
      (if (= Arg [var N Ty])
          Base
          (hol.r-inst [[[var N Ty] Arg]] Base)))
  Tm -> (error "hol.hol-beta-conv: expected beta redex, got ~S" Tm))

\\ --- Classical Logic Definitions via r-new-def (zero extra axioms) ---

(define hol.logic-cache-get Key -> ((value hol.*fn-logic-get*) Key))
(define hol.prove-true TDef -> ((value hol.*fn-prove-true*) TDef))
(define hol.def-true -> (thaw (value hol.*fn-def-true*)))
(define hol.def-and -> (thaw (value hol.*fn-def-and*)))
(define hol.def-imp -> (thaw (value hol.*fn-def-imp*)))
(define hol.def-forall -> (thaw (value hol.*fn-def-forall*)))
(define hol.def-false -> (thaw (value hol.*fn-def-false*)))
(define hol.def-not -> (thaw (value hol.*fn-def-not*)))
(define hol.init-logic -> (thaw (value hol.*fn-init-logic*)))

(define hol.logic-truth
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get t-thm)))

(define hol.logic-and-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get and-def)))

(define hol.logic-imp-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get imp-def)))

(define hol.logic-forall-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get forall-def)))

(define hol.logic-false-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get false-def)))

(define hol.logic-not-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get not-def)))

(define hol.hol-eqt-intro
  Th -> (hol.r-deduct-antisym Th (hol.logic-truth)))

(define hol.hol-eqt-elim
  Th -> (hol.r-eq-mp (hol.hol-sym Th) (hol.logic-truth)))

\\ --- Derived Classical Logic Rules (100% from 10 primitives + definitions) ---

(define hol.conj-def-inst
  P Q ->
    (let AndDef (hol.logic-and-def)
         PV [var p bool]
         QV [var q bool]
         S1 (hol.hol-ap-thm AndDef PV)
         B1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1)))))
         S2 (hol.r-trans S1 B1)
         S3 (hol.hol-ap-thm S2 QV)
         B2 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3)))))
         Spec (hol.r-trans S3 B2)
      (hol.r-inst [[PV P] [QV Q]] Spec)))

(define hol.imp-def-inst
  P Q ->
    (let ImpDef (hol.logic-imp-def)
         PV [var p bool]
         QV [var q bool]
         S1 (hol.hol-ap-thm ImpDef PV)
         B1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1)))))
         S2 (hol.r-trans S1 B1)
         S3 (hol.hol-ap-thm S2 QV)
         B2 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3)))))
         Spec (hol.r-trans S3 B2)
      (hol.r-inst [[PV P] [QV Q]] Spec)))

(define hol.forall-def-inst
  P ->
    (let PTy (hol.type-of P)
         _ (if (and (cons? PTy) (= (hd PTy) fun) (= (hd (tl (tl PTy))) bool))
               ok
               (error "hol.forall-def-inst: predicate must have type A -> bool"))
         ATy (hd (tl PTy))
         InstTy (hol.r-inst-type [[[tyvar tvar-a] ATy]] (hol.logic-forall-def))
         S1 (hol.hol-ap-thm InstTy P)
         B1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1)))))
      (hol.r-trans S1 B1)))

\\ CONJ: A1 |- P, A2 |- Q  ==>  A1 u A2 |- conj P Q
(define hol.conj-intro
  Th1 Th2 ->
    (let P (hol.thm-concl Th1)
         Q (hol.thm-concl Th2)
         PeqT (hol.hol-eqt-intro Th1)
         QeqT (hol.hol-eqt-intro Th2)
         Avoid (hol.fvars-list (append (hol.thm-hyps Th1)
                                       (append (hol.thm-hyps Th2) [P Q])))
         FName (hol.fresh-name conj-f Avoid)
         FV [var FName [fun bool [fun bool bool]]]
         Step1 (hol.hol-ap-term-2 FV PeqT QeqT)
         Step2 (hol.r-abs FV Step1)
         Def (hol.conj-def-inst P Q)
      (hol.r-eq-mp (hol.hol-sym Def) Step2)))

\\ Reduce ((\f. f A1 A2) Sel) where Sel = (\p q. Body) to Body[p:=A1, q:=A2]
(define hol.hol-reduce-pair-sel
  Tm A2 ->
    (let B1 (hol.hol-beta-conv Tm)
         Rhs1 (hd (tl (hol.dest-eq (hol.thm-concl B1))))
         B2 (hol.hol-beta-conv (hd (tl Rhs1)))
         B2App (hol.hol-ap-thm B2 A2)
         B3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl B2App)))))
      (hol.r-trans B1 (hol.r-trans B2App B3))))

\\ CONJUNCT1: A |- conj P Q  ==>  A |- P
(define hol.conj-eliml
  Th ->
    (let PQ (hol.dest-and (hol.thm-concl Th))
         P (hd PQ)
         Q (hd (tl PQ))
         Def (hol.conj-def-inst P Q)
         Eq (hol.r-eq-mp Def Th)
         Avoid (hol.union-list (hol.fvars P) (hol.fvars Q))
         PName (hol.fresh-name sel-p Avoid)
         QName (hol.fresh-name sel-q [[var PName bool] | Avoid])
         Sel [abs PName bool [abs QName bool [var PName bool]]]
         AppSel (hol.hol-ap-thm Eq Sel)
         LR (hol.dest-eq (hol.thm-concl AppSel))
         LB (hol.hol-reduce-pair-sel (hd LR) Q)
         RB (hol.hol-reduce-pair-sel (hd (tl LR)) (hol.true-tm))
         PeqT (hol.r-trans (hol.hol-sym LB) (hol.r-trans AppSel RB))
      (hol.hol-eqt-elim PeqT)))

\\ CONJUNCT2: A |- conj P Q  ==>  A |- Q
(define hol.conj-elimr
  Th ->
    (let PQ (hol.dest-and (hol.thm-concl Th))
         P (hd PQ)
         Q (hd (tl PQ))
         Def (hol.conj-def-inst P Q)
         Eq (hol.r-eq-mp Def Th)
         Avoid (hol.union-list (hol.fvars P) (hol.fvars Q))
         PName (hol.fresh-name sel-p Avoid)
         QName (hol.fresh-name sel-q [[var PName bool] | Avoid])
         Sel [abs PName bool [abs QName bool [var QName bool]]]
         AppSel (hol.hol-ap-thm Eq Sel)
         LR (hol.dest-eq (hol.thm-concl AppSel))
         LB (hol.hol-reduce-pair-sel (hd LR) Q)
         RB (hol.hol-reduce-pair-sel (hd (tl LR)) (hol.true-tm))
         QeqT (hol.r-trans (hol.hol-sym LB) (hol.r-trans AppSel RB))
      (hol.hol-eqt-elim QeqT)))

\\ Derived DISCH: A, H |- B  ==>  H - {A} |- A ==> B
(define hol.r-disch
  A Th ->
    (let B (hol.thm-concl Th)
         _ (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
               ok
               (error "hol.r-disch: non-boolean formula"))
         ImpDef (hol.imp-def-inst A B)
         AssA (hol.r-assume A)
         ConjAB (hol.conj-intro AssA Th)
         ConjToA (hol.conj-eliml (hol.r-assume (hol.mk-and A B)))
         Eq (hol.r-deduct-antisym ConjAB ConjToA)
      (hol.r-eq-mp (hol.hol-sym ImpDef) Eq)))

\\ Derived MP: H1 |- A ==> B, H2 |- A'  ==>  H1 u H2 |- B  (alpha-eq A A')
(define hol.r-mp
  ThImp ThA ->
    (let AB (hol.dest-imp (hol.thm-concl ThImp))
         A (hd AB)
         B (hd (tl AB))
         ImpDef (hol.imp-def-inst A B)
         ConjEq (hol.r-eq-mp ImpDef ThImp)
         ConjAB (hol.r-eq-mp (hol.hol-sym ConjEq) ThA)
      (hol.conj-elimr ConjAB)))

\\ Derived GEN (forall-intro): H |- P  ==>  H |- ! (\x. P)  (x not free in H)
(define hol.forall-intro
  V Th ->
    (if (and (cons? V) (= (hd V) var))
        (let N (hd (tl V))
             Ty (hd (tl (tl V)))
             P (hol.thm-concl Th)
             _ (if (= (hol.type-of P) bool)
                   ok
                   (error "hol.forall-intro: conclusion must have type bool"))
             PeqT (hol.hol-eqt-intro Th)
             LamEq (hol.r-abs V PeqT)
             Def (hol.forall-def-inst [abs N Ty P])
          (hol.r-eq-mp (hol.hol-sym Def) LamEq))
        (error "hol.forall-intro: expected variable")))

\\ Derived SPEC (forall-elim): H |- ! P, t : A  ==>  H |- P t  (beta-reduced if P is abs)
(define hol.forall-elim
  Tm Th ->
    (let TyP (hol.dest-forall (hol.thm-concl Th))
         ATy (hd TyP)
         P (hd (tl TyP))
         _ (if (= (hol.type-of Tm) ATy)
               ok
               (error "hol.forall-elim: term type mismatch"))
         Def (hol.forall-def-inst P)
         Eq (hol.r-eq-mp Def Th)
         AppEq (hol.hol-ap-thm Eq Tm)
         BetaT (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl AppEq)))))
         PT (hol.hol-eqt-elim (hol.r-trans AppEq BetaT))
      (if (and (cons? P) (= (hd P) abs))
          (hol.r-eq-mp (hol.hol-beta-conv [app P Tm]) PT)
          PT)))

\\ Derived EFQ (ex falso quodlibet): H |- hol-false, p : bool  ==>  H |- p
(define hol.efq
  ThFalse Target ->
    (if (= (hol.type-of Target) bool)
        (let FalseDef (hol.logic-false-def)
             AllP (hol.r-eq-mp FalseDef ThFalse)
          (hol.forall-elim Target AllP))
        (error "hol.efq: target must have type bool")))

(define hol.not-def-inst
  A ->
    (let Def (hol.hol-ap-thm (hol.logic-not-def) A)
         B (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl Def)))))
      (hol.r-trans Def B)))

\\ Derived NOT-INTRO: H |- A ==> hol-false  ==>  H |- ~ A
(define hol.not-intro
  ThImp ->
    (let AB (hol.dest-imp (hol.thm-concl ThImp))
         A (hd AB)
         F (hd (tl AB))
         _ (if (hol.alpha-eq? F (hol.false-tm))
               ok
               (error "hol.not-intro: consequent must be hol-false"))
      (hol.r-eq-mp (hol.hol-sym (hol.not-def-inst A)) ThImp)))

\\ Derived NOT-ELIM: H1 |- ~ A, H2 |- A  ==>  H1 u H2 |- hol-false
(define hol.not-elim
  ThNot ThA ->
    (let A (hol.dest-not (hol.thm-concl ThNot))
      (hol.r-mp (hol.r-eq-mp (hol.not-def-inst A) ThNot) ThA)))

\\ Derived EXISTS-INTRO: ExTm = ~ (! (\x. ~ Body)), H |- Body[x := Witness] ==> H |- ExTm
(define hol.exists-intro
  ExTm Witness Th ->
    (let Inner (hol.dest-not ExTm)
         TyP (hol.dest-forall Inner)
         ATy (hd TyP)
         _ (if (= (hol.type-of Witness) ATy)
               ok
               (error "hol.exists-intro: witness type mismatch"))
         AllAss (hol.r-assume Inner)
         SpecW (hol.forall-elim Witness AllAss)
         Bot (hol.not-elim SpecW Th)
         Imp (hol.r-disch Inner Bot)
      (hol.not-intro Imp)))

\\ --- Peano Arithmetic Axioms (explicitly tracked in hol.axioms) & Derived Lemmas ---

(define hol.ax-add-zero
  N -> (hol.r-new-axiom peano-add-zero []
         (hol.mk-eq (hol.mk-add (hol.zero-tm) N) N)))

(define hol.ax-add-suc
  M N -> (hol.r-new-axiom peano-add-suc []
           (hol.mk-eq (hol.mk-add (hol.mk-suc M) N) (hol.mk-suc (hol.mk-add M N)))))

(define hol.ax-mul-zero
  N -> (hol.r-new-axiom peano-mul-zero []
         (hol.mk-eq (hol.mk-mul (hol.zero-tm) N) (hol.zero-tm))))

(define hol.ax-mul-suc
  M N -> (hol.r-new-axiom peano-mul-suc []
           (hol.mk-eq (hol.mk-mul (hol.mk-suc M) N) (hol.mk-add N (hol.mk-mul M N)))))

(define hol.ax-suc-neq-zero
  N -> (hol.r-new-axiom peano-suc-neq-zero []
         (hol.mk-not (hol.mk-eq (hol.mk-suc N) (hol.zero-tm)))))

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

(define hol.prove-add-assoc
  A B C ->
    (let Avoid (hol.fvars-list [A B C])
         VName (hol.fresh-name ind-a Avoid)
         K (hol.mk-var VName nat)
         B1 (hol.hol-ap-term-2 (hol.add-tm) (hol.ax-add-zero B) (hol.r-refl C))
         B2 (hol.hol-sym (hol.ax-add-zero (hol.mk-add B C)))
         Base (hol.r-trans B1 B2)
         IH (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add K B) C)
                                     (hol.mk-add K (hol.mk-add B C))))
         S1 (hol.hol-ap-term-2 (hol.add-tm) (hol.ax-add-suc K B) (hol.r-refl C))
         S2 (hol.ax-add-suc (hol.mk-add K B) C)
         S3 (hol.hol-ap-term (hol.suc-tm) IH)
         S4 (hol.hol-sym (hol.ax-add-suc K (hol.mk-add B C)))
         Step (hol.r-trans (hol.r-trans (hol.r-trans S1 S2) S3) S4)
      (hol.r-induct-nat VName Base Step A)))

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
  Env [fact Id Thm] -> (let _ (hol.thm-concl Thm) [[Id Thm] | Env])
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
