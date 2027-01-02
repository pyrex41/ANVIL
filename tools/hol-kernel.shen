\\ tools/hol-kernel.shen
\\ LCF-style HOL Light kernel in pure Shen with Morris-style closure-sealed
\\ theorems (zero leaked sentinels), lexical kernel state (defs/types/axioms/
\\ logic), conservative definitions with circularity and Cantor guards, derived
\\ classical logic (including derived r-disch and r-mp), conservative ind -> nat
\\ construction (infinity + select axioms, zero Peano axioms), derived
\\ Peano induction and arithmetic theorems, tracked axioms, e-graph proof
\\ replay, and THORN Horn-clause replay.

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
\\ Types: a name such as bool, [fun A B], [tyvar Name], or [Op A1 ... An]
\\ Terms: [var Name Ty] | [const Name Ty] | [app F X] | [abs Name Ty Body]

(define hol.builtin-consts -> [= @])
(define hol.builtin-types -> [bool ind fun tyvar])

(define hol.ty-tyvars
  [tyvar N] -> [[tyvar N]]
  [_ | Args] -> (hol.tys-tyvars Args)
  _ -> [])

(define hol.tys-tyvars
  [] -> []
  [T | Ts] -> (hol.union-list (hol.ty-tyvars T) (hol.tys-tyvars Ts)))

(define hol.ty-base-types
  [tyvar _] -> []
  [fun A B] -> (hol.union-list (hol.ty-base-types A) (hol.ty-base-types B))
  [Op | Args] -> (hol.union-list [Op] (hol.tys-base-types Args))
  T -> [T])

(define hol.tys-base-types
  [] -> []
  [T | Ts] -> (hol.union-list (hol.ty-base-types T) (hol.tys-base-types Ts)))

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
    \\ Keep only what occurs free here, so that the fresh name below, which
    \\ avoids the free variables of B, cannot be one that is replaced.
    (let Free (hol.fvars B)
         Filtered (hol.filter-list (/. P (and (not (= (hd P) [var N Ty]))
                                              (element? (hd P) Free)))
                                   Sub)
      (if (empty? Filtered)
          [abs N Ty B]
          (let FreeInRange (hol.subst-range-fvars Filtered)
            (if (element? [var N Ty] FreeInRange)
                (let N2 (hol.fresh-name N (hol.union-list FreeInRange Free))
                     B2 (hol.subst-term [[[var N Ty] [var N2 Ty]]] B)
                  [abs N2 Ty (hol.subst-term Filtered B2)])
                [abs N Ty (hol.subst-term Filtered B)])))))

(define hol.subst-type
  Sub [tyvar N] ->
    (let Hit (hol.assoc-pair [tyvar N] Sub)
      (if (empty? Hit) [tyvar N] (hd (tl Hit))))
  Sub [fun A B] -> [fun (hol.subst-type Sub A) (hol.subst-type Sub B)]
  Sub [Op | Args] -> [Op | (map (/. A (hol.subst-type Sub A)) Args)]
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
  T T -> true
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
  [app [app [const = [fun Ty [fun Ty bool]]] L] R] -> [L R]
  Tm -> (error "hol.dest-eq: not an equality: ~S" Tm))

\\ [Type Left Right]. What a theorem says is well typed, so the type that its =
\\ has is the type of both sides, and need not be worked out again.
(define hol.eq-parts
  [app [app [const = [fun Ty [fun Ty bool]]] L] R] -> [Ty L R]
  Tm -> (error "hol.dest-eq: not an equality: ~S" Tm))

\\ L = R for sides that are known to have the type Ty.
(define hol.eq-at
  Ty L R -> [app [app (hol.eq-const Ty) L] R])

\\ From the parts of f = g and x = y, f x = g y.
(define hol.eq-comb
  [[fun Ty Res] F G] [Ty X Y] -> (hol.eq-at Res [app F X] [app G Y])
  [FT | _] [XT | _] -> (error "hol.type-of: ill-typed application ~S to ~S" FT XT))

(define hol.true-tm  -> [const hol-true bool])
(define hol.false-tm -> [const hol-false bool])
(define hol.and-tm   -> [const conj [fun bool [fun bool bool]]])
(define hol.or-tm    -> [const disj [fun bool [fun bool bool]]])
(define hol.imp-tm   -> [const ==> [fun bool [fun bool bool]]])
(define hol.not-tm   -> [const ~ [fun bool bool]])
(define hol.forall-tm Ty -> [const ! [fun [fun Ty bool] bool]])
(define hol.select-tm Ty -> [const @ [fun [fun Ty bool] Ty]])

(define hol.mk-and
  A B ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
        [app [app (hol.and-tm) A] B]
        (error "hol.mk-and: arguments must have type bool")))

(define hol.dest-and
  [app [app [const conj _] A] B] -> [A B]
  Tm -> (error "hol.dest-and: not a conjunction: ~S" Tm))

(define hol.mk-or
  A B ->
    (if (and (= (hol.type-of A) bool) (= (hol.type-of B) bool))
        [app [app (hol.or-tm) A] B]
        (error "hol.mk-or: arguments must have type bool")))

(define hol.dest-or
  [app [app [const disj _] A] B] -> [A B]
  Tm -> (error "hol.dest-or: not a disjunction: ~S" Tm))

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

(define hol.mk-select
  N Ty Body ->
    (if (= (hol.type-of Body) bool)
        [app (hol.select-tm Ty) [abs N Ty Body]]
        (error "hol.mk-select: body must have type bool")))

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
  Xs [] -> Xs
  Xs Xs -> Xs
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

\\ --- Definition Dependencies ---
\\ A definition may mention names that have no definition yet. That is sound only
\\ while the definitions stay acyclic, so the kernel records what each one uses.
\\ A node is [const Name] or [type Name]; an entry is [Node Nodes].

(define hol.term-deps
  Tm -> (append (map (/. N [const N]) (hol.term-consts Tm))
                (map (/. N [type N]) (hol.term-types Tm))))

\\ Does any node of Todo lead to a node of Goals?
(define hol.reaches?
  _ _ [] _ -> false
  Goals Deps [N | Todo] Seen ->
    (cases (element? N Goals) true
           (element? N Seen) (hol.reaches? Goals Deps Todo Seen)
           true (let Hit (hol.assoc-pair N Deps)
                  (hol.reaches? Goals Deps
                                (if (empty? Hit) Todo (append (hd (tl Hit)) Todo))
                                [N | Seen]))))

\\ Would a definition of N that uses Uses be circular? Not if nothing uses N.
(define hol.circular?
  N Deps Uses -> (and (or (element? N Uses) (hol.some? (/. D (element? N (hd (tl D)))) Deps))
                      (hol.reaches? [N] Deps Uses [])))

(define hol.distinct?
  [] -> true
  [X | Xs] -> (and (not (element? X Xs)) (hol.distinct? Xs)))

(define hol.tyvar?
  [tyvar N] -> (symbol? N)
  _ -> false)

\\ --- Sealed Trusted Core (Morris 1973 dynamic sealer + lexical state) ---
\\ Box, NoVal, State, MkThm, and OpenThm are strictly lexical and never exported.
\\   State[0] = defined constants (pre-seeded with hol.builtin-consts)
\\   State[1] = defined types     (pre-seeded with hol.builtin-types)
\\   State[2] = tracked axioms
\\   State[3] = cached classical logic theorems
\\   State[4] = kernel reset epoch counter
\\   State[5] = what each definition depends on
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
     State (absvector 6)
     _ (address-> Box 0 NoVal)
     _ (address-> State 0 (hol.builtin-consts))
     _ (address-> State 1 (hol.builtin-types))
     _ (address-> State 2 [])
     _ (address-> State 3 [])
     _ (address-> State 4 0)
     _ (address-> State 5 [])
     \\ A theorem opens only in the epoch that made it.
     MkThm (/. H C
             (let Pair [H C]
                  Epoch (<-address State 4)
               (freeze (if (= Epoch (<-address State 4))
                           (do (address-> Box 0 Pair) ok)
                           ok))))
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
                (cases (not (or (symbol? Name) (= Name 0)))
                         (error "hol.r-new-def: constant name must be a symbol")
                       (element? Name Defs)
                         (error "hol.r-new-def: constant ~A already defined or built-in" Name)
                       (hol.circular? [const Name] (<-address State 5) (hol.term-deps Rhs))
                         (error "hol.r-new-def: circular definition of ~A" Name)
                       (not (empty? (hol.fvars Rhs)))
                         (error "hol.r-new-def: RHS must be a closed term")
                       (not (hol.subset? (hol.term-tyvars Rhs) (hol.ty-tyvars (hol.type-of Rhs))))
                         (error "hol.r-new-def: RHS contains type variable not in result type")
                       true
                         (let Ty (hol.type-of Rhs)
                              C [const Name Ty]
                           (do (address-> State 0 [Name | Defs])
                               (address-> State 5 [[[const Name] (hol.term-deps Rhs)]
                                                   | (<-address State 5)])
                               (MkThm [] (hol.mk-eq C Rhs)))))))
     Refl (/. T (MkThm [] (hol.eq-at (hol.type-of T) T T)))
     MkComb (/. Th1 Th2
              (let P1 (OpenThm Th1)
                   P2 (OpenThm Th2)
                (MkThm (hol.union-hyps (hd P1) (hd P2))
                       (hol.eq-comb (hol.eq-parts (hd (tl P1))) (hol.eq-parts (hd (tl P2)))))))
     EqMp (/. Th1 Th2
            (let P1 (OpenThm Th1)
                 P2 (OpenThm Th2)
                 PQ (hol.dest-eq (hd (tl P1)))
              (if (hol.alpha-eq? (hd PQ) (hd (tl P2)))
                  (MkThm (hol.union-hyps (hd P1) (hd P2)) (hd (tl PQ)))
                  (error "hol.r-eq-mp: left-hand side does not match"))))
     Sym (/. Th
           (let LR (hol.eq-parts (hd (tl (OpenThm Th))))
                S (hd (tl LR))
                EqC (hol.eq-const (hd LR))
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
     DefOr (freeze
             (let P [var p bool]
                  Q [var q bool]
                  R [var r bool]
                  Def (NewDef disj
                        [abs p bool [abs q bool
                          (hol.mk-forall r bool
                            (hol.mk-imp (hol.mk-imp P R)
                                        (hol.mk-imp (hol.mk-imp Q R) R)))]])
               (do (LogicPut or-def Def)
                   Def)))
     AxSelect (freeze
                (let Cached (LogicGet select-ax)
                  (if (not (empty? Cached))
                      Cached
                      (let ATy [tyvar tvar-a]
                           P [var p [fun ATy bool]]
                           X [var x ATy]
                           SelP [app (hol.select-tm ATy) P]
                           Formula (hol.mk-forall p [fun ATy bool]
                                     (hol.mk-forall x ATy
                                       (hol.mk-imp [app P X] [app P SelP])))
                           Th (MkThm [] Formula)
                        (do (RecordAxiom select)
                            (LogicPut select-ax Th)
                            Th)))))
     AxEta (freeze
             (let Cached (LogicGet eta-ax)
               (if (not (empty? Cached))
                   Cached
                   (let FTy [fun [tyvar tvar-a] [tyvar tvar-b]]
                        F [var f FTy]
                        X [var x [tyvar tvar-a]]
                        Th (MkThm [] (hol.mk-forall f FTy
                                       (hol.mk-eq [abs x [tyvar tvar-a] [app F X]] F)))
                     (do (RecordAxiom eta)
                         (LogicPut eta-ax Th)
                         Th)))))
     AxInfinity (freeze
                  (let Cached (LogicGet infinity-ax)
                    (if (not (empty? Cached))
                        Cached
                        (let FTy [fun ind ind]
                             F [var f FTy]
                             X [var x ind]
                             Y [var y ind]
                             OneOne (hol.mk-forall x ind
                                      (hol.mk-forall y ind
                                        (hol.mk-imp (hol.mk-eq [app F X] [app F Y])
                                                    (hol.mk-eq X Y))))
                             Onto (hol.mk-forall y ind
                                    (hol.mk-exists x ind
                                      (hol.mk-eq [app F X] Y)))
                             Formula (hol.mk-exists f FTy
                                       (hol.mk-and OneOne (hol.mk-not Onto)))
                             Th (MkThm [] Formula)
                          (do (RecordAxiom infinity)
                              (LogicPut infinity-ax Th)
                              Th)))))
  (do
    \\ Read-only kernel state accessors (return immutable lists)
    (set hol.*fn-defined-consts* (freeze (<-address State 0)))
    (set hol.*fn-defined-types* (freeze (<-address State 1)))
    (set hol.*fn-axioms* (freeze (<-address State 2)))
    (set hol.*fn-logic-get* LogicGet)
    (set hol.*fn-kernel-epoch* (freeze (<-address State 4)))

    \\ Test-only reset (invalidates prior theorem definitions/assumptions)
    (set hol.*fn-reset-kernel-state*
      (freeze (do (address-> State 0 (hol.builtin-consts))
                  (address-> State 1 (hol.builtin-types))
                  (address-> State 2 [])
                  (address-> State 3 [])
                  (address-> State 5 [])
                  (address-> State 4 (+ (<-address State 4) 1))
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
             LR1 (hol.eq-parts (hd (tl P1)))
             LR2 (hol.eq-parts (hd (tl P2)))
          (if (hol.alpha-eq? (hd (tl (tl LR1))) (hd (tl LR2)))
              (MkThm (hol.union-hyps (hd P1) (hd P2))
                     (hol.eq-at (hd LR1) (hd (tl LR1)) (hd (tl (tl LR2)))))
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
                  (let LR (hol.eq-parts C)
                    (MkThm H (hol.eq-at [fun Ty (hd LR)] [abs N Ty (hd (tl LR))] [abs N Ty (hd (tl (tl LR)))])))))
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
                 (hol.eq-at bool P Q)))))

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

    \\ Conservative Type Definition. TyVars are the parameters of the new type,
    \\ and must cover every type variable of the predicate.
    (set hol.*fn-r-new-type-op*
      (/. TyName TyVars AbsName RepName InhabThm
        (let Types (<-address State 1)
             Defs (<-address State 0)
             Inhab (OpenThm InhabThm)
             InhabH (hd Inhab)
             Concl (hd (tl Inhab))
          (cases (not (and (symbol? TyName) (symbol? AbsName) (symbol? RepName)))
                   (error "hol.r-new-type-def: type, abs, and rep names must be symbols")
                 (not (and (hol.distinct? TyVars)
                           (not (hol.some? (/. V (not (hol.tyvar? V))) TyVars))))
                   (error "hol.r-new-type-def: parameters must be distinct type variables")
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
                            Deps (hol.term-deps P)
                            New [[type TyName] [const AbsName] [const RepName]]
                            NewTy (if (empty? TyVars) TyName [TyName | TyVars])
                         (cases (not (empty? (hol.fvars P)))
                                  (error "hol.r-new-type-def: predicate must be a closed term")
                                (not (hol.subset? (hol.union-list (hol.term-tyvars P)
                                                                  (hol.ty-tyvars RepTy))
                                                  TyVars))
                                  (error "hol.r-new-type-def: predicate has a type variable that is not a parameter")
                                (hol.reaches? New (<-address State 5) Deps [])
                                  (error "hol.r-new-type-def: circular definition of type ~A" TyName)
                                true
                                  (let AbsConst [const AbsName [fun RepTy NewTy]]
                                       RepConst [const RepName [fun NewTy RepTy]]
                                       A (hol.mk-var a NewTy)
                                       R (hol.mk-var r RepTy)
                                       AbsRep (MkThm [] (hol.mk-eq [app AbsConst [app RepConst A]] A))
                                       RepAbs (MkThm [] (hol.mk-eq [app P R]
                                                                   (hol.mk-eq [app RepConst [app AbsConst R]] R)))
                                    (do (address-> State 1 [TyName | Types])
                                        (address-> State 0 [AbsName RepName | Defs])
                                        (address-> State 5
                                          (append (map (/. N [N Deps]) New)
                                                  (<-address State 5)))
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

    \\ Classical logic definitions & foundational axioms (stored in lexical State[3])
    (set hol.*fn-prove-true* ProveTrue)
    (set hol.*fn-def-true* DefTrue)
    (set hol.*fn-def-and* DefAnd)
    (set hol.*fn-def-imp* DefImp)
    (set hol.*fn-def-forall* DefForall)
    (set hol.*fn-def-false* DefFalse)
    (set hol.*fn-def-not* DefNot)
    (set hol.*fn-def-or* DefOr)
    (set hol.*fn-ax-select* AxSelect)
    (set hol.*fn-ax-infinity* AxInfinity)
    (set hol.*fn-ax-eta* AxEta)
    (set hol.*fn-init-logic*
      (freeze (do
                (if (empty? (LogicGet t-def)) (thaw DefTrue) ok)
                (if (empty? (LogicGet and-def)) (thaw DefAnd) ok)
                (if (empty? (LogicGet imp-def)) (thaw DefImp) ok)
                (if (empty? (LogicGet forall-def)) (thaw DefForall) ok)
                (if (empty? (LogicGet false-def)) (thaw DefFalse) ok)
                (if (empty? (LogicGet not-def)) (thaw DefNot) ok)
                (if (empty? (LogicGet or-def)) (thaw DefOr) ok)
                (<-address State 3))))
    ok))

\\ --- Public Read-Only State Accessors & Test Reset ---

(define hol.defined-consts -> (thaw (value hol.*fn-defined-consts*)))
(define hol.defined-types -> (thaw (value hol.*fn-defined-types*)))
(define hol.axioms -> (thaw (value hol.*fn-axioms*)))
(define hol.kernel-epoch -> (thaw (value hol.*fn-kernel-epoch*)))
(define hol.reset-kernel-state -> (thaw (value hol.*fn-reset-kernel-state*)))

\\ --- Public Kernel Accessors, 10 Primitive Rules & Conservative Definitions ---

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
(define hol.r-new-type-op TyName TyVars AbsName RepName InhabThm ->
  ((value hol.*fn-r-new-type-op*) TyName TyVars AbsName RepName InhabThm))
(define hol.r-new-type-def TyName AbsName RepName InhabThm ->
  (hol.r-new-type-op TyName [] AbsName RepName InhabThm))
(define hol.r-new-axiom Name Hyps Concl -> ((value hol.*fn-r-new-axiom*) Name Hyps Concl))

\\ --- Derived Equality Rules ---

(define hol.hol-sym
  Th ->
    (let LR (hol.eq-parts (hol.thm-concl Th))
         S (hd (tl LR))
         EqC (hol.eq-const (hd LR))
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
(define hol.def-or -> (thaw (value hol.*fn-def-or*)))
(define hol.init-logic -> (thaw (value hol.*fn-init-logic*)))

(define hol.select-axiom
  -> (let _ (hol.init-logic)
       (thaw (value hol.*fn-ax-select*))))

\\ |- !f. (\x. f x) = f, needed only for extensional equality of functions.
(define hol.eta-axiom
  -> (let _ (hol.init-logic)
       (thaw (value hol.*fn-ax-eta*))))

(define hol.infinity-axiom
  -> (let _ (hol.init-logic)
       (thaw (value hol.*fn-ax-infinity*))))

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

(define hol.logic-or-def
  -> (let _ (hol.init-logic)
       (hol.logic-cache-get or-def)))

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

\\ --- Disjunction, Diaconescu Classical Logic & Hilbert Choice Rules ---

(define hol.or-def-inst
  P Q ->
    (let OrDef (hol.logic-or-def)
         PV [var p bool]
         QV [var q bool]
         S1 (hol.hol-ap-thm OrDef PV)
         B1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1)))))
         S2 (hol.r-trans S1 B1)
         S3 (hol.hol-ap-thm S2 QV)
         B2 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3)))))
         Spec (hol.r-trans S3 B2)
      (hol.r-inst [[PV P] [QV Q]] Spec)))

\\ OR-INTRO1: H |- P, Q : bool ==> H |- disj P Q
(define hol.or-introl
  ThP Q ->
    (let P (hol.thm-concl ThP)
         Avoid (hol.fvars-list (append (hol.thm-hyps ThP) [P Q]))
         RN (hol.fresh-name or-r Avoid)
         RV [var RN bool]
         PR (hol.mk-imp P RV)
         QR (hol.mk-imp Q RV)
         Imp1 (hol.r-disch PR (hol.r-mp (hol.r-assume PR) ThP))
         Imp2 (hol.r-disch QR (hol.r-mp (hol.r-assume PR) ThP))
         D1 (hol.r-disch PR (hol.r-disch QR (hol.r-mp (hol.r-assume PR) ThP)))
         AllR (hol.forall-intro RV D1)
      (hol.r-eq-mp (hol.hol-sym (hol.or-def-inst P Q)) AllR)))

\\ OR-INTRO2: P : bool, H |- Q ==> H |- disj P Q
(define hol.or-intror
  P ThQ ->
    (let Q (hol.thm-concl ThQ)
         Avoid (hol.fvars-list (append (hol.thm-hyps ThQ) [P Q]))
         RN (hol.fresh-name or-r Avoid)
         RV [var RN bool]
         PR (hol.mk-imp P RV)
         QR (hol.mk-imp Q RV)
         D1 (hol.r-disch PR (hol.r-disch QR (hol.r-mp (hol.r-assume QR) ThQ)))
         AllR (hol.forall-intro RV D1)
      (hol.r-eq-mp (hol.hol-sym (hol.or-def-inst P Q)) AllR)))

\\ OR-ELIM: H1 |- disj P Q, H2 |- P ==> C, H3 |- Q ==> C ==> H1 u H2 u H3 |- C
(define hol.or-elim
  ThOr ImpP ImpQ ->
    (let PQ (hol.dest-or (hol.thm-concl ThOr))
         P (hd PQ)
         Q (hd (tl PQ))
         C (hd (tl (hol.dest-imp (hol.thm-concl ImpP))))
         AllR (hol.r-eq-mp (hol.or-def-inst P Q) ThOr)
         SpecC (hol.forall-elim C AllR)
      (hol.r-mp (hol.r-mp SpecC ImpP) ImpQ)))

\\ SELECT-AX-INST: P : A -> bool, X : A ==> |- P X ==> P (@ P)
(define hol.select-ax-inst
  P X ->
    (let PTy (hol.type-of P)
         ATy (hd (tl PTy))
         _ (if (= (hol.type-of X) ATy)
               ok
               (error "hol.select-ax-inst: term type mismatch"))
         InstTy (hol.r-inst-type [[[tyvar tvar-a] ATy]] (hol.select-axiom))
         S1 (hol.forall-elim P InstTy)
      (hol.forall-elim X S1)))

\\ Diaconescu's theorem (using SELECT_AX + prop extensionality + xi; NO ETA_AX):
\\ |- disj P (~ P)
(define hol.prove-lem
  P ->
    (let _ (if (= (hol.type-of P) bool)
               ok
               (error "hol.prove-lem: formula must have type bool"))
         T (hol.true-tm)
         F (hol.false-tm)
         XN (hol.fresh-name d-x (hol.fvars P))
         XV [var XN bool]
         U [abs XN bool (hol.mk-or (hol.mk-eq XV T) P)]
         V [abs XN bool (hol.mk-or (hol.mk-eq XV F) P)]
         SelU [app (hol.select-tm bool) U]
         SelV [app (hol.select-tm bool) V]
         \\ |- u T and |- v F
         UT (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app U T]))
                         (hol.or-introl (hol.r-refl T) P))
         VF (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app V F]))
                         (hol.or-introl (hol.r-refl F) P))
         \\ |- u (@ u) = (SelU = T \/ P)  and  |- v (@ v) = (SelV = F \/ P)
         DisjU (hol.r-eq-mp (hol.hol-beta-conv [app U SelU])
                            (hol.r-mp (hol.select-ax-inst U T) UT))
         DisjV (hol.r-eq-mp (hol.hol-beta-conv [app V SelV])
                            (hol.r-mp (hol.select-ax-inst V F) VF))
         Goal (hol.mk-or P (hol.mk-not P))
         \\ Under hypotheses P, prove U = V
         AssP (hol.r-assume P)
         UX (hol.or-intror (hol.mk-eq XV T) AssP)
         VX (hol.or-intror (hol.mk-eq XV F) AssP)
         UXeqVX (hol.r-trans (hol.hol-eqt-intro UX) (hol.hol-sym (hol.hol-eqt-intro VX)))
         UeqV (hol.r-abs XV UXeqVX)
         SelEq (hol.hol-ap-term (hol.select-tm bool) UeqV)
         \\ Under SelU = T and SelV = F, prove ~P
         EqUT (hol.r-assume (hol.mk-eq SelU T))
         EqVF (hol.r-assume (hol.mk-eq SelV F))
         TeqF (hol.r-trans (hol.hol-sym EqUT) (hol.r-trans SelEq EqVF))
         Bot (hol.r-eq-mp TeqF (hol.logic-truth))
         NotP (hol.not-intro (hol.r-disch P Bot))
         BranchFF (hol.or-intror P NotP)
         \\ Case split on DisjV
         ImpP (hol.r-disch P (hol.or-introl (hol.r-assume P) (hol.mk-not P)))
         ImpVF (hol.r-disch (hol.mk-eq SelV F) BranchFF)
         BranchT (hol.or-elim DisjV ImpVF ImpP)
         \\ Case split on DisjU
         ImpUT (hol.r-disch (hol.mk-eq SelU T) BranchT)
      (hol.or-elim DisjU ImpUT ImpP)))

\\ DNE: H |- ~ (~ P) ==> H |- P
(define hol.dne
  ThNotNot ->
    (let P (hol.dest-not (hol.dest-not (hol.thm-concl ThNotNot)))
         Imp1 (hol.r-disch P (hol.r-assume P))
         NotP (hol.mk-not P)
         Imp2 (hol.r-disch NotP (hol.efq (hol.not-elim ThNotNot (hol.r-assume NotP)) P))
      (hol.or-elim (hol.prove-lem P) Imp1 Imp2)))

\\ CCONTR: H, ~ P |- hol-false ==> H - {~ P} |- P
(define hol.ccontr
  P ThBot ->
    (hol.dne (hol.not-intro (hol.r-disch (hol.mk-not P) ThBot))))

\\ EXISTS-SELECT-PRED: H |- ~ (! (\x. ~ Body)) ==> H |- (\x. Body) (@ (\x. Body))
(define hol.exists-select-pred
  ThEx ->
    (let Inner (hol.dest-not (hol.thm-concl ThEx))
         TyP (hol.dest-forall Inner)
         ATy (hd TyP)
         NegP (hd (tl TyP))
         _ (if (and (cons? NegP) (= (hd NegP) abs))
               ok
               (error "hol.exists-select: expected existential formula ?x. P x"))
         VName (hd (tl NegP))
         VTy (hd (tl (tl NegP)))
         _ (if (= VTy ATy)
               ok
               (error "hol.exists-select: quantifier type mismatch"))
         Body (hol.dest-not (hd (tl (tl (tl NegP)))))
         Pred [abs VName ATy Body]
         SelTm [app (hol.select-tm ATy) Pred]
         SelApp [app Pred SelTm]
         NotSel (hol.mk-not SelApp)
         V [var VName ATy]
         AssBody (hol.r-assume Body)
         BetaV (hol.hol-beta-conv [app Pred V])
         PredV (hol.r-eq-mp (hol.hol-sym BetaV) AssBody)
         PredSel (hol.r-mp (hol.select-ax-inst Pred V) PredV)
         Bot1 (hol.not-elim (hol.r-assume NotSel) PredSel)
         NotBody (hol.not-intro (hol.r-disch Body Bot1))
         AllNotBody (hol.forall-intro V NotBody)
         Bot2 (hol.not-elim ThEx AllNotBody)
      (hol.ccontr SelApp Bot2)))

\\ Derived r-new-spec: given closed [] |- ?x:T. Body, defines Name := @ (\x. Body)
\\ via hol.r-new-def (inheriting ALL soundness/circularity/closure/tyvar guards)
\\ and returns |- Body[x := Name].
(define hol.r-new-spec
  Name ExThm ->
    (let _ (if (not (empty? (hol.thm-hyps ExThm)))
               (error "hol.r-new-spec: theorem must have no hypotheses")
               ok)
         Inner (hol.dest-not (hol.thm-concl ExThm))
         TyP (hol.dest-forall Inner)
         ATy (hd TyP)
         NegP (hd (tl TyP))
         _ (if (and (cons? NegP) (= (hd NegP) abs))
               ok
               (error "hol.r-new-spec: expected existential formula ?x. P x"))
         VName (hd (tl NegP))
         VTy (hd (tl (tl NegP)))
         _ (if (= VTy ATy)
               ok
               (error "hol.r-new-spec: quantifier type mismatch"))
         Body (hol.dest-not (hd (tl (tl (tl NegP)))))
         Pred [abs VName ATy Body]
         SelTm [app (hol.select-tm ATy) Pred]
         DefThm (hol.r-new-def Name SelTm)
         ConstTm [const Name ATy]
         SelThm (hol.exists-select-pred ExThm)
         SubEq (hol.hol-ap-term Pred (hol.hol-sym DefThm))
         AppConst (hol.r-eq-mp SubEq SelThm)
      (hol.r-eq-mp (hol.hol-beta-conv [app Pred ConstTm]) AppConst)))

\\ EXISTS-ELIM: H1 |- ?x. Body, V, H2 |- Target (where Body[x:=V] is discharged from H2)
(define hol.exists-elim-step
  ThEx VName BodyTh ->
    (let Inner (hol.dest-not (hol.thm-concl ThEx))
         TyP (hol.dest-forall Inner)
         ATy (hd TyP)
         NegP (hd (tl TyP))
         XName (hd (tl NegP))
         Body (hol.dest-not (hd (tl (tl (tl NegP)))))
         Pred [abs XName ATy Body]
         SelTm [app (hol.select-tm ATy) Pred]
         V [var VName ATy]
         BodyV (hol.subst-term [[[var XName ATy] V]] Body)
         ImpV (hol.r-disch BodyV BodyTh)
         ImpSel (hol.r-inst [[V SelTm]] ImpV)
         SelBody (hol.r-eq-mp (hol.hol-beta-conv [app Pred SelTm])
                              (hol.exists-select-pred ThEx))
      (hol.r-mp ImpSel SelBody)))

\\ --- Conservative ind -> nat Construction & Derived Peano Arithmetic ---
\\ Zero Peano axioms! Only the two standard HOL Light axioms are recorded:
\\   infinity : |- ?f:ind->ind. ONE_ONE f /\ ~ONTO f
\\   select   : |- !P:A->bool. !x:A. P x ==> P (@ P)
\\ nat is carved out conservatively from ind via hol.r-new-type-def.
\\ 0, suc, +, * are defined conservatively via hol.r-new-def.
\\ peano-suc-neq-zero, peano-suc-inj, r-induct-nat, ax-add-zero, ax-add-suc,
\\ ax-mul-zero, ax-mul-suc are ALL pure derived theorems/rules.

(define hol.build-nat
  ->
    (let _ (hol.init-logic)
         \\ 1. Derive ind-suc from infinity axiom
         InfThm (hol.infinity-axiom)
         IndSucThm (hol.r-new-spec ind-suc InfThm)
         IndSuc [const ind-suc [fun ind ind]]
         IndSucInj (hol.conj-eliml IndSucThm)
         IndSucNotOnto (hol.conj-elimr IndSucThm)
         \\ 2. Prove |- ?y:ind. ~ (?x:ind. ind-suc x = y) and derive ind-0
         Y [var y ind]
         X [var x ind]
         ExInd0 (hol.mk-exists y ind (hol.mk-not (hol.mk-exists x ind (hol.mk-eq [app IndSuc X] Y))))
         NotExInd0 (hol.mk-not ExInd0)
         InnerInd0 (hol.dest-not ExInd0)
         AllNN (hol.dne (hol.r-assume NotExInd0))
         AllSurj (hol.forall-intro Y (hol.dne (hol.forall-elim Y AllNN)))
         Ind0ExThm (hol.ccontr ExInd0 (hol.not-elim IndSucNotOnto AllSurj))
         IndZeroThm (hol.r-new-spec ind-0 Ind0ExThm)
         Ind0 [const ind-0 ind]
         \\ 3. Define num-rep : ind -> bool as smallest inductive subset of ind
         K [var k ind]
         PInd [var p [fun ind bool]]
         NumRepBody (hol.mk-forall p [fun ind bool]
                      (hol.mk-imp (hol.mk-and [app PInd Ind0]
                                               (hol.mk-forall x ind
                                                 (hol.mk-imp [app PInd X]
                                                             [app PInd [app IndSuc X]])))
                                  [app PInd K]))
         NumRepDef (hol.r-new-def num-rep [abs k ind NumRepBody])
         NumRep [const num-rep [fun ind bool]]
         NumRepUnfold (/. Tm
                        (let S1 (hol.hol-ap-thm NumRepDef Tm)
                          (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))))
         \\ 4. Prove |- num-rep ind-0
         IndHyp (hol.mk-and [app PInd Ind0]
                             (hol.mk-forall x ind
                               (hol.mk-imp [app PInd X] [app PInd [app IndSuc X]])))
         NR0 (hol.r-eq-mp (hol.hol-sym (NumRepUnfold Ind0))
                          (hol.forall-intro PInd (hol.r-disch IndHyp (hol.conj-eliml (hol.r-assume IndHyp)))))
         \\ 5. Prove |- !k:ind. num-rep k ==> num-rep (ind-suc k)
         AssNRK (hol.r-assume [app NumRep K])
         AssIH (hol.r-assume IndHyp)
         PK (hol.r-mp (hol.forall-elim PInd (hol.r-eq-mp (NumRepUnfold K) AssNRK)) AssIH)
         PSucK (hol.r-mp (hol.forall-elim K (hol.conj-elimr AssIH)) PK)
         NRSucK (hol.forall-intro K
                  (hol.r-disch [app NumRep K]
                    (hol.r-eq-mp (hol.hol-sym (NumRepUnfold [app IndSuc K]))
                                 (hol.forall-intro PInd (hol.r-disch IndHyp PSucK)))))
         \\ 6. Carve out :nat conservatively via hol.r-new-type-def
         NatBijection (hol.r-new-type-def nat mk-num dest-num NR0)
         AbsRep (hd NatBijection)
         RepAbs (hd (tl NatBijection))
         MkNum [const mk-num [fun ind nat]]
         DestNum [const dest-num [fun nat ind]]
         \\ 7. Define 0 and suc conservatively via hol.r-new-def
         ZeroDef (hol.r-new-def 0 [app MkNum Ind0])
         Z (hol.zero-tm)
         N [var n nat]
         M [var m nat]
         SucDef (hol.r-new-def suc [abs n nat [app MkNum [app IndSuc [app DestNum N]]]])
         SucC (hol.suc-tm)
         \\ 8. Bijection lemmas: DestZero, NumRepDest, DestSuc
         DestZero (hol.r-trans (hol.hol-ap-term DestNum ZeroDef)
                               (hol.r-eq-mp (hol.r-inst [[[var r ind] Ind0]] RepAbs) NR0))
         NumRepDest (hol.forall-intro N
                      (hol.r-eq-mp (hol.hol-sym (hol.r-inst [[[var r ind] [app DestNum N]]] RepAbs))
                                   (hol.hol-ap-term DestNum (hol.r-inst [[[var a nat] N]] AbsRep))))
         SucApp (/. Tm
                  (let S1 (hol.hol-ap-thm SucDef Tm)
                    (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))))
         DestSuc (hol.forall-intro N
                   (hol.r-trans (hol.hol-ap-term DestNum (SucApp N))
                                (hol.r-eq-mp (hol.r-inst [[[var r ind] [app IndSuc [app DestNum N]]]] RepAbs)
                                             (hol.r-mp (hol.forall-elim [app DestNum N] NRSucK)
                                                       (hol.forall-elim N NumRepDest)))))
         \\ 9. Derive peano-suc-neq-zero: |- !n. ~(suc n = 0)
         AssSNZ (hol.r-assume (hol.mk-eq (hol.mk-suc N) Z))
         IndEqZ (hol.r-trans (hol.hol-sym (hol.forall-elim N DestSuc))
                             (hol.r-trans (hol.hol-ap-term DestNum AssSNZ) DestZero))
         ExIndZ (hol.exists-intro (hol.mk-exists x ind (hol.mk-eq [app IndSuc X] Ind0))
                                  [app DestNum N]
                                  IndEqZ)
         SucNeqZeroThm (hol.forall-intro N
                         (hol.not-intro (hol.r-disch (hol.mk-eq (hol.mk-suc N) Z)
                                                     (hol.not-elim IndZeroThm ExIndZ))))
         \\ 10. Derive peano-suc-inj: |- !m n. suc m = suc n ==> m = n
         AssSMSN (hol.r-assume (hol.mk-eq (hol.mk-suc M) (hol.mk-suc N)))
         IndEqMN (hol.r-trans (hol.hol-sym (hol.forall-elim M DestSuc))
                              (hol.r-trans (hol.hol-ap-term DestNum AssSMSN)
                                           (hol.forall-elim N DestSuc)))
         DestEqMN (hol.r-mp (hol.forall-elim [app DestNum N] (hol.forall-elim [app DestNum M] IndSucInj))
                            IndEqMN)
         MeqN (hol.r-trans (hol.hol-sym (hol.r-inst [[[var a nat] M]] AbsRep))
                           (hol.r-trans (hol.hol-ap-term MkNum DestEqMN)
                                        (hol.r-inst [[[var a nat] N]] AbsRep)))
         SucInjThm (hol.forall-intro M
                     (hol.forall-intro N
                       (hol.r-disch (hol.mk-eq (hol.mk-suc M) (hol.mk-suc N)) MeqN)))
         \\ 11. Derive nat-induct: |- !P:nat->bool. (P 0 /\ !n. P n ==> P (suc n)) ==> !n. P n
         PNat [var pn [fun nat bool]]
         NatIH (hol.mk-and [app PNat Z]
                            (hol.mk-forall n nat
                              (hol.mk-imp [app PNat N] [app PNat (hol.mk-suc N)])))
         AssNatIH (hol.r-assume NatIH)
         P0 (hol.conj-eliml AssNatIH)
         PStep (hol.conj-elimr AssNatIH)
         QPred [abs k ind (hol.mk-and [app NumRep K] [app PNat [app MkNum K]])]
         PMk0 (hol.r-eq-mp (hol.hol-ap-term PNat ZeroDef) P0)
         Q0 (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app QPred Ind0]))
                         (hol.conj-intro NR0 PMk0))
         AssQX (hol.r-assume [app QPred X])
         ConjX (hol.r-eq-mp (hol.hol-beta-conv [app QPred X]) AssQX)
         NRX (hol.conj-eliml ConjX)
         PMkX (hol.conj-elimr ConjX)
         NRSucX (hol.r-mp (hol.forall-elim X NRSucK) NRX)
         DestMkX (hol.r-eq-mp (hol.r-inst [[[var r ind] X]] RepAbs) NRX)
         SucMkX (hol.r-trans (SucApp [app MkNum X])
                             (hol.hol-ap-term MkNum (hol.hol-ap-term IndSuc DestMkX)))
         PMkSucX (hol.r-eq-mp (hol.hol-ap-term PNat SucMkX)
                              (hol.r-mp (hol.forall-elim [app MkNum X] PStep) PMkX))
         QSucX (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app QPred [app IndSuc X]]))
                            (hol.conj-intro NRSucX PMkSucX))
         QStep (hol.forall-intro X (hol.r-disch [app QPred X] QSucX))
         QIndHyp (hol.conj-intro Q0 QStep)
         \\ Apply NumRep to QPred: for any k with num-rep k, QPred k holds
         DestN [app DestNum N]
         NRDestN (hol.forall-elim N NumRepDest)
         ImpDestN (hol.r-mp (hol.forall-elim QPred (hol.r-eq-mp (NumRepUnfold DestN) NRDestN))
                            QIndHyp)
         PMkDestN (hol.conj-elimr (hol.r-eq-mp (hol.hol-beta-conv [app QPred DestN]) ImpDestN))
         PN (hol.r-eq-mp (hol.hol-ap-term PNat (hol.r-inst [[[var a nat] N]] AbsRep)) PMkDestN)
         NatInductThm (hol.forall-intro PNat
                        (hol.r-disch NatIH
                          (hol.forall-intro N PN)))
         \\ Tiny local induction runner (using NatInductThm directly)
         RunInd (/. VName BaseThm StepThm Target
                  (let V (hol.mk-var VName nat)
                       BaseP (hol.thm-concl BaseThm)
                       PN0 (hd (hol.thm-hyps StepThm))
                       Pred [abs VName nat PN0]
                       B0 (hol.hol-beta-conv [app Pred Z])
                       Pred0 (hol.r-eq-mp (hol.hol-sym B0) BaseThm)
                       StepImp0 (hol.r-disch PN0 StepThm)
                       AssPV (hol.r-assume [app Pred V])
                       Step1 (hol.r-mp StepImp0 (hol.r-eq-mp (hol.hol-beta-conv [app Pred V]) AssPV))
                       PredSV (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred (hol.mk-suc V)])) Step1)
                       PredStep (hol.forall-intro V (hol.r-disch [app Pred V] PredSV))
                       AllP (hol.r-mp (hol.forall-elim Pred NatInductThm)
                                      (hol.conj-intro Pred0 PredStep))
                       Res (hol.forall-elim Target AllP)
                    (hol.r-eq-mp (hol.hol-beta-conv (hol.thm-concl Res)) Res)))
         \\ 12. Define + conservatively via inductive graph add-rel and @
         A [var a nat]
         B [var b nat]
         C [var c nat]
         R [var r nat]
         Rp [var rp nat]
         Rel [var rel [fun nat [fun nat bool]]]
         AddRelBody (hol.mk-forall rel [fun nat [fun nat bool]]
                      (hol.mk-imp
                        (hol.mk-and [app [app Rel Z] N]
                                    (hol.mk-forall a nat
                                      (hol.mk-forall c nat
                                        (hol.mk-imp [app [app Rel A] C]
                                                    [app [app Rel (hol.mk-suc A)] (hol.mk-suc C)]))))
                        [app [app Rel M] R]))
         AddRelDef (hol.r-new-def add-rel [abs n nat [abs m nat [abs r nat AddRelBody]]])
         AddRel [const add-rel [fun nat [fun nat [fun nat bool]]]]
         MkAddRel (/. Nt Mt Rt [app [app [app AddRel Nt] Mt] Rt])
         AddRelUnfold (/. Nt Mt Rt
                        (let S1 (hol.hol-ap-thm AddRelDef Nt)
                             S2 (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))
                             S3 (hol.hol-ap-thm S2 Mt)
                             S4 (hol.r-trans S3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3))))))
                             S5 (hol.hol-ap-thm S4 Rt)
                          (hol.r-trans S5 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S5))))))))
         AddBaseH (hol.mk-and [app [app Rel Z] N]
                              (hol.mk-forall a nat
                                (hol.mk-forall c nat
                                  (hol.mk-imp [app [app Rel A] C]
                                              [app [app Rel (hol.mk-suc A)] (hol.mk-suc C)]))))
         \\ add-rel n 0 n
         AddRelZIntro (hol.r-eq-mp (hol.hol-sym (AddRelUnfold N Z N))
                                   (hol.forall-intro Rel
                                     (hol.r-disch AddBaseH (hol.conj-eliml (hol.r-assume AddBaseH)))))
         \\ add-rel n m r ==> add-rel n (suc m) (suc r)
         AssAR (hol.r-assume (MkAddRel N M R))
         AssABH (hol.r-assume AddBaseH)
         RelMR (hol.r-mp (hol.forall-elim Rel (hol.r-eq-mp (AddRelUnfold N M R) AssAR)) AssABH)
         RelSMSR (hol.r-mp (hol.forall-elim R (hol.forall-elim M (hol.conj-elimr AssABH))) RelMR)
         AddRelSIntro (hol.r-disch (MkAddRel N M R)
                        (hol.r-eq-mp (hol.hol-sym (AddRelUnfold N (hol.mk-suc M) (hol.mk-suc R)))
                                     (hol.forall-intro Rel (hol.r-disch AddBaseH RelSMSR))))
         \\ Helper: reduce ((\a c. Body) A1 C1)
         Beta2 (/. Pred A1 C1
                 (let S1 (hol.hol-beta-conv [app Pred A1])
                      R1 (hd (tl (hol.dest-eq (hol.thm-concl S1))))
                      S2 (hol.hol-beta-conv [app R1 C1])
                      S1A (hol.hol-ap-thm S1 C1)
                   (hol.r-trans S1A S2)))
         \\ add-rel n 0 r ==> r = n
         AddZU [abs a nat [abs c nat (hol.mk-imp (hol.mk-eq A Z) (hol.mk-eq C N))]]
         AddZU0 (hol.r-eq-mp (hol.hol-sym (Beta2 AddZU Z N))
                             (hol.r-disch (hol.mk-eq Z Z) (hol.r-refl N)))
         AddZUS (hol.forall-intro A
                  (hol.forall-intro C
                    (hol.r-disch [app [app AddZU A] C]
                      (hol.r-eq-mp (hol.hol-sym (Beta2 AddZU (hol.mk-suc A) (hol.mk-suc C)))
                                   (hol.r-disch (hol.mk-eq (hol.mk-suc A) Z)
                                                (hol.efq (hol.not-elim (hol.forall-elim A SucNeqZeroThm)
                                                                       (hol.r-assume (hol.mk-eq (hol.mk-suc A) Z)))
                                                         (hol.mk-eq (hol.mk-suc C) N)))))))
         AddRelZUniq (let AssAR0 (hol.r-assume (MkAddRel N Z R))
                          Spec0 (hol.r-mp (hol.forall-elim AddZU (hol.r-eq-mp (AddRelUnfold N Z R) AssAR0))
                                          (hol.conj-intro AddZU0 AddZUS))
                       (hol.r-disch (MkAddRel N Z R)
                                    (hol.r-mp (hol.r-eq-mp (Beta2 AddZU Z R) Spec0) (hol.r-refl Z))))
         \\ Prove by induction on m: ?r. add-rel n m r /\ (!r'. add-rel n m r' ==> r' = r)
         AddSpecBody (hol.mk-and (MkAddRel N M R)
                                 (hol.mk-forall rp nat (hol.mk-imp (MkAddRel N M Rp) (hol.mk-eq Rp R))))
         AddExBody (/. Mt (hol.mk-exists r nat
                            (hol.mk-and (MkAddRel N Mt R)
                                        (hol.mk-forall rp nat (hol.mk-imp (MkAddRel N Mt Rp) (hol.mk-eq Rp R))))))
         AddExBase (hol.exists-intro (AddExBody Z) N
                     (hol.conj-intro AddRelZIntro (hol.forall-intro R AddRelZUniq)))
         \\ Step: from AddSpecBody(n, m, r), prove AddExBody(n, suc m)
         AssASB (hol.r-assume AddSpecBody)
         ARM (hol.conj-eliml AssASB)
         ARUniq (hol.conj-elimr AssASB)
         ARSM (hol.r-mp AddRelSIntro ARM)
         AddSU [abs a nat [abs c nat
                 (hol.mk-and (MkAddRel N A C)
                             (hol.mk-imp (hol.mk-eq A (hol.mk-suc M)) (hol.mk-eq C (hol.mk-suc R))))]]
         AddSU0 (hol.r-eq-mp (hol.hol-sym (Beta2 AddSU Z N))
                             (hol.conj-intro AddRelZIntro
                                             (hol.r-disch (hol.mk-eq Z (hol.mk-suc M))
                                                          (hol.efq (hol.not-elim (hol.forall-elim M SucNeqZeroThm)
                                                                                 (hol.hol-sym (hol.r-assume (hol.mk-eq Z (hol.mk-suc M)))))
                                                                   (hol.mk-eq N (hol.mk-suc R))))))
         AssAddSUAC (hol.r-eq-mp (Beta2 AddSU A C) (hol.r-assume [app [app AddSU A] C]))
         ARAC (hol.conj-eliml AssAddSUAC)
         ARSAC (hol.r-mp (hol.r-inst [[M A] [R C]] AddRelSIntro) ARAC)
         AssSAeqSM (hol.r-assume (hol.mk-eq (hol.mk-suc A) (hol.mk-suc M)))
         AeqM (hol.r-mp (hol.forall-elim M (hol.forall-elim A SucInjThm)) AssSAeqSM)
         ARMC (hol.r-eq-mp (hol.hol-ap-term-2 [app AddRel N] AeqM (hol.r-refl C)) ARAC)
         CeqR (hol.r-mp (hol.forall-elim C ARUniq) ARMC)
         SCeqSR (hol.hol-ap-term SucC CeqR)
         AddSUS (hol.forall-intro A
                  (hol.forall-intro C
                    (hol.r-disch [app [app AddSU A] C]
                      (hol.r-eq-mp (hol.hol-sym (Beta2 AddSU (hol.mk-suc A) (hol.mk-suc C)))
                                   (hol.conj-intro ARSAC (hol.r-disch (hol.mk-eq (hol.mk-suc A) (hol.mk-suc M)) SCeqSR))))))
         AssARSMRp (hol.r-assume (MkAddRel N (hol.mk-suc M) Rp))
         SpecAS (hol.r-mp (hol.forall-elim AddSU (hol.r-eq-mp (AddRelUnfold N (hol.mk-suc M) Rp) AssARSMRp))
                          (hol.conj-intro AddSU0 AddSUS))
         RpEqSR (hol.r-mp (hol.conj-elimr (hol.r-eq-mp (Beta2 AddSU (hol.mk-suc M) Rp) SpecAS))
                          (hol.r-refl (hol.mk-suc M)))
         AddExStepBody (hol.exists-intro (AddExBody (hol.mk-suc M)) (hol.mk-suc R)
                         (hol.conj-intro ARSM (hol.forall-intro Rp (hol.r-disch (MkAddRel N (hol.mk-suc M) Rp) RpEqSR))))
         AddExStep (hol.exists-elim-step (hol.r-assume (AddExBody M)) r AddExStepBody)
         AddExUniq (RunInd m AddExBase AddExStep M)
         \\ Define + := \m n. @ (\r. add-rel n m r)
         AddDef (hol.r-new-def + [abs m nat [abs n nat [app (hol.select-tm nat) [abs r nat (MkAddRel N M R)]]]])
         AddApp (/. Mt Nt
                  (let S1 (hol.hol-ap-thm AddDef Mt)
                       S2 (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))
                       S3 (hol.hol-ap-thm S2 Nt)
                    (hol.r-trans S3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3))))))))
         \\ Derive ax-add-zero: |- !n. 0 + n = n
         AddZSel (hol.r-mp (hol.select-ax-inst [abs r nat (MkAddRel N Z R)] N)
                           (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app [abs r nat (MkAddRel N Z R)] N]))
                                        AddRelZIntro))
         AddZAR (hol.r-eq-mp (hol.hol-beta-conv [app [abs r nat (MkAddRel N Z R)]
                                                      [app (hol.select-tm nat) [abs r nat (MkAddRel N Z R)]]])
                             AddZSel)
         AddZeroThm (hol.forall-intro N
                      (hol.r-trans (AddApp Z N)
                                   (hol.r-mp (hol.r-inst [[R [app (hol.select-tm nat) [abs r nat (MkAddRel N Z R)]]]]
                                                         AddRelZUniq)
                                             AddZAR)))
         \\ Derive ax-add-suc: |- !m n. (suc m) + n = suc (m + n)
         AssASB2 (hol.r-assume AddSpecBody)
         ARM2 (hol.conj-eliml AssASB2)
         ARUniq2 (hol.conj-elimr AssASB2)
         PredM [abs r nat (MkAddRel N M R)]
         SelM [app (hol.select-tm nat) PredM]
         SelMAR (hol.r-eq-mp (hol.hol-beta-conv [app PredM SelM])
                             (hol.r-mp (hol.select-ax-inst PredM R)
                                       (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app PredM R])) ARM2)))
         SelM_eq_R (hol.r-mp (hol.forall-elim SelM ARUniq2) SelMAR)
         MnEqR (hol.r-trans (AddApp M N) SelM_eq_R)
         \\ For suc m + n: show add-rel n (suc m) (suc R), apply select + uniqueness from AddExStepBody
         PredSM [abs r nat (MkAddRel N (hol.mk-suc M) R)]
         SelSM [app (hol.select-tm nat) PredSM]
         ARSM2 (hol.r-mp AddRelSIntro ARM2)
         SelSMAR (hol.r-eq-mp (hol.hol-beta-conv [app PredSM SelSM])
                              (hol.r-mp (hol.select-ax-inst PredSM (hol.mk-suc R))
                                        (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app PredSM (hol.mk-suc R)])) ARSM2)))
         SMUniq (hol.forall-intro Rp (hol.r-disch (MkAddRel N (hol.mk-suc M) Rp) RpEqSR))
         SelSM_eq_SR (hol.r-mp (hol.forall-elim SelSM SMUniq) SelSMAR)
         AddSucFromR (hol.r-trans (AddApp (hol.mk-suc M) N)
                                  (hol.r-trans SelSM_eq_SR
                                               (hol.hol-sym (hol.hol-ap-term SucC MnEqR))))
         AddSucThm (hol.forall-intro M
                     (hol.forall-intro N
                       (hol.exists-elim-step AddExUniq r AddSucFromR)))
         \\ 13. Define * conservatively via inductive graph mul-rel and @
         MulRelBody (hol.mk-forall rel [fun nat [fun nat bool]]
                      (hol.mk-imp
                        (hol.mk-and [app [app Rel Z] Z]
                                    (hol.mk-forall a nat
                                      (hol.mk-forall c nat
                                        (hol.mk-imp [app [app Rel A] C]
                                                    [app [app Rel (hol.mk-suc A)] (hol.mk-add N C)]))))
                        [app [app Rel M] R]))
         MulRelDef (hol.r-new-def mul-rel [abs n nat [abs m nat [abs r nat MulRelBody]]])
         MulRel [const mul-rel [fun nat [fun nat [fun nat bool]]]]
         MkMulRel (/. Nt Mt Rt [app [app [app MulRel Nt] Mt] Rt])
         MulRelUnfold (/. Nt Mt Rt
                        (let S1 (hol.hol-ap-thm MulRelDef Nt)
                             S2 (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))
                             S3 (hol.hol-ap-thm S2 Mt)
                             S4 (hol.r-trans S3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3))))))
                             S5 (hol.hol-ap-thm S4 Rt)
                          (hol.r-trans S5 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S5))))))))
         MulBaseH (hol.mk-and [app [app Rel Z] Z]
                              (hol.mk-forall a nat
                                (hol.mk-forall c nat
                                  (hol.mk-imp [app [app Rel A] C]
                                              [app [app Rel (hol.mk-suc A)] (hol.mk-add N C)]))))
         MulRelZIntro (hol.r-eq-mp (hol.hol-sym (MulRelUnfold N Z Z))
                                   (hol.forall-intro Rel
                                     (hol.r-disch MulBaseH (hol.conj-eliml (hol.r-assume MulBaseH)))))
         AssMR (hol.r-assume (MkMulRel N M R))
         AssMBH (hol.r-assume MulBaseH)
         MRelMR (hol.r-mp (hol.forall-elim Rel (hol.r-eq-mp (MulRelUnfold N M R) AssMR)) AssMBH)
         MRelSMNR (hol.r-mp (hol.forall-elim R (hol.forall-elim M (hol.conj-elimr AssMBH))) MRelMR)
         MulRelSIntro (hol.r-disch (MkMulRel N M R)
                        (hol.r-eq-mp (hol.hol-sym (MulRelUnfold N (hol.mk-suc M) (hol.mk-add N R)))
                                     (hol.forall-intro Rel (hol.r-disch MulBaseH MRelSMNR))))
         MulZU [abs a nat [abs c nat (hol.mk-imp (hol.mk-eq A Z) (hol.mk-eq C Z))]]
         MulZU0 (hol.r-eq-mp (hol.hol-sym (Beta2 MulZU Z Z))
                             (hol.r-disch (hol.mk-eq Z Z) (hol.r-refl Z)))
         MulZUS (hol.forall-intro A
                  (hol.forall-intro C
                    (hol.r-disch [app [app MulZU A] C]
                      (hol.r-eq-mp (hol.hol-sym (Beta2 MulZU (hol.mk-suc A) (hol.mk-add N C)))
                                   (hol.r-disch (hol.mk-eq (hol.mk-suc A) Z)
                                                (hol.efq (hol.not-elim (hol.forall-elim A SucNeqZeroThm)
                                                                       (hol.r-assume (hol.mk-eq (hol.mk-suc A) Z)))
                                                         (hol.mk-eq (hol.mk-add N C) Z)))))))
         MulRelZUniq (let AssMR0 (hol.r-assume (MkMulRel N Z R))
                          Spec0 (hol.r-mp (hol.forall-elim MulZU (hol.r-eq-mp (MulRelUnfold N Z R) AssMR0))
                                          (hol.conj-intro MulZU0 MulZUS))
                       (hol.r-disch (MkMulRel N Z R)
                                    (hol.r-mp (hol.r-eq-mp (Beta2 MulZU Z R) Spec0) (hol.r-refl Z))))
         MulSpecBody (hol.mk-and (MkMulRel N M R)
                                 (hol.mk-forall rp nat (hol.mk-imp (MkMulRel N M Rp) (hol.mk-eq Rp R))))
         MulExBody (/. Mt (hol.mk-exists r nat
                            (hol.mk-and (MkMulRel N Mt R)
                                        (hol.mk-forall rp nat (hol.mk-imp (MkMulRel N Mt Rp) (hol.mk-eq Rp R))))))
         MulExBase (hol.exists-intro (MulExBody Z) Z
                     (hol.conj-intro MulRelZIntro (hol.forall-intro R MulRelZUniq)))
         AssMSB (hol.r-assume MulSpecBody)
         MRM (hol.conj-eliml AssMSB)
         MRUniq (hol.conj-elimr AssMSB)
         MRSM (hol.r-mp MulRelSIntro MRM)
         MulSU [abs a nat [abs c nat
                 (hol.mk-and (MkMulRel N A C)
                             (hol.mk-imp (hol.mk-eq A (hol.mk-suc M)) (hol.mk-eq C (hol.mk-add N R))))]]
         MulSU0 (hol.r-eq-mp (hol.hol-sym (Beta2 MulSU Z Z))
                             (hol.conj-intro MulRelZIntro
                                             (hol.r-disch (hol.mk-eq Z (hol.mk-suc M))
                                                          (hol.efq (hol.not-elim (hol.forall-elim M SucNeqZeroThm)
                                                                                 (hol.hol-sym (hol.r-assume (hol.mk-eq Z (hol.mk-suc M)))))
                                                                   (hol.mk-eq Z (hol.mk-add N R))))))
         AssMulSUAC (hol.r-eq-mp (Beta2 MulSU A C) (hol.r-assume [app [app MulSU A] C]))
         MRAC (hol.conj-eliml AssMulSUAC)
         MRSAC (hol.r-mp (hol.r-inst [[M A] [R C]] MulRelSIntro) MRAC)
         AssMSAeqSM (hol.r-assume (hol.mk-eq (hol.mk-suc A) (hol.mk-suc M)))
         MAeqM (hol.r-mp (hol.forall-elim M (hol.forall-elim A SucInjThm)) AssMSAeqSM)
         MRMC (hol.r-eq-mp (hol.hol-ap-term-2 [app MulRel N] MAeqM (hol.r-refl C)) MRAC)
         MCeqR (hol.r-mp (hol.forall-elim C MRUniq) MRMC)
         NCeqNR (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl N) MCeqR)
         MulSUS (hol.forall-intro A
                  (hol.forall-intro C
                    (hol.r-disch [app [app MulSU A] C]
                      (hol.r-eq-mp (hol.hol-sym (Beta2 MulSU (hol.mk-suc A) (hol.mk-add N C)))
                                   (hol.conj-intro MRSAC (hol.r-disch (hol.mk-eq (hol.mk-suc A) (hol.mk-suc M)) NCeqNR))))))
         AssMRSMRp (hol.r-assume (MkMulRel N (hol.mk-suc M) Rp))
         SpecMS (hol.r-mp (hol.forall-elim MulSU (hol.r-eq-mp (MulRelUnfold N (hol.mk-suc M) Rp) AssMRSMRp))
                          (hol.conj-intro MulSU0 MulSUS))
         MRpEqNR (hol.r-mp (hol.conj-elimr (hol.r-eq-mp (Beta2 MulSU (hol.mk-suc M) Rp) SpecMS))
                           (hol.r-refl (hol.mk-suc M)))
         MulExStepBody (hol.exists-intro (MulExBody (hol.mk-suc M)) (hol.mk-add N R)
                         (hol.conj-intro MRSM (hol.forall-intro Rp (hol.r-disch (MkMulRel N (hol.mk-suc M) Rp) MRpEqNR))))
         MulExStep (hol.exists-elim-step (hol.r-assume (MulExBody M)) r MulExStepBody)
         MulExUniq (RunInd m MulExBase MulExStep M)
         MulDef (hol.r-new-def * [abs m nat [abs n nat [app (hol.select-tm nat) [abs r nat (MkMulRel N M R)]]]])
         MulApp (/. Mt Nt
                  (let S1 (hol.hol-ap-thm MulDef Mt)
                       S2 (hol.r-trans S1 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S1))))))
                       S3 (hol.hol-ap-thm S2 Nt)
                    (hol.r-trans S3 (hol.hol-beta-conv (hd (tl (hol.dest-eq (hol.thm-concl S3))))))))
         MulZSel (hol.r-mp (hol.select-ax-inst [abs r nat (MkMulRel N Z R)] Z)
                           (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app [abs r nat (MkMulRel N Z R)] Z]))
                                        MulRelZIntro))
         MulZAR (hol.r-eq-mp (hol.hol-beta-conv [app [abs r nat (MkMulRel N Z R)]
                                                      [app (hol.select-tm nat) [abs r nat (MkMulRel N Z R)]]])
                             MulZSel)
         MulZeroThm (hol.forall-intro N
                      (hol.r-trans (MulApp Z N)
                                   (hol.r-mp (hol.r-inst [[R [app (hol.select-tm nat) [abs r nat (MkMulRel N Z R)]]]]
                                                         MulRelZUniq)
                                             MulZAR)))
         AssMSB2 (hol.r-assume MulSpecBody)
         MRM2 (hol.conj-eliml AssMSB2)
         MRUniq2 (hol.conj-elimr AssMSB2)
         MPredM [abs r nat (MkMulRel N M R)]
         MSelM [app (hol.select-tm nat) MPredM]
         MSelMAR (hol.r-eq-mp (hol.hol-beta-conv [app MPredM MSelM])
                              (hol.r-mp (hol.select-ax-inst MPredM R)
                                        (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app MPredM R])) MRM2)))
         MSelM_eq_R (hol.r-mp (hol.forall-elim MSelM MRUniq2) MSelMAR)
         MMnEqR (hol.r-trans (MulApp M N) MSelM_eq_R)
         MPredSM [abs r nat (MkMulRel N (hol.mk-suc M) R)]
         MSelSM [app (hol.select-tm nat) MPredSM]
         MRSM2 (hol.r-mp MulRelSIntro MRM2)
         MSelSMAR (hol.r-eq-mp (hol.hol-beta-conv [app MPredSM MSelSM])
                               (hol.r-mp (hol.select-ax-inst MPredSM (hol.mk-add N R))
                                         (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app MPredSM (hol.mk-add N R)])) MRSM2)))
         MSMUniq (hol.forall-intro Rp (hol.r-disch (MkMulRel N (hol.mk-suc M) Rp) MRpEqNR))
         MSelSM_eq_NR (hol.r-mp (hol.forall-elim MSelSM MSMUniq) MSelSMAR)
         MulSucFromR (hol.r-trans (MulApp (hol.mk-suc M) N)
                                  (hol.r-trans MSelSM_eq_NR
                                               (hol.hol-sym (hol.hol-ap-term-2 (hol.add-tm) (hol.r-refl N) MMnEqR))))
         MulSucThm (hol.forall-intro M
                     (hol.forall-intro N
                       (hol.exists-elim-step MulExUniq r MulSucFromR)))
      [[induct NatInductThm]
       [suc-neq-zero SucNeqZeroThm]
       [suc-inj SucInjThm]
       [add-zero AddZeroThm]
       [add-suc AddSucThm]
       [mul-zero MulZeroThm]
       [mul-suc MulSucThm]]))

\\ Epoch-guarded lexical cache for derived nat theorems (zero writable global state)
(let NatState (absvector 2)
     _ (address-> NatState 0 -1)
     _ (address-> NatState 1 [])
     EnsureNat (freeze
                 (let CurEpoch (hol.kernel-epoch)
                   (if (= (<-address NatState 0) CurEpoch)
                       (<-address NatState 1)
                       (let Built (hol.build-nat)
                         (do (address-> NatState 0 CurEpoch)
                             (address-> NatState 1 Built)
                             Built)))))
     NatGet (/. Key
              (let Cache (thaw EnsureNat)
                   Hit (hol.assoc-pair Key Cache)
                (if (empty? Hit)
                    (error "hol.nat-cache: missing derived theorem ~A" Key)
                    (hd (tl Hit)))))
  (do
    (set hol.*fn-init-nat* EnsureNat)
    (set hol.*fn-nat-get* NatGet)
    ok))

(define hol.init-nat -> (do (thaw (value hol.*fn-init-nat*)) ok))
(define hol.nat-induct-thm -> ((value hol.*fn-nat-get*) induct))
(define hol.nat-suc-neq-zero-thm -> ((value hol.*fn-nat-get*) suc-neq-zero))
(define hol.nat-suc-inj-thm -> ((value hol.*fn-nat-get*) suc-inj))
(define hol.nat-add-zero-thm -> ((value hol.*fn-nat-get*) add-zero))
(define hol.nat-add-suc-thm -> ((value hol.*fn-nat-get*) add-suc))
(define hol.nat-mul-zero-thm -> ((value hol.*fn-nat-get*) mul-zero))
(define hol.nat-mul-suc-thm -> ((value hol.*fn-nat-get*) mul-suc))

\\ --- Derived Peano Induction & Arithmetic Theorems (ZERO Peano axioms!) ---

(define hol.r-induct-nat
  Var BaseThm StepThm Target ->
    (let _ (hol.init-nat)
         V (hol.mk-var Var nat)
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
               (let Pred [abs Var nat PN]
                    Pred0 (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred Z])) BaseThm)
                    StepImp0 (hol.r-disch PN StepThm)
                    AssPV (hol.r-assume [app Pred V])
                    Step1 (hol.r-mp StepImp0 (hol.r-eq-mp (hol.hol-beta-conv [app Pred V]) AssPV))
                    PredSV (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred SV])) Step1)
                    PredStep (hol.forall-intro V (hol.r-disch [app Pred V] PredSV))
                    AllP (hol.r-mp (hol.forall-elim Pred (hol.nat-induct-thm))
                                   (hol.conj-intro Pred0 PredStep))
                    Res (hol.forall-elim Target AllP)
                 (hol.r-eq-mp (hol.hol-beta-conv (hol.thm-concl Res)) Res)))))

(define hol.ax-add-zero
  N -> (hol.forall-elim N (hol.nat-add-zero-thm)))

(define hol.ax-add-suc
  M N -> (hol.forall-elim N (hol.forall-elim M (hol.nat-add-suc-thm))))

(define hol.ax-mul-zero
  N -> (hol.forall-elim N (hol.nat-mul-zero-thm)))

(define hol.ax-mul-suc
  M N -> (hol.forall-elim N (hol.forall-elim M (hol.nat-mul-suc-thm))))

(define hol.ax-suc-neq-zero
  N -> (hol.forall-elim N (hol.nat-suc-neq-zero-thm)))

(define hol.ax-suc-inj
  M N -> (hol.forall-elim N (hol.forall-elim M (hol.nat-suc-inj-thm))))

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
