\\ tools/hol-tactics.shen
\\ Terms you can write, a simplifier and tactics, all outside the trusted
\\ kernel. A mistake here can make a proof fail, but cannot make a false theorem.

\\ --- Signature: the most general type of each constant ---

(define hol.declare
  Name Ty -> (do (put Name hol.sig Ty) Name))

(define hol.const-type
  Name -> (trap-error (get Name hol.sig)
                      (/. E (error "hol: constant ~A has no declared type" Name))))

\\ |- Name = Rhs, and Name becomes usable in terms.
(define hol.def
  Name Rhs -> (let Th (hol.r-new-def Name Rhs)
                   _ (hol.declare Name (hol.type-of Rhs))
                Th))

\\ --- Types ---
\\ nat   'a   [list 'a]   [nat -> nat -> bool]

(define hol.ty
  [tyvar N] -> [tyvar N]
  [tmeta C] -> [tmeta C]
  [fun A B] -> [fun (hol.ty A) (hol.ty B)]
  [A Arrow B] -> [fun (hol.ty A) (hol.ty B)]  where (= Arrow (hol.arrow))
  [A Arrow | B] -> [fun (hol.ty A) (hol.ty B)]  where (= Arrow (hol.arrow))
  [Op | Args] -> [Op | (map (/. A (hol.ty A)) Args)]
  S -> [tyvar S]  where (hol.tyvar-name? S)
  S -> S)

(define hol.arrow -> (intern "->"))

(define hol.tyvar-name?
  S -> (and (symbol? S) (= (pos (str S) 0) "'")))

\\ --- Type inference ---

(define hol.meta
  -> (let C (absvector 2)
          _ (address-> C 0 hol.none)
          _ (address-> C 1 (gensym (protect M)))
       [tmeta C]))

(define hol.prune
  [tmeta C] -> (let V (<-address C 0)
                 (if (= V hol.none) [tmeta C] (hol.prune V)))
  Ty -> Ty)

(define hol.same-meta?
  C1 C2 -> (= (<-address C1 1) (<-address C2 1)))

(define hol.occurs?
  C Ty -> (hol.occurs-h? C (hol.prune Ty)))

(define hol.occurs-h?
  C [tmeta D] -> (hol.same-meta? C D)
  _ [tyvar _] -> false
  C [_ | Args] -> (hol.some? (/. A (hol.occurs? C A)) Args)
  _ _ -> false)

(define hol.unify
  A B -> (hol.unify-h (hol.prune A) (hol.prune B)))

(define hol.unify-h
  [tmeta C] [tmeta D] -> ok  where (hol.same-meta? C D)
  [tmeta C] Ty -> (if (hol.occurs? C Ty)
                      (error "hol: infinite type")
                      (do (address-> C 0 Ty) ok))
  Ty [tmeta C] -> (hol.unify-h [tmeta C] Ty)
  Ty Ty -> ok
  [Op | As] [Op | Bs] -> (hol.unify-list As Bs)  where (not (= Op tyvar))
  A B -> (error "hol: type ~A does not fit type ~A"
                (hol.show-type (hol.resolve-type A)) (hol.show-type (hol.resolve-type B))))

(define hol.unify-list
  [] [] -> ok
  [A | As] [B | Bs] -> (do (hol.unify A B) (hol.unify-list As Bs))
  _ _ -> (error "hol: type operator used with the wrong number of arguments"))

\\ Replace type variables by fresh unknowns.
(define hol.freshen
  Ty -> (hol.subst-type (map (/. V [V (hol.meta)]) (hol.ty-tyvars Ty)) Ty))

(define hol.resolve-type
  Ty -> (hol.resolve-type-h (hol.prune Ty)))

(define hol.resolve-type-h
  [tmeta C] -> [tyvar (concat ' (<-address C 1))]
  [tyvar N] -> [tyvar N]
  [Op | Args] -> [Op | (map (/. A (hol.resolve-type A)) Args)]
  Ty -> Ty)

(define hol.resolve
  [var N Ty] -> [var N (hol.resolve-type Ty)]
  [const N Ty] -> [const N (hol.resolve-type Ty)]
  [app F X] -> [app (hol.resolve F) (hol.resolve X)]
  [abs N Ty B] -> [abs N (hol.resolve-type Ty) (hol.resolve B)])

\\ --- Terms ---
\\ x   0   12   true   [f x y]   [lam x y body]   [lam [x nat] body]   [: x nat]
\\ [! x y body]   [? x body]   [@ x body]   [= a b]   [~ p]   [if c a b]
\\ [and p q r]   [or p q]   [==> p q r]
\\ A kernel term, such as the value of a Shen variable, may stand anywhere.
\\ A name is a variable unless a constant of that name has been defined.

(define hol.tm
  S -> (hol.tm-in [] S))

\\ Vars gives variables whose types are already known.
(define hol.tm-in
  Vars S -> (let Free (absvector 1)
                 _ (address-> Free 0 (map (/. V [(hd (tl V)) (hd (tl (tl V)))]) Vars))
              (hol.close-types (hd (hol.elab [] Free S)))))

\\ Types left unknown become 'a, 'b and so on, in order.
(define hol.close-types
  Tm -> (let Found (hol.metas-in-term Tm [[] []])
             _ (hol.name-metas (reverse (hd Found)) (hd (tl Found))
                               ['a 'b 'c 'd 'e 'f 'g 'h 'i 'j 'k 'l 'm 'n 'o 'p])
          (hol.resolve Tm)))

(define hol.name-metas
  [] _ _ -> ok
  _ _ [] -> ok
  Ms Used [N | Ns] -> (hol.name-metas Ms Used Ns)  where (element? [tyvar N] Used)
  [[tmeta C] | Ms] Used [N | Ns] -> (do (address-> C 0 [tyvar N]) (hol.name-metas Ms Used Ns)))

(define hol.metas-in-term
  [var _ Ty] Acc -> (hol.metas-in-type (hol.prune Ty) Acc)
  [const _ Ty] Acc -> (hol.metas-in-type (hol.prune Ty) Acc)
  [app F X] Acc -> (hol.metas-in-term X (hol.metas-in-term F Acc))
  [abs _ Ty B] Acc -> (hol.metas-in-term B (hol.metas-in-type (hol.prune Ty) Acc)))

\\ The unknowns and type variables met so far.
(define hol.metas-in-type
  [tmeta C] [Ms Vs] -> (if (hol.some? (/. M (hol.same-meta? C (hd (tl M)))) Ms)
                           [Ms Vs]
                           [[[tmeta C] | Ms] Vs])
  [tyvar N] [Ms Vs] -> [Ms [[tyvar N] | Vs]]
  [_ | Args] Acc -> (hol.foldl (/. A T (hol.metas-in-type (hol.prune T) A)) Acc Args)
  _ Acc -> Acc)

\\ A formula.
(define hol.fm
  S -> (hol.fm-in [] S))

(define hol.fm-in
  Vars S -> (hol.tm-in Vars [: S bool]))

(define hol.alias
  and -> conj
  or -> disj
  if -> cond
  S -> S)

(define hol.numeral
  0 -> (hol.zero-tm)
  N -> (hol.mk-suc (hol.numeral (- N 1))))

(define hol.raw?
  H -> (element? H [var const app abs]))

\\ The result is [Term Type], in which types may still hold unknowns.
(define hol.elab
  _ _ true -> [(hol.true-tm) bool]
  _ _ false -> [(hol.false-tm) bool]
  _ _ N -> [(hol.numeral N) nat]  where (number? N)
  _ _ S -> [(hol.string-tm S) string]  where (string? S)
  Env Free S -> (hol.elab-name Env Free S)  where (symbol? S)
  _ _ [H | T] -> [[H | T] (hol.type-of [H | T])]  where (hol.raw? H)
  Env Free [: S Ty] -> (let R (hol.elab Env Free S)
                            _ (hol.unify (hd (tl R)) (hol.ty Ty))
                         R)
  Env Free [lam | Bs] -> (hol.elab-lam (/. N Ty R [[abs N Ty (hd R)] [fun Ty (hd (tl R))]])
                                       Env Free Bs)
  Env Free [! | Bs] -> (hol.elab-lam (fn hol.elab-forall) Env Free Bs)
  Env Free [? | Bs] -> (hol.elab-lam (fn hol.elab-exists) Env Free Bs)
  Env Free [@ | Bs] -> (hol.elab-lam (fn hol.elab-select) Env Free Bs)
  Env Free [Op A B C | More] -> (hol.elab Env Free [Op A [Op B C | More]])
    where (element? Op [and or ==>])
  _ _ [S] -> (error "hol: cannot read the term [~A]" S)
  Env Free [F X] -> (hol.elab-app (hol.elab Env Free F) (hol.elab Env Free X))
  Env Free [F X | More] -> (hol.elab-args (hol.elab Env Free [F X]) Env Free More)
  _ _ S -> (error "hol: cannot read the term ~S" S))

(define hol.elab-name
  Env Free S ->
    (let B (hol.assoc-pair S Env)
         F (hol.assoc-pair S (<-address Free 0))
         C (hol.alias S)
      (cases (cons? B) [[var S (hd (tl B))] (hd (tl B))]
             (cons? F) [[var S (hd (tl F))] (hd (tl F))]
             (element? C (hol.defined-consts))
               (let Ty (hol.freshen (hol.const-type C)) [[const C Ty] Ty])
             true (let Ty (hol.meta)
                       _ (address-> Free 0 [[S Ty] | (<-address Free 0)])
                    [[var S Ty] Ty]))))

(define hol.elab-app
  [F FTy] [X XTy] -> (let R (hol.meta)
                          _ (hol.unify FTy [fun XTy R])
                       [[app F X] R]))

(define hol.elab-args
  F _ _ [] -> F
  F Env Free [X | Xs] -> (hol.elab-args (hol.elab-app F (hol.elab Env Free X)) Env Free Xs))

(define hol.elab-lam
  _ Env Free [B] -> (hol.elab Env Free B)
  Mk Env Free [[N Ty] | Bs] -> (hol.elab-lam-h Mk Env Free N (hol.ty Ty) Bs)
  Mk Env Free [N | Bs] -> (hol.elab-lam-h Mk Env Free N (hol.meta) Bs))

(define hol.elab-lam-h
  Mk Env Free N Ty Bs -> (Mk N Ty (hol.elab-lam Mk [[N Ty] | Env] Free Bs)))

(define hol.elab-forall
  N Ty [B BTy] -> (let _ (hol.unify BTy bool)
                    [[app (hol.forall-tm Ty) [abs N Ty B]] bool]))

(define hol.elab-exists
  N Ty [B BTy] -> (let _ (hol.unify BTy bool)
                    [[app (hol.not-tm) [app (hol.forall-tm Ty) [abs N Ty [app (hol.not-tm) B]]]]
                     bool]))

(define hol.elab-select
  N Ty [B BTy] -> (let _ (hol.unify BTy bool)
                    [[app (hol.select-tm Ty) [abs N Ty B]] Ty]))

\\ --- Printing, in the notation hol.tm reads ---

(define hol.show-type
  [tyvar N] -> N
  [fun A B] -> [(hol.show-type A) (hol.arrow) (hol.show-type B)]
  [Op | Args] -> [Op | (map (/. A (hol.show-type A)) Args)]
  Ty -> Ty)

(define hol.show
  [const 0 _] -> 0
  [app [const suc T] X] -> (let N (hol.show X) (if (number? N) (+ N 1) [suc N]))
  [const conj _] -> and
  [const disj _] -> or
  [const cond _] -> if
  [const hol-true _] -> true
  [const hol-false _] -> false
  [const string.end _] -> ""
  [const N _] -> N
  [var N _] -> N
  [abs N _ B] -> (hol.show-binder lam N (hol.show B))
  [app [const ~ _] [app [const ! _] [abs N _ [app [const ~ _] B]]]] ->
    (hol.show-binder ? N (hol.show B))
  [app [const ! _] [abs N _ B]] -> (hol.show-binder ! N (hol.show B))
  [app [const @ _] [abs N _ B]] -> (hol.show-binder @ N (hol.show B))
  [app [app [const ==> _] A] B] -> (hol.show-infix ==> (hol.show A) (hol.show B))
  [app [app [const conj _] A] B] -> (hol.show-infix and (hol.show A) (hol.show B))
  [app [app [const disj _] A] B] -> (hol.show-infix or (hol.show A) (hol.show B))
  [app [const B T] X] -> (let S (hol.string-of [app [const B T] X])
                           (if (= S fail) [B (hol.show X)] S))
    where (element? B [string.0 string.1])
  [app F X] -> (hol.show-app F [(hol.show X)]))

(define hol.show-app
  [app F X] Args -> (hol.show-app F [(hol.show X) | Args])
  F Args -> [(hol.show F) | Args])

(define hol.show-binder
  Q N [Q | Rest] -> [Q N | Rest]
  Q N B -> [Q N B])

(define hol.show-infix
  Op A [Op | Rest] -> [Op A | Rest]
  Op A B -> [Op A B])

(define hol.print-thm
  Th -> (output "~A |- ~A~%" (map (/. H (hol.show H)) (hol.thm-hyps Th))
                             (hol.show (hol.thm-concl Th))))

\\ --- Small helpers ---

(define hol.lhs Th -> (hd (hol.dest-eq (hol.thm-concl Th))))
(define hol.rhs Th -> (hd (tl (hol.dest-eq (hol.thm-concl Th)))))

(define hol.app-list
  F [] -> F
  F [X | Xs] -> (hol.app-list [app F X] Xs))

(define hol.head
  [app F _] -> (hol.head F)
  Tm -> Tm)

(define hol.args
  Tm -> (hol.args-h Tm []))

(define hol.args-h
  [app F X] Acc -> (hol.args-h F [X | Acc])
  _ Acc -> Acc)

(define hol.fun-list
  [] Ty -> Ty
  [A | As] Ty -> [fun A (hol.fun-list As Ty)])

(define hol.abs-list
  [] B -> B
  [[var N Ty] | Vs] B -> [abs N Ty (hol.abs-list Vs B)])

(define hol.forall-list
  [] B -> B
  [[var N Ty] | Vs] B -> (hol.mk-forall N Ty (hol.forall-list Vs B)))

(define hol.conj-list
  [] -> (hol.true-tm)
  [A] -> A
  [A | As] -> (hol.mk-and A (hol.conj-list As)))

(define hol.imp-list
  [] B -> B
  [A | As] B -> (hol.mk-imp A (hol.imp-list As B)))

(define hol.exists?
  [app [const ~ _] [app [const ! _] [abs _ _ _]]] -> true
  _ -> false)

(define hol.const-app?
  N [app F _] -> (hol.const-app? N F)
  N [const N _] -> true
  _ _ -> false)

\\ A variable like V whose name none of Avoid has.
(define hol.variant
  Avoid [var N Ty] -> (if (hol.some? (/. V (= (hd (tl V)) N)) Avoid)
                          [var (hol.fresh-name N Avoid) Ty]
                          [var N Ty]))

(define hol.var-of-binder
  Avoid [abs N Ty B] -> (let V (hol.variant Avoid [var N Ty])
                          [V (if (= V [var N Ty]) B (hol.subst-term [[[var N Ty] V]] B))]))

\\ |- A, then A |- C, to C.
(define hol.cut
  Th1 Th2 -> (hol.r-eq-mp (hol.r-deduct-antisym Th1 Th2) Th1))

\\ q |- p and p |- q, to p = q.
(define hol.iff
  ThP ThQ -> (hol.r-deduct-antisym ThP ThQ))

(define hol.undisch
  Th -> (hol.r-mp Th (hol.r-assume (hd (hol.dest-imp (hol.thm-concl Th))))))

(define hol.spec
  [] Th -> Th
  [T | Ts] Th -> (hol.spec Ts (hol.forall-elim T Th)))

(define hol.gen
  [] Th -> Th
  [V | Vs] Th -> (hol.forall-intro V (hol.gen Vs Th)))

(define hol.conjuncts
  Th -> (if (hol.and? (hol.thm-concl Th))
            [(hol.conj-eliml Th) | (hol.conjuncts (hol.conj-elimr Th))]
            [Th]))

(define hol.and?
  [app [app [const conj _] _] _] -> true
  _ -> false)

(define hol.conj-thms
  [Th] -> Th
  [Th | Ths] -> (hol.conj-intro Th (hol.conj-thms Ths)))

(define hol.eqf-intro
  ThNot -> (let A (hol.dest-not (hol.thm-concl ThNot))
             (hol.iff (hol.efq (hol.r-assume (hol.false-tm)) A)
                      (hol.not-elim ThNot (hol.r-assume A)))))

\\ --- Matching ---
\\ The answer is [TermSub TypeSub] or the symbol fail.

(define hol.match
  Fixed Pat Tm -> (hol.match-h Fixed [] Pat Tm [[] (map (/. V [V V]) (hol.vars-tyvars Fixed))]))

(define hol.vars-tyvars
  [] -> []
  Vs -> (hol.tys-tyvars (map (/. V (hd (tl (tl V)))) Vs)))

(define hol.match-h
  _ _ _ _ fail -> fail
  Fixed Bs [var N Ty] Tm [S T] ->
    (let B (hol.bound-to [var N Ty] Bs)
      (cases (cons? B) (if (= Tm (hd B)) [S T] fail)
             (hol.some? (/. P (= (hd (tl P)) Tm)) Bs) fail
             (element? [var N Ty] Fixed) (if (= Tm [var N Ty]) [S T] fail)
             true
               (let T1 (hol.match-type Ty (hol.type-of Tm) T)
                    Old (hol.assoc-pair [var N Ty] S)
                 (cases (= T1 fail) fail
                        (cons? Old) (if (hol.alpha-eq? (hd (tl Old)) Tm) [S T1] fail)
                        (hol.mentions? (map (/. P (hd (tl P))) Bs) Tm) fail
                        true [[[[var N Ty] Tm] | S] T1]))))
  _ _ [const N Ty] [const N Ty2] [S T] ->
    (let T1 (hol.match-type Ty Ty2 T) (if (= T1 fail) fail [S T1]))
  Fixed Bs [app F X] [app G Y] ST ->
    (hol.match-h Fixed Bs X Y (hol.match-h Fixed Bs F G ST))
  Fixed Bs [abs N Ty B] [abs M Ty2 C] [S T] ->
    (let T1 (hol.match-type Ty Ty2 T)
      (if (= T1 fail)
          fail
          (hol.match-h Fixed [[[var N Ty] [var M Ty2]] | Bs] B C [S T1])))
  _ _ _ _ _ -> fail)

(define hol.bound-to
  _ [] -> []
  V [[V W] | _] -> [W]
  V [_ | Bs] -> (hol.bound-to V Bs))

(define hol.mentions?
  [] _ -> false
  Vs Tm -> (let Free (hol.fvars Tm) (hol.some? (/. V (element? V Free)) Vs)))

(define hol.match-type
  [tyvar N] Ty T -> (let Old (hol.assoc-pair [tyvar N] T)
                      (cases (empty? Old) [[[tyvar N] Ty] | T]
                             (= (hd (tl Old)) Ty) T
                             true fail))
  Ty Ty T -> T  where (not (cons? Ty))
  [Op | As] [Op | Bs] T -> (hol.match-types As Bs T)
  _ _ _ -> fail)

(define hol.match-types
  _ _ fail -> fail
  [] [] T -> T
  [A | As] [B | Bs] T -> (hol.match-types As Bs (hol.match-type A B T))
  _ _ _ -> fail)

(define hol.trivial-type-sub?
  [] -> true
  [[T T] | Rest] -> (hol.trivial-type-sub? Rest)
  _ -> false)

(define hol.trivial-term-sub?
  [] -> true
  [[V V] | Rest] -> (hol.trivial-term-sub? Rest)
  _ -> false)

(define hol.inst-sub
  [S T] Th ->
    (let Th1 (if (hol.trivial-type-sub? T) Th (hol.r-inst-type T Th))
         S1 (map (/. P [(hol.subst-term-ty T (hd P)) (hd (tl P))]) S)
      (if (hol.trivial-term-sub? S1) Th1 (hol.r-inst S1 Th1))))

(define hol.inst-sub-term
  [S T] Tm -> (hol.subst-term (map (/. P [(hol.subst-term-ty T (hd P)) (hd (tl P))]) S)
                              (hol.subst-term-ty T Tm)))

\\ --- Rewrite rules ---
\\ [Head Lhs Conditions Theorem Fixed Permutative], where the theorem is
\\ Lhs = Rhs with the conditions among its hypotheses.

(define hol.rules
  Th -> (hol.rules-h (hol.fvars-list (hol.thm-hyps Th)) [] Th))

(define hol.rules-h
  Fixed Cs Th ->
    (let C (hol.thm-concl Th)
      (hol.rules-c Fixed Cs Th C)))

(define hol.rules-c
  Fixed Cs Th [app [const ! _] [abs N Ty B]] ->
    (let V (hol.variant (append Fixed (append (hol.fvars-list Cs) (hol.fvars B))) [var N Ty])
      (hol.rules-h Fixed Cs (hol.forall-elim V Th)))
  Fixed Cs Th [app [app [const conj _] _] _] ->
    (append (hol.rules-h Fixed Cs (hol.conj-eliml Th))
            (hol.rules-h Fixed Cs (hol.conj-elimr Th)))
  Fixed Cs Th [app [app [const ==> _] A] _] -> (hol.rules-h Fixed (append Cs [A]) (hol.undisch Th))
  Fixed Cs Th [app [const ~ _] [app [app [const = _] L] R]] ->
    (append (hol.rule Fixed Cs (hol.eqf-intro Th))
            (hol.rule Fixed Cs (hol.eqf-intro (hol.not-sym Th))))
  Fixed Cs Th [app [const ~ _] _] -> (hol.rule Fixed Cs (hol.eqf-intro Th))
  _ _ _ [const hol-true _] -> []
  \\ c x = v, with c a constructor, replaces the variable v
  Fixed Cs Th [app [app [const = Ty] L] R] -> (hol.rule Fixed Cs (hol.hol-sym Th))
    where (and (hol.constructor? (hol.head L)) (hol.usable-lhs? Fixed R L) (= (hd R) var))
  Fixed Cs Th [app [app [const = Ty] L] R] ->
    (if (hol.usable-lhs? Fixed L R)
        (hol.rule Fixed Cs Th)
        (hol.rule Fixed Cs (hol.hol-eqt-intro Th)))
  Fixed Cs Th _ -> (hol.rule Fixed Cs (hol.hol-eqt-intro Th)))

(define hol.constructor?
  [const N _] -> (trap-error (get N hol.constructor) (/. E false))
  _ -> false)

(define hol.not-sym
  Th -> (let LR (hol.dest-eq (hol.dest-not (hol.thm-concl Th)))
             RL (hol.mk-eq (hd (tl LR)) (hd LR))
          (hol.not-intro (hol.r-disch RL (hol.not-elim Th (hol.hol-sym (hol.r-assume RL)))))))

(define hol.usable-lhs?
  Fixed [var N Ty] R -> (and (element? [var N Ty] Fixed)
                             (not (element? [var N Ty] (hol.fvars R))))
  _ [const N _] R -> (not (element? N (hol.term-consts R)))
  Fixed L R -> (not (hol.subterm? L R)))

(define hol.subterm?
  A B -> true  where (hol.alpha-eq? A B)
  A [app F X] -> (or (hol.subterm? A F) (hol.subterm? A X))
  A [abs _ _ B] -> (hol.subterm? A B)
  _ _ -> false)

(define hol.rule
  Fixed Cs Th ->
    (let LR (hol.dest-eq (hol.thm-concl Th))
         L (hd LR)
         R (hd (tl LR))
         Free (append Fixed (hol.fvars L))
      (cases (not (hol.subset? (hol.fvars-list [R | Cs]) Free)) []
             (not (hol.subset? (hol.term-tyvars R)
                               (append (hol.vars-tyvars Fixed) (hol.term-tyvars L)))) []
             true [[(hol.rule-head L) L Cs Th Fixed (hol.permutes? Fixed L R)]])))

(define hol.rule-head
  Tm -> (let H (hol.head Tm)
          (if (= (hd H) abs) abs (hd (tl H)))))

(define hol.permutes?
  Fixed L R -> (and (not (= fail (hol.match Fixed L R))) (not (= fail (hol.match Fixed R L)))))

\\ A total order on terms up to the names of bound variables, for rules such as
\\ x + y = y + x, which are used only to make a term smaller.
(define hol.before?
  A B -> (= (hol.compare A B) less))

(define hol.compare
  A A -> same
  [app F X] [app G Y] -> (let C (hol.compare F G) (if (= C same) (hol.compare X Y) C))
  [abs _ _ A] [abs _ _ B] -> (hol.compare A B)
  [K N | _] [K M | _] -> (hol.compare-strings (str N) (str M))  where (element? K [var const])
  A B -> (if (< (hol.rank (hd A)) (hol.rank (hd B))) less more))

(define hol.rank
  const -> 0
  var -> 1
  app -> 2
  abs -> 3)

(define hol.compare-strings
  "" "" -> same
  "" _ -> less
  _ "" -> more
  (@s A As) (@s B Bs) -> (cases (= A B) (hol.compare-strings As Bs)
                                (< (string->n A) (string->n B)) less
                                true more))

\\ A table from head symbols to rules. New rules go first.
(define hol.add-rules
  Rs Table -> (hol.foldl (/. T R (hol.add-rule R T)) Table (reverse Rs)))

(define hol.add-rule
  R [] -> [[(hd R) [R]]]
  R [[H Rs] | T] -> [[H [R | Rs]] | T]  where (= H (hd R))
  R [E | T] -> [E | (hol.add-rule R T)])

(define hol.rules-for
  Tm Table -> (let Hit (hol.assoc-pair (hol.rule-head Tm) Table)
                (if (empty? Hit) [] (hd (tl Hit)))))

\\ --- The simplifier ---
\\ A simpset is [Table Avoid Depth]. A conversion gives |- t = t' or the symbol
\\ same. Avoid holds the free variables of hypotheses. Depth limits conditions
\\ within conditions; -1 means beta reduction only.

(set hol.*steps* 0)
(set hol.*max-steps* 20000)

(define hol.simpset
  Ths -> (hol.add-thms Ths (value hol.*basic*)))

(define hol.add-thms
  Ths [Table Avoid Depth] ->
    [(hol.foldl (/. T Th (hol.add-rules (hol.rules Th) T)) Table Ths)
     (hol.foldl (/. A Th (hol.union-list (hol.fvars-list (hol.thm-hyps Th)) A)) Avoid Ths)
     Depth])

(define hol.then-conv
  same Th -> Th
  Th same -> Th
  Th1 Th2 -> (hol.r-trans Th1 Th2))

(define hol.after
  same Tm -> Tm
  Th _ -> (hol.rhs Th))

(define hol.conv-thm
  same Tm -> (hol.r-refl Tm)
  Th _ -> Th)

(define hol.simp-conv
  SS Tm -> (let Th1 (hol.simp-parts SS Tm)
                Tm1 (hol.after Th1 Tm)
                Th2 (hol.simp-root SS Tm1)
             (if (= Th2 same)
                 Th1
                 (let _ (hol.count-step)
                   (hol.then-conv (hol.then-conv Th1 Th2)
                                  (hol.simp-conv SS (hol.rhs Th2)))))))

(define hol.count-step
  -> (if (> (value hol.*steps*) (value hol.*max-steps*))
         (error "hol: the simplifier is probably looping")
         (set hol.*steps* (+ 1 (value hol.*steps*)))))

(define hol.simp-parts
  SS [app [app [const ==> T] A] B] -> (hol.simp-imp SS A B)
  SS [app [app [app [const cond T] C] A] B] -> (hol.simp-cond SS [const cond T] C A B)
    where (= same (hol.simp-root SS [const cond T]))
  \\ The body of a quantifier stays an abstraction, and ?x. B stays in one piece.
  SS [app [const ~ T] [app [const ! U] [abs N Ty [app [const ~ T] B]]]] ->
    (hol.comb same
      (hol.comb same
        (hol.simp-abs SS N Ty [app [const ~ T] B]
          (/. S1 Tm (hol.comb same (hol.simp-conv S1 (hd (tl (tl Tm)))) [const ~ T] (hd (tl (tl Tm))))))
        [const ! U] [abs N Ty [app [const ~ T] B]])
      [const ~ T] [app [const ! U] [abs N Ty [app [const ~ T] B]]])
  SS [app [const Q T] [abs N Ty B]] ->
    (hol.comb same (hol.simp-parts SS [abs N Ty B]) [const Q T] [abs N Ty B])
    where (element? Q [! @])
  SS [app F X] -> (hol.comb (hol.simp-conv SS F) (hol.simp-conv SS X) F X)
  SS [abs N Ty B] -> (hol.simp-abs SS N Ty B (fn hol.simp-conv))
  _ _ -> same)

\\ Convert under a binder, renaming it if an assumption in use mentions it.
(define hol.simp-abs
  SS N Ty B Conv ->
    (let VB (if (element? [var N Ty] (hd (tl SS)))
                (hol.var-of-binder (append (hd (tl SS)) (hol.fvars B)) [abs N Ty B])
                [[var N Ty] B])
         Th (Conv SS (hd (tl VB)))
      (if (= Th same) same (hol.r-trans (hol.r-refl [abs N Ty B]) (hol.r-abs (hd VB) Th)))))

(define hol.comb
  same same _ _ -> same
  same ThX F _ -> (hol.r-mk-comb (hol.r-refl F) ThX)
  ThF same _ X -> (hol.r-mk-comb ThF (hol.r-refl X))
  ThF ThX _ _ -> (hol.r-mk-comb ThF ThX))

(define hol.simp-imp
  SS A B -> (let ThA (hol.simp-conv SS A)
                 A1 (hol.after ThA A)
                 ThB (if (element? A1 [(hol.false-tm) (hol.true-tm)])
                         same
                         (hol.simp-conv (if (= (hd (tl (tl SS))) -1)
                                            SS
                                            (hol.add-thms [(hol.r-assume A1)] SS))
                                        B))
                 Part (hol.comb (hol.comb same ThA (hol.imp-tm) A) same [app (hol.imp-tm) A] B)
              (if (= ThB same)
                  Part
                  (hol.then-conv Part
                    (hol.r-mp (hol.r-inst [[[var p bool] A1] [[var q bool] B]
                                           [[var r bool] (hol.rhs ThB)]]
                                          (hol.thm imp-cong))
                              (hol.r-disch A1 ThB))))))

(define hol.simp-cond
  SS K C A B -> (let ThC (hol.simp-conv SS C)
                     C1 (hol.after ThC C)
                     Known (element? C1 [(hol.false-tm) (hol.true-tm)])
                     ThK (hol.comb same ThC K C)
                     ThA (if Known same (hol.simp-conv SS A))
                     ThB (if Known same (hol.simp-conv SS B))
                  (hol.comb (hol.comb ThK ThA [app K C] A) ThB [app [app K C] A] B)))

(define hol.simp-root
  _ [app [abs N Ty B] X] -> (hol.hol-beta-conv [app [abs N Ty B] X])
  [_ _ -1] _ -> same
  _ [abs N Ty [app F [var N Ty]]] -> (hol.eta F)  where (not (hol.mentions? [[var N Ty]] F))
  SS [app [const ! T] [abs N Ty B]] ->
    (let Th (hol.forall-conv N Ty B)
      (if (= Th same)
          (hol.try-rules SS [app [const ! T] [abs N Ty B]] (hol.rules-for [const ! T] (hd SS)))
          Th))
  SS [app [const ~ T] [app [const ! U] [abs N Ty [app [const ~ T] B]]]] ->
    (let Tm [app [const ~ T] [app [const ! U] [abs N Ty [app [const ~ T] B]]]]
         Th (hol.exists-conv Tm N Ty B)
      (if (= Th same) (hol.try-rules SS Tm (hol.rules-for Tm (hd SS))) Th))
  \\ ~ !x. B is written ?x. ~ B
  _ [app [const ~ T] [app [const ! U] [abs N Ty B]]] ->
    (hol.proper-exists [app [const ~ T] [app [const ! U] [abs N Ty B]]])
  SS Tm -> (hol.try-rules SS Tm (hol.rules-for Tm (hd SS))))

\\ (!z. z = a ==> p z) is p a.
(define hol.forall-conv
  N Ty [app [app [const ==> _] [app [app [const = _] [var N Ty]] A]] B] ->
    (hol.at-predicate forall-one-point N Ty A B)
    where (not (hol.mentions? [[var N Ty]] A))
  N Ty [app [app [const ==> _] [app [app [const = _] A] [var N Ty]]] B] ->
    (hol.at-predicate forall-one-point-sym N Ty A B)
    where (not (hol.mentions? [[var N Ty]] A))
  _ _ _ -> same)

\\ An instance of a theorem about p : 'a -> bool and a : 'a, beta reduced.
(define hol.at-predicate
  Name N Ty A B ->
    (hol.beta-thm (hol.r-inst [[[var p [fun Ty bool]] [abs N Ty B]] [[var a Ty] A]]
                              (hol.r-inst-type [[[tyvar 'a] Ty]] (hol.thm Name)))))

\\ (?z. p) is p, and (?z. z = a and p z) is p a, wherever the equation stands.
(define hol.exists-conv
  Tm N Ty B ->
    (let V [var N Ty]
      (if (hol.mentions? [V] B)
          (let Found (hol.find-equation V (hol.r-assume B))
            (if (= Found same)
                same
                (let Th (hol.at-predicate exists-one-point N Ty (hol.rhs Found) B)
                  (hol.r-trans (hol.r-refl Tm)
                    (hol.r-mp Th (hol.forall-intro V (hol.r-disch B Found)))))))
          (hol.r-trans (hol.r-refl Tm)
            (hol.r-inst [[[var p bool] B]]
                        (hol.r-inst-type [[[tyvar 'a] Ty]] (hol.thm exists-const)))))))

\\ From B |- a conjunction, B |- V = a for some a without V.
(define hol.find-equation
  V Th -> (hol.find-equation-h V Th (hol.thm-concl Th)))

(define hol.find-equation-h
  V Th [app [app [const conj _] A] B] ->
    (let R (hol.find-equation V (hol.conj-eliml Th))
      (if (= R same) (hol.find-equation V (hol.conj-elimr Th)) R))
  V Th [app [const ~ _] [app [const ! _] [abs N Ty [app [const ~ _] B]]]] ->
    (let WB (hol.var-of-binder (hol.fvars-list [V | (hol.thm-hyps Th)]) [abs N Ty B])
         R (hol.find-equation V (hol.r-assume (hd (tl WB))))
      (if (or (= R same) (hol.mentions? [(hd WB)] (hol.thm-concl R)))
          same
          (hol.exists-elim-step Th (hd (tl (hd WB))) R)))
  V Th [app [app [const = _] V] A] -> Th  where (not (hol.mentions? [V] A))
  V Th [app [app [const = _] A] V] -> (hol.hol-sym Th)  where (not (hol.mentions? [V] A))
  _ _ _ -> same)

(define hol.try-rules
  _ _ [] -> same
  SS Tm [[_ Lhs Cs Th Fixed Perm] | Rs] ->
    (let M (hol.match Fixed Lhs Tm)
      (if (= M fail)
          (hol.try-rules SS Tm Rs)
          (let Res (hol.solve-conditions SS Cs M (hol.inst-sub M Th))
            (cases (= Res fail) (hol.try-rules SS Tm Rs)
                   (and Perm (not (hol.before? (hol.rhs Res) Tm))) (hol.try-rules SS Tm Rs)
                   true (hol.r-trans (hol.r-refl Tm) Res))))))

(define hol.solve-conditions
  _ [] _ Th -> Th
  [_ _ 0] _ _ _ -> fail
  [Table Avoid Depth] [C | Cs] M Th ->
    (let C1 (hol.inst-sub-term M C)
         ThC (hol.simp-conv [Table Avoid (- Depth 1)] C1)
      (if (= (hol.after ThC C1) (hol.true-tm))
          (hol.solve-conditions [Table Avoid Depth] Cs M
            (hol.cut (hol.hol-eqt-elim (hol.conv-thm ThC C1)) Th))
          fail)))

\\ |- t to |- t', by simplifying with the given theorems.
(define hol.simp-thm
  Ths Th -> (let C (hol.simp-conv (hol.simpset Ths) (hol.thm-concl Th))
              (if (= C same) Th (hol.r-eq-mp C Th))))

\\ Beta reduction alone.
(define hol.beta-thm
  Th -> (let C (hol.simp-conv [[] [] -1] (hol.thm-concl Th))
          (if (= C same) Th (hol.r-eq-mp C Th))))

\\ --- Named theorems ---

(define hol.save
  Name Th -> (do (put Name hol.theorem Th) Th))

(define hol.thm
  Name -> (trap-error (get Name hol.theorem) (/. E (error "hol: no theorem named ~A" Name))))

(define hol.thms
  Names -> (map (/. N (if (symbol? N) (hol.thm N) N)) Names))

\\ Add theorems to those the simplifier always uses.
(define hol.simp-always
  Ths -> (do (set hol.*basic* (hol.add-thms Ths (value hol.*basic*))) ok))

\\ --- Goals and proof scripts ---
\\ A goal is [Assumptions Conclusion], with assumptions [Name Formula]. A tactic
\\ takes a goal to [Goals Justify], where Justify turns their theorems into the
\\ goal's. A script is a list of tactics. A step applies to every goal the one
\\ before it left, unless it is [cases Script1 ... ScriptN], one for each.

(define hol.theorem
  Name S Script -> (hol.save Name (hol.prove S Script)))

(define hol.prove
  S Script -> (hol.prove-fm (hol.fm S) Script))

(define hol.prove-fm
  Fm Script ->
    (let _ (set hol.*steps* 0)
         Th (hol.run Script [[] Fm])
      (if (and (empty? (hol.thm-hyps Th)) (hol.alpha-eq? Fm (hol.thm-concl Th)))
          \\ with the bound variables named as they were written
          (hol.r-eq-mp (hol.r-refl Fm) Th)
          (error "hol.prove: the tactics proved something else"))))

(define hol.run
  [] G -> (do (hol.print-goal G) (error "hol.prove: this goal is left"))
  [[cases | Scripts]] G -> (do (hol.print-goal G) (error "hol.prove: cases, but one goal"))
  [Tac | Rest] G -> (let R (Tac G)
                      ((hd (tl R)) (hol.run-all (hd R) Rest))))

(define hol.run-all
  [] _ -> []
  Gs [[cases | Scripts] | Rest] ->
    (if (= (length Gs) (length Scripts))
        (hol.run-each Gs Scripts Rest)
        (do (map (/. G (hol.print-goal G)) Gs)
            (error "hol.prove: ~A goals but ~A cases" (length Gs) (length Scripts))))
  Gs Rest -> (map (/. G (hol.run Rest G)) Gs))

(define hol.run-each
  [] [] _ -> []
  [G | Gs] [S | Ss] Rest -> [(hol.run (append S Rest) G) | (hol.run-each Gs Ss Rest)])

(define hol.print-goal
  [As C] -> (do (output "~%")
                (map (/. A (output "  ~A: ~A~%" (hd A) (hol.show (hd (tl A))))) (reverse As))
                (output "  ---------~%  ~A~%" (hol.show C))))

(define hol.goal-vars
  [As C] -> (hol.fvars-list [C | (map (/. A (hd (tl A))) As)]))

(define hol.asm
  Name [As _] -> (let Hit (hol.assoc-pair Name As)
                   (if (empty? Hit)
                       (error "hol: no assumption named ~A" Name)
                       (hol.r-assume (hd (tl Hit))))))

(define hol.without
  _ [] -> []
  Name [[Name _] | As] -> As
  Name [A | As] -> [A | (hol.without Name As)])

(define hol.one
  G J -> [[G] (/. Ths (J (hd Ths)))])

(define hol.done
  Th -> [[] (/. Ths Th)])

\\ --- Tactics ---

\\ Name the next bound variables and hypotheses of the goal, in order.
(define hol.intros
  [] G -> (hol.one G (/. Th Th))
  [N | Ns] G -> (hol.then-one (hol.intro N G) (hol.intros Ns)))

\\ Apply a tactic to the only goal left.
(define hol.then-one
  [[G] J] Tac -> (let R (Tac G)
                   [(hd R) (/. Ths (J [((hd (tl R)) Ths)]))]))

(define hol.intro
  N [As [app [const ! T] [abs X Ty B]]] ->
    (let V [var N Ty]
         B1 (if (= N X) B (hol.subst-term [[[var X Ty] V]] B))
      (if (hol.some? (/. W (= (hd (tl W)) N)) (hol.goal-vars [As [app [const ! T] [abs X Ty B]]]))
          (error "hol.intro: the name ~A is taken" N)
          (hol.one [As B1] (/. Th (hol.forall-intro V Th)))))
  N [As [app [app [const ==> _] A] B]] -> (hol.one [[[N A] | As] B] (/. Th (hol.r-disch A Th)))
  N [As [app [const ~ _] A]] ->
    (hol.one [[[N A] | As] (hol.false-tm)] (/. Th (hol.not-intro (hol.r-disch A Th))))
  N G -> (do (hol.print-goal G) (error "hol.intro: nothing to name ~A" N)))

\\ Close a goal by contradiction or because it is an assumption.
(define hol.contradiction
  [As C] ThF -> (hol.done (hol.efq ThF C)))

(define hol.goal-simpset
  Ths As -> (hol.add-thms (map (/. A (hol.r-assume (hd (tl A)))) As) (hol.simpset Ths)))

\\ Simplify the goal, using the theorems named and every assumption.
(define hol.simp
  Names [As C] -> (hol.simp-with (hol.goal-simpset (hol.thms Names) As) [As C]))

\\ The same without the assumptions.
(define hol.rewrite
  Names [As C] -> (hol.simp-with (hol.simpset (hol.thms Names)) [As C]))

\\ Rewrite the goal once over with one assumption and nothing else.
(define hol.asm-rewrite
  N G -> (hol.simp-with (hol.add-thms [(hol.asm N G) (hol.r-refl [var x [tyvar tvar-a]])] [[] [] 0]) G))

(define hol.simp-with
  SS [As C] ->
    (let Th (hol.simp-conv SS C)
         C1 (hol.after Th C)
      (cases (= C1 (hol.true-tm)) (hol.done (hol.hol-eqt-elim (hol.conv-thm Th C)))
             (= Th same) (hol.one [As C] (/. T T))
             true (hol.one [As C1] (/. T (hol.r-eq-mp (hol.hol-sym Th) T))))))

\\ Simplify one assumption with the others.
(define hol.simp-at
  N Names G ->
    (let R (hol.simp-at-h N Names G)
      (if (= R same) (hol.one G (/. T T)) R)))

(define hol.simp-at-h
  N Names [As C] ->
    (let ThA (hol.asm N [As C])
         A (hol.thm-concl ThA)
         Rest (hol.without N As)
         Th (hol.simp-conv (hol.goal-simpset (hol.thms Names) Rest) A)
      (if (= Th same) same (hol.replace N (hol.r-eq-mp Th ThA) [As C]))))

\\ Put a theorem in the place of an assumption it follows from.
(define hol.replace
  N Th [As C] ->
    (let A (hol.thm-concl Th)
         Rest (hol.without N As)
      (cases (= A (hol.false-tm)) (hol.contradiction [As C] Th)
             (= A (hol.true-tm)) (hol.one [Rest C] (/. T T))
             true (hol.one [[[N A] | Rest] C] (/. T (hol.cut-if Th T))))))

(define hol.cut-if
  Th T -> (if (hol.some? (/. H (hol.alpha-eq? H (hol.thm-concl Th))) (hol.thm-hyps T))
              (hol.cut Th T)
              T))

\\ Add a theorem, which may use the assumptions, as a new assumption.
(define hol.note
  N Th [As C] -> (hol.one [[[N (hol.thm-concl Th)] | As] C] (/. T (hol.cut-if Th T))))

\\ Instantiate the types of Th so that it can be specialised to these terms.
(define hol.fit-types
  Tms Th -> (let T (hol.fit-types-h Tms (hol.thm-concl Th) [])
              (cases (= T fail) (error "hol: wrong types for ~A" (hol.show (hol.thm-concl Th)))
                     (hol.trivial-type-sub? T) Th
                     true (hol.r-inst-type T Th))))

(define hol.fit-types-h
  _ _ fail -> fail
  [] _ T -> T
  [P | Ps] [app [const ! _] [abs _ Ty B]] T ->
    (hol.fit-types-h Ps B (hol.match-type Ty (hol.type-of P) T))
  _ _ _ -> (error "hol: more terms than quantified variables"))

(define hol.specialise
  Tms Th -> (hol.spec Tms (hol.fit-types Tms Th)))

\\ A fact specialised to the given terms, as a new assumption.
(define hol.use-theorem
  New N Ss G ->
    (let Vars (hol.goal-vars G)
      (hol.note New (hol.beta-thm (hol.specialise (map (/. S (hol.tm-in Vars S)) Ss) (hol.fact N G))) G)))

\\ Give the theorem of an assumption to a function that returns a tactic.
(define hol.use
  N F G -> ((F (hol.asm N G)) G))

\\ From an assumed f = g, the new assumption f x y = g x y.
(define hol.apply-both
  New N Xs G ->
    (let Vars (hol.goal-vars G)
      (hol.note New (hol.beta-thm (hol.foldl (/. Th X (hol.hol-ap-thm Th
                                        (hol.tm-in Vars [: X (hd (tl (hol.type-of (hol.lhs Th))))])))
                                      (hol.fact N G) Xs))
                G)))

(define hol.drop
  N [As C] -> (hol.one [(hol.without N As) C] (/. T T)))

\\ State a fact, prove it with its own script, and go on with it assumed.
(define hol.have
  N S Script G ->
    (let Fm (hol.fm-in (hol.goal-vars G) S)
         Th (hol.run Script [(hd G) Fm])
      (hol.note N Th G)))

\\ A fact is a theorem, or the name of an assumption or of a saved theorem.
(define hol.fact
  N [As _] -> N  where (not (symbol? N))
  N [As C] -> (if (empty? (hol.assoc-pair N As)) (hol.thm N) (hol.asm N [As C])))

\\ Use a fact !xs. A ==> B ==> C whose C matches the goal; A and B are left.
\\ If the fact is a conjunction, the first part that matches is used.
(define hol.apply
  N [As C] ->
    (let Th (hol.fact N [As C])
         R (hol.apply-find (hol.fvars-list (hol.thm-hyps Th)) [] Th C)
         _ (if (= R fail)
               (do (hol.print-goal [As C])
                   (error "hol.apply: no match for ~A" (hol.show (hol.thm-concl Th))))
               ok)
         Inst (hol.inst-sub (hd R) (hd (tl R)))
         Conds (map (/. A (hol.inst-sub-term (hd R) A)) (hd (tl (tl R))))
      [(map (/. A [As A]) Conds)
       (/. Ths (hol.foldl (/. T P (hol.cut-if P T)) Inst Ths))]))

(define hol.apply-find
  Fixed Cs Th Goal ->
    (let M (hol.match Fixed (hol.thm-concl Th) Goal)
      (if (= M fail)
          (hol.apply-next Fixed Cs Th (hol.thm-concl Th) Goal)
          [M Th Cs])))

(define hol.apply-next
  Fixed Cs Th [app [const ! _] [abs N Ty B]] Goal ->
    (let V (hol.variant (append Fixed (append (hol.fvars-list Cs) (hol.fvars B))) [var N Ty])
      (hol.apply-find Fixed Cs (hol.forall-elim V Th) Goal))
  Fixed Cs Th [app [app [const ==> _] A] _] Goal ->
    (hol.apply-find Fixed (append Cs [A]) (hol.undisch Th) Goal)
  Fixed Cs Th [app [app [const conj _] _] _] Goal ->
    (let R (hol.apply-find Fixed Cs (hol.conj-eliml Th) Goal)
      (if (= R fail) (hol.apply-find Fixed Cs (hol.conj-elimr Th) Goal) R))
  _ _ _ _ _ -> fail)

\\ From a fact !xs. A ==> B and facts that match A and the premises after it,
\\ a new assumption.
(define hol.forward
  New N Hs G -> (hol.note New (hol.resolve-with N Hs G) G))

(define hol.resolve-with
  N Hs G ->
    (hol.foldl (/. Th H (let R (hol.mp-match Th (hol.fact H G))
                          (if (= R fail)
                              (do (hol.print-goal G)
                                  (error "hol.forward: ~A does not fit ~A" H
                                         (hol.show (hol.thm-concl Th))))
                              R)))
               (hol.fresh-types (hol.fact N G)) Hs))

\\ Rename type variables that are not in hypotheses, so that they cannot be
\\ confused with those of the goal when only some are instantiated.
(define hol.fresh-types
  Th -> (let Held (mapcan (fn hol.term-tyvars) (hol.thm-hyps Th))
             Free (hol.without-all Held (hol.term-tyvars (hol.thm-concl Th)))
          (if (empty? Free)
              Th
              (hol.r-inst-type (map (/. V [V [tyvar (gensym 't)]]) Free) Th))))

\\ Use a fact as hol.apply does, after settling its first premises as
\\ hol.forward does.
(define hol.apply-to
  N Hs G -> (hol.apply (hol.resolve-with N Hs G) G))

(define hol.mp-match
  Th ThA -> (hol.mp-match-h (hol.fvars-list (hol.thm-hyps Th)) [] Th ThA (hol.thm-concl Th)))

(define hol.mp-match-h
  Fixed Vs Th ThA [app [const ! _] [abs N Ty B]] ->
    (let V (hol.variant (append Fixed (append Vs (append (hol.fvars B) (hol.fvars-list
                          [(hol.thm-concl ThA) | (hol.thm-hyps ThA)])))) [var N Ty])
         Th1 (hol.forall-elim V Th)
      (hol.mp-match-h Fixed [V | Vs] Th1 ThA (hol.thm-concl Th1)))
  Fixed Vs Th ThA [app [app [const conj _] A] B] ->
    (let R (hol.mp-match-h Fixed Vs (hol.conj-eliml Th) ThA A)
      (if (= R fail) (hol.mp-match-h Fixed Vs (hol.conj-elimr Th) ThA B) R))
  Fixed Vs Th ThA [app [app [const ==> _] A] B] ->
    (let M (hol.match Fixed A (hol.thm-concl ThA))
      (if (= M fail)
          fail
          (let Left (hol.filter-list (/. V (empty? (hol.assoc-pair V (hd M)))) (reverse Vs))
            (hol.gen (map (/. V (hol.subst-term-ty (hd (tl M)) V)) Left)
                     (hol.r-mp (hol.inst-sub M Th) ThA)))))
  _ _ _ _ _ -> fail)

\\ A goal and B into A and B.
(define hol.split
  [As C] -> (let AB (hol.dest-and C)
              [(map (/. X [As X]) AB) (/. Ths (hol.conj-intro (hd Ths) (hd (tl Ths))))]))

(define hol.left
  [As C] -> (let AB (hol.dest-or C)
              (hol.one [As (hd AB)] (/. Th (hol.or-introl Th (hd (tl AB)))))))

(define hol.right
  [As C] -> (let AB (hol.dest-or C)
              (hol.one [As (hd (tl AB))] (/. Th (hol.or-intror (hd AB) Th)))))

\\ Give the witness of a goal ?x. B.
(define hol.exists
  S G -> (hol.exists-h (hol.goal-vars G) S G))

(define hol.exists-h
  Vars S [As C] ->
    (let Ex (hol.proper-exists C)
         C1 (hol.after Ex C)
         Abs (hd (tl (hol.dest-forall (hol.dest-not C1))))
         W (hol.tm-in Vars [: S (hd (tl (tl Abs)))])
         B (hol.subst-term [[[var (hd (tl Abs)) (hd (tl (tl Abs)))] W]]
                           (hol.dest-not (hd (tl (tl (tl Abs))))))
      (hol.one [As B]
        (/. Th (let Done (hol.exists-intro C1 W Th)
                 (if (= Ex same) Done (hol.r-eq-mp (hol.hol-sym Ex) Done)))))))

\\ ~ !x. B is ?x. ~ B in disguise.
(define hol.proper-exists
  [app [const ~ _] [app [const ! _] [abs _ _ [app [const ~ _] _]]]] -> same
  [app [const ~ T] [app [const ! U] [abs N Ty B]]] ->
    (let Dbl (hol.hol-sym (hol.r-inst [[[var p bool] B]] (hol.thm not-not)))
      (hol.hol-ap-term [const ~ T] (hol.hol-ap-term [const ! U] (hol.r-abs [var N Ty] Dbl))))
  C -> (error "hol: not an existential formula: ~A" (hol.show C)))

\\ Take an assumption apart: A and B, A or B, or ?x. A. Names are for the parts.
(define hol.destruct
  N Names G -> (hol.destruct-h N Names (hol.thm-concl (hol.asm N G)) G))

(define hol.destruct-h
  N [N1 N2] [app [app [const conj _] A] B] [As C] ->
    (let Th (hol.asm N [As C])
         ThA (hol.conj-eliml Th)
         ThB (hol.conj-elimr Th)
      (hol.one [[[N2 B] [N1 A] | (hol.without N As)] C]
               (/. T (hol.cut-if ThA (hol.cut-if ThB T)))))
  N [N1 N2] [app [app [const disj _] A] B] [As C] ->
    (let Rest (hol.without N As)
      [[[[[N1 A] | Rest] C] [[[N2 B] | Rest] C]]
       (/. Ths (hol.or-elim (hol.asm N [As C])
                            (hol.r-disch A (hd Ths)) (hol.r-disch B (hd (tl Ths)))))])
  N [X N1] E [As C] ->
    (let Ex (hol.proper-exists E)
         ThE (if (= Ex same) (hol.asm N [As C]) (hol.r-eq-mp Ex (hol.asm N [As C])))
         Abs (hd (tl (hol.dest-forall (hol.dest-not (hol.thm-concl ThE)))))
         V [var X (hd (tl (tl Abs)))]
         _ (if (hol.some? (/. W (= (hd (tl W)) X)) (hol.goal-vars [As C]))
               (error "hol.destruct: the name ~A is taken" X)
               ok)
         B (hol.subst-term [[[var (hd (tl Abs)) (hd (tl (tl Abs)))] V]]
                           (hol.dest-not (hd (tl (tl (tl Abs))))))
      (hol.one [[[N1 B] | (hol.without N As)] C] (/. T (hol.exists-elim-step ThE X T))))
    where (hol.exists? E)
  N Names E G -> (do (hol.print-goal G) (error "hol.destruct: cannot split ~A into ~A" N Names)))

\\ Two goals: one assumes the formula, the other its negation.
(define hol.by-cases
  N S [As C] -> (hol.by-cases-fm N (hol.fm-in (hol.goal-vars [As C]) S) [As C]))

(define hol.by-cases-fm
  N P [As C] ->
    (let NotP (hol.mk-not P)
      [[[[[N P] | As] C] [[[N NotP] | As] C]]
       (/. Ths (hol.or-elim (hol.prove-lem P) (hol.r-disch P (hd Ths))
                                              (hol.r-disch NotP (hd (tl Ths)))))]))

\\ Two functions are equal if they agree everywhere.
(define hol.ext
  N [As C] ->
    (let LR (hol.dest-eq C)
         F (hd LR)
         G (hd (tl LR))
         V (hol.variant (hol.goal-vars [As C]) [var N (hd (tl (hol.type-of F)))])
      (hol.one [As (hol.mk-eq [app F V] [app G V])]
        (/. Th (hol.r-trans (hol.hol-sym (hol.eta F))
                            (hol.r-trans (hol.r-abs V Th) (hol.eta G)))))))

\\ |- (\x. f x) = f
(define hol.eta
  F -> (let Ty (hol.type-of F)
         (hol.forall-elim F (hol.r-inst-type [[[tyvar tvar-a] (hd (tl Ty))]
                                              [[tyvar tvar-b] (hd (tl (tl Ty)))]]
                                             (hol.eta-axiom)))))

\\ Turn the goal C into !x. C.
(define hol.generalize
  N [As C] -> (let Hit (hol.filter-list (/. V (= (hd (tl V)) N)) (hol.fvars C))
                   V (if (empty? Hit) (error "hol.generalize: ~A is not in the goal" N) (hd Hit))
                (hol.one [As (hol.mk-forall N (hd (tl (tl V))) C)]
                         (/. Th (hol.forall-elim V Th)))))

\\ --- auto: simplify, take everything apart, and repeat ---

(define hol.auto
  Names G -> (hol.auto-h (hol.thms Names) 40 G))

(define hol.auto-h
  Ths 0 G -> (hol.one G (/. T T))
  Ths K [As C] ->
    (let R (hol.auto-step Ths [As C])
      (if (= R same)
          (hol.one [As C] (/. T T))
          (hol.then-all R (hol.auto-h Ths (- K 1))))))

(define hol.then-all
  [Gs J] Tac -> (let Rs (map (/. G (Tac G)) Gs)
                  [(mapcan (/. R (hd R)) Rs)
                   (/. Ths (J (hol.deal Rs Ths)))]))

(define hol.deal
  [] _ -> []
  [[Gs J] | Rs] Ths -> (let K (length Gs)
                         [(J (hol.take K Ths)) | (hol.deal Rs (hol.skip K Ths))]))

(define hol.take
  0 _ -> []
  K [X | Xs] -> [X | (hol.take (- K 1) Xs)])

(define hol.skip
  0 Xs -> Xs
  K [_ | Xs] -> (hol.skip (- K 1) Xs))

(define hol.auto-step
  Ths [As C] ->
    (let Broken (hol.break-asm (reverse As) [As C])
      (if (= Broken same)
          (let Th (hol.simp-conv (hol.goal-simpset Ths As) C)
            (if (= Th same)
                (hol.auto-goal Ths [As C])
                (hol.simp-with (hol.goal-simpset Ths As) [As C])))
          Broken)))

(define hol.new-name
  Base As -> (hol.new-name-h Base 1 As))

(define hol.new-name-h
  Base K As -> (let N (concat Base K)
                 (if (empty? (hol.assoc-pair N As)) N (hol.new-name-h Base (+ K 1) As))))

(define hol.auto-goal
  Ths [As [app [const ! T] [abs N Ty B]]] ->
    (hol.intro (hd (tl (hol.variant (hol.goal-vars [As [app [const ! T] [abs N Ty B]]]) [var N Ty])))
               [As [app [const ! T] [abs N Ty B]]])
  _ [As [app [app [const ==> T] A] B]] -> (hol.intro (hol.new-name h As) [As [app [app [const ==> T] A] B]])
  _ [As [app [app [const conj T] A] B]] -> (hol.split [As [app [app [const conj T] A] B]])
  _ [As [app [const ~ T] A]] -> (hol.intro (hol.new-name h As) [As [app [const ~ T] A]])
    where (not (hol.exists? [app [const ~ T] A]))
  Ths [As C] ->
    (let R (hol.auto-asms Ths (reverse As) [As C])
      (if (= R same) (hol.split-if [As C]) R)))

\\ Assumptions that are conjunctions, existentials, or equations with a variable.
(define hol.break-asm
  [] _ -> same
  [[N [app [app [const conj T] A] B]] | _] G ->
    (hol.destruct N [(hol.new-name h (hd G)) (hol.new-name k (hd G))] G)
  [[N E] | _] G ->
    (let Abs (hd (tl (hol.dest-forall (hol.dest-not E))))
      (hol.destruct N [(hd (tl (hol.variant (hol.goal-vars G) [var (hd (tl Abs)) bool])))
                       (hol.new-name h (hd G))] G))
    where (hol.exists? E)
  [[N [const hol-false _]] | _] G -> (hol.contradiction G (hol.asm N G))
  [_ | As] G -> (hol.break-asm As G))

(define hol.auto-asms
  _ [] _ -> same
  Ths [[N A] | Rest] [As C] ->
    (let R (hol.simp-at-h N Ths [As C])
      (cases (not (= R same)) R
             (hol.const-app? disj A) (hol.destruct N [(hol.new-name h As) (hol.new-name h As)] [As C])
             true (hol.auto-asms Ths Rest [As C]))))

(define hol.split-if
  [As C] -> (let Cs (hol.find-if-in [C | (map (/. A (hd (tl A))) As)])
              (if (empty? Cs) same (hol.by-cases-fm (hol.new-name h As) (hd Cs) [As C]))))

(define hol.find-if-in
  [] -> []
  [Tm | Tms] -> (let R (hol.find-if [] Tm) (if (empty? R) (hol.find-if-in Tms) R)))

(define hol.find-if
  Bs [app [app [app [const cond _] P] A] B] -> [P]  where (not (hol.mentions? Bs P))
  Bs [app F X] -> (let R (hol.find-if Bs F) (if (empty? R) (hol.find-if Bs X) R))
  Bs [abs N Ty B] -> (hol.find-if [[var N Ty] | Bs] B)
  _ _ -> [])

\\ --- chain: backward search through facts and assumptions ---
\\ Close the goal with the named facts and the assumptions. A fact
\\ !xs. A ==> B ==> C is used when C matches the goal. Then A and B are to be
\\ shown, and a variable in A that C does not settle is settled by matching A
\\ with an assumption. Before that, each goal is tried with the simplifier.

(define hol.chain
  Names G -> (hol.chain-to 5 Names G))

(define hol.chain-to
  Depth Names [As [app [const ! T] [abs N Ty B]]] ->
    (hol.then-one (hol.auto-goal [] [As [app [const ! T] [abs N Ty B]]]) (hol.chain-to Depth Names))
  Depth Names [As [app [app [const ==> T] A] B]] ->
    (hol.then-one (hol.auto-goal [] [As [app [app [const ==> T] A] B]]) (hol.chain-to Depth Names))
  Depth Names [As [app [app [const conj T] A] B]] ->
    (hol.then-all (hol.split [As [app [app [const conj T] A] B]]) (hol.chain-to Depth Names))
  Depth Names [As C] ->
    (let Given (append (hol.thms Names) (map (/. A (hol.r-assume (hd (tl A)))) As))
         Vars (hol.goal-vars [As C])
         Clauses (mapcan (/. Th (hol.clauses Vars Th)) Given)
         Ground (hol.ground-clauses Clauses)
         Env [(hol.goal-simpset [] As) Vars Clauses Ground]
         Th0 (hol.chain-goal Env Depth C)
         Th (if (and (= Th0 fail) (not (= C (hol.false-tm))))
                (let ThF (hol.chain-goal Env Depth (hol.false-tm))
                  (if (= ThF fail) fail (hol.efq ThF C)))
                Th0)
      (if (= Th fail)
          (do (hol.print-goal [As C]) (error "hol.chain: no proof found"))
          (hol.done Th))))

\\ [OpenVars Premises Theorem], with the premises among its hypotheses.
(define hol.clauses
  Avoid Th0 -> (let Th (hol.fresh-types Th0)
                  Free (hol.without-all (hol.fvars-list (hol.thm-hyps Th)) (hol.fvars (hol.thm-concl Th)))
                  Vs (map (/. V [var (gensym (hd (tl V))) (hd (tl (tl V)))]) Free)
                  Th1 (if (empty? Free) Th (hol.r-inst (hol.pairs Free Vs) Th))
                (hol.clauses-h Avoid Vs [] Th1 (hol.thm-concl Th1))))

(define hol.without-all
  Gone Vs -> (hol.filter-list (/. V (not (element? V Gone))) Vs))

(define hol.clauses-h
  Avoid Vs Cs Th [app [const ! _] [abs N Ty B]] ->
    (let V [var (gensym N) Ty]
         Th1 (hol.forall-elim V Th)
      (hol.clauses-h Avoid [V | Vs] Cs Th1 (hol.thm-concl Th1)))
  Avoid Vs Cs Th [app [app [const conj _] A] B] ->
    (append (hol.clauses-h Avoid Vs Cs (hol.conj-eliml Th) A)
            (hol.clauses-h Avoid Vs Cs (hol.conj-elimr Th) B))
  Avoid Vs Cs Th [app [app [const ==> _] A] B] ->
    (hol.clauses-h Avoid Vs (append Cs (hol.conj-parts A)) (hol.undisch-parts Th) B)
  \\ ~ A is also A ==> false
  _ Vs Cs Th [app [const ~ T] A] ->
    [[Vs Cs Th] [Vs (append Cs (hol.conj-parts A)) (hol.not-elim Th (hol.join-parts A))]]
    where (not (hol.exists? [app [const ~ T] A]))
  _ Vs Cs Th _ -> [[Vs Cs Th]])

(define hol.conj-parts
  [app [app [const conj _] A] B] -> (append (hol.conj-parts A) (hol.conj-parts B))
  A -> [A])

\\ Undischarge A and B and C as three hypotheses.
(define hol.undisch-parts
  Th -> (hol.r-mp Th (hol.join-parts (hd (hol.dest-imp (hol.thm-concl Th))))))

(define hol.join-parts
  [app [app [const conj _] A] B] -> (hol.conj-intro (hol.join-parts A) (hol.join-parts B))
  A -> (hol.r-assume A))

(define hol.chain-goal
  [SS Fixed Clauses Ground] Depth C ->
    (let Simp (hol.simp-conv SS C)
         C1 (hol.after Simp C)
      (cases (= C1 (hol.true-tm)) (hol.hol-eqt-elim (hol.conv-thm Simp C))
             (= Depth 0) fail
             (hol.compound? C) (hol.chain-parts [SS Fixed Clauses Ground] Depth C)
             true (let Th (hol.chain-by [SS Fixed Clauses Ground] Depth C Clauses)
                    (if (or (not (= Th fail)) (= Simp same))
                        Th
                        (let Th1 (hol.chain-by [SS Fixed Clauses Ground] Depth C1 Clauses)
                          (if (= Th1 fail) fail (hol.r-eq-mp (hol.hol-sym Simp) Th1))))))))

(define hol.compound?
  [app [const ! _] [abs _ _ _]] -> true
  [app [app [const C _] _] _] -> (element? C [conj ==>])
  _ -> false)

(define hol.chain-parts
  [SS Fixed Clauses Ground] Depth [app [const ! _] [abs N Ty B]] ->
    (let VB (hol.var-of-binder (append Fixed (hd (tl SS))) [abs N Ty B])
         Th (hol.chain-goal [SS [(hd VB) | Fixed] Clauses Ground] Depth (hd (tl VB)))
      (if (= Th fail) fail (hol.forall-intro (hd VB) Th)))
  Env Depth [app [app [const conj _] A] B] ->
    (let ThA (hol.chain-goal Env Depth A)
         ThB (if (= ThA fail) fail (hol.chain-goal Env Depth B))
      (if (= ThB fail) fail (hol.conj-intro ThA ThB)))
  [SS Fixed Clauses Ground] Depth [app [app _ A] B] ->
    (let ThA (hol.r-assume A)
         New (hol.clauses Fixed ThA)
         Th (hol.chain-goal [(hol.add-thms [ThA] SS) Fixed (append New Clauses)
                             (append (hol.ground-clauses New) Ground)] Depth B)
      (if (= Th fail) fail (hol.r-disch A Th))))

(define hol.ground-clauses
  Ks -> (hol.filter-list (/. K (and (empty? (hd K)) (empty? (hd (tl K))))) Ks))

(define hol.chain-by
  _ _ _ [] -> fail
  Env Depth C [[Vs Cs Th] | Rest] ->
    (let M (hol.match-open Vs (hol.thm-concl Th) C)
         R (if (= M fail) fail (hol.chain-premises Env Depth (hol.at-match M [Vs Cs Th])))
      (if (= R fail) (hol.chain-by Env Depth C Rest) R)))

\\ Match when only Vs may be instantiated.
(define hol.match-open
  Vs Pat Tm -> (if (= (hol.head-name Pat) (hol.head-name Tm))
                   (hol.match (hol.filter-list (/. V (not (element? V Vs))) (hol.fvars Pat)) Pat Tm)
                   fail)
               where (not (element? (hol.head Pat) Vs))
  Vs Pat Tm -> (hol.match (hol.filter-list (/. V (not (element? V Vs))) (hol.fvars Pat)) Pat Tm))

(define hol.head-name
  Tm -> (let H (hol.head Tm) (if (= (hd H) abs) abs (hd (tl H)))))

(define hol.at-match
  M [Vs Cs Th] -> [(map (/. V (hol.subst-term-ty (hd (tl M)) V))
                        (hol.filter-list (/. V (empty? (hol.assoc-pair V (hd M)))) Vs))
                   (map (/. C (hol.inst-sub-term M C)) Cs)
                   (hol.inst-sub M Th)])

(define hol.chain-premises
  _ _ [_ [] Th] -> Th
  Env Depth [Vs [C | Cs] Th] ->
    (if (hol.mentions? Vs C)
        (hol.chain-ground Env Depth [Vs [C | Cs] Th]
          (append (hol.refl-for Vs C) (hd (tl (tl (tl Env))))))
        (let ThC (hol.chain-goal Env (- Depth 1) C)
          (if (= ThC fail) fail (hol.chain-premises Env Depth [Vs Cs (hol.cut-if ThC Th)])))))

\\ x = a, with x open and a not, can be settled by a = a.
(define hol.refl-for
  Vs [app [app [const = _] A] B] ->
    (cases (not (hol.mentions? Vs A)) [[[] [] (hol.r-refl A)]]
           (not (hol.mentions? Vs B)) [[[] [] (hol.r-refl B)]]
           true [])
  _ _ -> [])

(define hol.chain-ground
  _ _ _ [] -> fail
  Env Depth [Vs [C | Cs] Th] [[_ _ G] | Gs] ->
    (let M (hol.match-open Vs C (hol.thm-concl G))
         R (if (= M fail)
               fail
               (let K (hol.at-match M [Vs Cs Th])
                 (hol.chain-premises Env Depth
                   [(hd K) (hd (tl K)) (hol.cut-if G (hd (tl (tl K))))])))
      (if (= R fail) (hol.chain-ground Env Depth [Vs [C | Cs] Th] Gs) R)))
