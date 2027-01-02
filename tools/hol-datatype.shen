\\ tools/hol-datatype.shen
\\ Datatypes, induction and recursive functions. They are built, not assumed.
\\
\\   (hol.datatype ['a] [[list [nil] [cons 'a [list 'a]]]])
\\
\\ defines a type, or several that refer to each other. Each argument of a
\\ constructor is one of the types being defined or does not mention them. The
\\ simplifier learns that constructors are distinct and one-to-one. The theorems
\\ list.induct and list.cases are saved (one .induct, named after the first
\\ type, and a .cases for each).
\\
\\   (hol.define len [[= [len nil] 0]
\\                    [= [len [cons h t]] [suc [len t]]]])
\\
\\ defines functions by recursion on one argument; see hol.define below.

\\ --- What is known about each type ---
\\ [Family Params Constructors], where Family holds the names of the types
\\ defined together, and a constructor is [Name ArgTypes].

(define hol.register-type
  Name Family Params Cons -> (put Name hol.datatype [Family Params Cons]))

(define hol.type-info
  Ty -> (trap-error (get (hol.type-op Ty) hol.datatype)
                    (/. E (error "hol: ~A is not a datatype" (hol.show-type Ty)))))

(define hol.type-op
  [Op | _] -> Op
  Op -> Op)

(define hol.type-args
  [_ | Args] -> Args
  _ -> [])

(define hol.make-type
  Name [] -> Name
  Name Params -> [Name | Params])

\\ A constant at the instance of its type given by [[Param Type] ...].
(define hol.const-at
  Name Sub -> [const Name (hol.subst-type Sub (hol.const-type Name))])

\\ A constant applied to arguments, which determine its type.
(define hol.const-app
  Name Args -> (let Ty (hol.const-type Name)
                 (hol.app-list (hol.const-at Name (hol.fit-args Ty Args [])) Args)))

(define hol.fit-args
  _ [] T -> T
  [fun A B] [X | Xs] T -> (hol.fit-args B Xs (hol.match-type A (hol.type-of X) T)))

(define hol.arb-of
  Ty -> (hol.const-at arb [[(hol.ty 'a) Ty]]))

\\ --- Induction ---

\\ The goal !x. P becomes one goal for each constructor. For types defined
\\ together the goal is a conjunction with one such part for each.
(define hol.induct
  [As C] -> (let Parts (hol.conj-parts-all C)
                 Info (hol.type-info (hol.part-type (hd Parts)))
                 N (concat (hd (hd Info)) .induct)
                 Fam (map (/. T (hol.make-type T (hol.type-args (hol.part-type (hd Parts))))) (hd Info))
              (if (= (length Fam) (length Parts))
                  (hol.induct-with N [As C])
                  (hol.induct-some N Fam Parts [As C]))))

(define hol.part-type
  P -> (hd (hol.dest-forall P)))

\\ The goal says nothing about some types of the family.
(define hol.induct-some
  N Fam Parts [As C] ->
    (let All (map (/. T (let Hit (hol.filter-list (/. P (= T (hol.part-type P))) Parts)
                          (if (empty? Hit) (hol.mk-forall z T (hol.true-tm)) (hd Hit)))) Fam)
         Wanted (map (/. T (hol.some? (/. P (= T (hol.part-type P))) Parts)) Fam)
         R (hol.then-all (hol.induct-with N [As (hol.conj-list All)]) (fn hol.drop-trivial))
      [(hd R) (/. Ths (hol.conj-thms (hol.keep Wanted
                                       (hol.conjuncts-n (length Fam) ((hd (tl R)) Ths)))))]))

(define hol.keep
  [] [] -> []
  [true | Ws] [X | Xs] -> [X | (hol.keep Ws Xs)]
  [_ | Ws] [_ | Xs] -> (hol.keep Ws Xs))

(define hol.drop-trivial
  [As C] -> (if (= (hol.last-conclusion C) (hol.true-tm)) (hol.rewrite [] [As C]) (hol.one [As C] (/. T T))))

(define hol.last-conclusion
  [app [const ! _] [abs _ _ B]] -> (hol.last-conclusion B)
  [app [app [const ==> _] _] B] -> (hol.last-conclusion B)
  C -> C)

(define hol.induct-with
  N [As C] ->
    (let Parts (hol.conj-parts-all C)
         Th (hol.fact N [As C])
         Preds (map (/. P (hd (tl (hol.dest-forall P)))) Parts)
         Th0 (hol.fit-types Preds Th)
         Th1 (hol.beta-thm (hol.spec Preds Th0))
         Count (length (hol.conj-parts-all (hd (hol.dest-imp (hol.strip-forall (hol.thm-concl Th0))))))
         Goals (hol.take-conj Count (hd (hol.dest-imp (hol.thm-concl Th1))))
      (if (hol.alpha-eq? C (hd (tl (hol.dest-imp (hol.thm-concl Th1)))))
          [(map (/. P [As P]) Goals) (/. Ths (hol.r-mp Th1 (hol.conj-thms Ths)))]
          (error "hol.induct: the goal does not fit ~A" (hol.show (hol.thm-concl Th))))))

(define hol.strip-forall
  [app [const ! _] [abs _ _ B]] -> (hol.strip-forall B)
  Tm -> Tm)

\\ One goal for each constructor that can have made a term.
(define hol.cases-on
  S G -> (let Tm (hol.tm-in (hol.goal-vars G) S)
              Th (hol.specialise [Tm] (hol.thm (concat (hol.type-op (hol.type-of Tm)) .cases)))
              N (hol.new-name c (hd G))
           (hol.then-all (hol.note N Th G) (hol.take-apart N))))

\\ Split an assumption at every or, ? and and.
(define hol.take-apart
  N G -> (hol.take-apart-h N (hd (tl (hol.assoc-pair N (hd G)))) G))

(define hol.take-apart-h
  N [app [app [const disj T] A] B] G ->
    (hol.then-all (hol.destruct N [N N] G) (hol.take-apart N))
  N [app [app [const conj T] A] B] G ->
    (let M (hol.new-name N (hd G))
      (hol.then-all (hol.destruct N [N M] G)
                    (/. H (hol.then-all (hol.take-apart N H) (hol.take-apart M)))))
  N E G -> (let Abs (hd (tl (hol.dest-forall (hol.dest-not E))))
                V (hol.variant (hol.goal-vars G) [var (hd (tl Abs)) bool])
             (hol.then-all (hol.destruct N [(hd (tl V)) N] G) (hol.take-apart N)))
    where (hol.exists? E)
  N _ G -> (hol.one G (/. T T)))

\\ --- Recursion on nat ---

\\ From |- !x. ?z. R x z and |- f x = @z. R x z, |- !x. R x (f x)
(define hol.chosen
  Ex Eq -> (let P (hol.forall-elim (hol.last (hol.args (hol.lhs Eq))) Ex)
                Sel (hol.beta-thm (hol.exists-select-pred P))
                Abs (hd (tl (hol.rhs Eq)))
                Th (hol.r-eq-mp (hol.hol-ap-term (hd (tl (hol.thm-concl Sel))) (hol.hol-sym Eq)) Sel)
             (hol.forall-intro (hol.last (hol.args (hol.lhs Eq))) Th)))

(define hol.last
  [X] -> X
  [_ | Xs] -> (hol.last Xs))

(define hol.abs-vars
  [abs N Ty B] -> [[var N Ty] | (hol.abs-vars B)]
  _ -> [])

(define hol.define-nat-rec
  -> (let _ (hol.inductive [[e 'a] [f [nat -> 'a -> 'a]]] [[nat.graph [nat -> 'a -> bool]]]
              [[nat.graph 0 e]
               [==> [nat.graph n z] [nat.graph [suc n] [f n z]]]])
          Def (hol.def nat.rec (hol.tm [lam e f n [@ z [nat.graph e f n z]]]))
          Vars [(hol.tm [: e 'a]) (hol.tm [: f [nat -> 'a -> 'a]]) [var n nat]]
          Ex (hol.prove [! n [? z [nat.graph e f n z]]]
               [(fn hol.induct)
                [cases [(hol.exists e) (hol.apply nat.graph.rules)]
                       [(hol.intros [n h]) (hol.destruct h [z k]) (hol.exists [f n z])
                        (hol.apply nat.graph.rules) (hol.simp [])]]])
          In (hol.chosen Ex (hol.unfold Vars Def))
          Only (hol.prove [! n z [==> [nat.graph e f n z] [= z [nat.rec e f n]]]]
                 [(fn hol.induct)
                  [cases
                    [(hol.intros [z h]) (hol.note s (hol.forall-elim (hol.tm 0) In))
                     (hol.forward i nat.graph.cases [h]) (hol.forward j nat.graph.cases [s])
                     (hol.auto [])]
                    [(hol.intros [n ih z h]) (hol.note s (hol.forall-elim (hol.tm [suc n]) In))
                     (hol.have inv [! z [==> [nat.graph e f [suc n] z] [= z [f n [nat.rec e f n]]]]]
                       [(hol.intros [y g]) (hol.forward i nat.graph.cases [g]) (hol.simp-at i [])
                        (hol.destruct i [w i]) (hol.destruct i [i1 i2]) (hol.forward k ih [i2])
                        (hol.simp [])])
                     (hol.forward a inv [h]) (hol.forward b inv [s]) (hol.simp [])]]])
          Zero (hol.prove [= [nat.rec e f 0] e]
                 [(hol.note s (hol.forall-elim (hol.tm 0) In))
                  (hol.forward i nat.graph.cases [s]) (hol.auto [])])
          Suc (hol.prove [= [nat.rec e f [suc n]] [f n [nat.rec e f n]]]
                [(hol.note s (hol.forall-elim (hol.tm [suc n]) In))
                 (hol.forward i nat.graph.cases [s]) (hol.simp-at i [])
                 (hol.destruct i [w i]) (hol.destruct i [i1 i2]) (hol.forward k Only [i2])
                 (hol.simp [])])
       (hol.simp-always [Zero Suc])))

\\ --- Trees ---
\\ [tree 'a] has a leaf, and nodes tree.node c i r where c is a number, i a
\\ label in 'a, and r gives a child for every number. All datatypes are carved
\\ from it. A tree is a set of paths: a path is a sequence of numbers, which
\\ goes to child k by starting with suc k, and stops by starting with 0 and c.

(define hol.define-trees
  -> (let Raw (hol.def tree.raw
                (hol.tm [lam [c nat] [i 'a] [r [nat -> [nat -> nat] -> 'a -> bool]] s a
                          [or [and [= [s 0] 0] [= [s [suc 0]] c] [= a i]]
                              [? k [and [= [s 0] [suc k]] [r k [lam m [s [suc m]]] a]]]]]))
          Bot (hol.def tree.bot (hol.tm [lam [s [nat -> nat]] [a 'a] false]))
          NotBot (hol.prove [~ [= [tree.raw c i r] tree.bot]]
                   [(hol.intros [h])
                    (hol.apply-both k h [[scons 0 [scons c arb]] i])
                    (hol.drop h) (hol.simp-at k [Raw Bot])])
          RawInj (hol.prove [==> [= [tree.raw c i r] [tree.raw d j t]] [and [= c d] [= i j] [= r t]]]
                   [(hol.intros [h])
                    (hol.apply-both k h [[scons 0 [scons c arb]] i])
                    (hol.have m [= r t]
                      [(hol.ext n) (hol.ext s) (hol.ext a)
                       (hol.apply-both q h [[scons [suc n] s] a])
                       (hol.drop h) (hol.drop k) (hol.simp-at q [Raw]) (hol.simp [])])
                    (hol.drop h) (hol.simp-at k [Raw]) (hol.simp [])])
          _ (hol.inductive [] [[tree.wf [[[nat -> nat] -> 'a -> bool] -> bool]]]
              [[tree.wf tree.bot]
               [==> [! k [tree.wf [r k]]] [tree.wf [tree.raw c i r]]]])
          RepAbs (hol.new-type tree ['a] tree.abs tree.rep
                   (hol.tm [lam x [tree.wf x]]) (hol.tm tree.bot) [(hol.apply tree.wf.rules)])
          Wf (hol.forall-intro (hol.tm [: p [tree 'a]]) (hol.rep-holds RepAbs))
          RepOfAbs (hol.r-disch (hol.lhs RepAbs) (hol.r-eq-mp RepAbs (hol.r-assume (hol.lhs RepAbs))))
          RepInj (hol.rep-inj RepAbs)
          Leaf (hol.def tree.leaf (hol.tm [tree.abs tree.bot]))
          Node (hol.def tree.node (hol.tm [lam c i r [tree.abs [tree.raw c i [lam k [tree.rep [r k]]]]]]))
          RepLeaf (hol.prove [= [tree.rep tree.leaf] tree.bot]
                    [(hol.rewrite [Leaf (hol.hol-sym RepAbs)]) (hol.apply tree.wf.rules)])
          RepNode (hol.prove [= [tree.rep [tree.node c i r]] [tree.raw c i [lam k [tree.rep [r k]]]]]
                    [(hol.rewrite [Node (hol.hol-sym RepAbs)]) (hol.apply tree.wf.rules)
                     (hol.simp [Wf])])
          NodeInj (hol.prove [= [= [tree.node c i r] [tree.node d j t]] [and [= c d] [= i j] [= r t]]]
                    [(hol.by-cases h [= [tree.node c i r] [tree.node d j t]])
                     [cases
                       [(hol.have k [= [tree.rep [tree.node c i r]] [tree.rep [tree.node d j t]]]
                                    [(hol.asm-rewrite h)])
                        (hol.drop h) (hol.simp-at k [RepNode]) (hol.forward m RawInj [k])
                        (hol.destruct m [m1 m2]) (hol.destruct m2 [m2 m3])
                        (hol.have q [= r t]
                          [(hol.ext n) (hol.apply-both w m3 [n])
                           (hol.simp-at w [RepInj]) (hol.simp [])])
                        (hol.simp [])]
                       [(hol.simp []) (hol.intros [a b e]) (hol.simp-at h []) (hol.simp [])]]])
          NodeLeaf (hol.prove [~ [= [tree.node c i r] tree.leaf]]
                     [(hol.intros [h])
                      (hol.have k [= [tree.rep [tree.node c i r]] [tree.rep tree.leaf]]
                                  [(hol.asm-rewrite h)])
                      (hol.drop h) (hol.simp-at k [RepNode RepLeaf NotBot])])
       (do (hol.simp-always [NodeInj NodeLeaf])
           (hol.theorem tree.induct
             [! q [==> [and [q tree.leaf] [! c i r [==> [! k [q [r k]]] [q [tree.node c i r]]]]]
                       [! t [q t]]]]
             [(hol.intros [q h t]) (hol.destruct h [h1 h2])
              (hol.have all [! x [==> [tree.wf x] [q [tree.abs x]]]]
                [(hol.use h1 (/. H (hol.note s
                   (hol.beta-thm (hol.specialise [(hol.tm-in (hol.fvars (hol.thm-concl H))
                                                             [lam x [q [tree.abs x]]])]
                                                 (hol.thm tree.wf.strong))))))
                 (hol.apply s) (fn hol.split)
                 [cases
                   [(hol.simp-at h1 [Leaf]) (hol.simp [])]
                   [(hol.drop s) (hol.intros [r c i ih])
                    (hol.have e [= [tree.abs [tree.raw c i r]]
                                   [tree.node c i [lam k [tree.abs [r k]]]]]
                                [(hol.simp [Node RepOfAbs])])
                    (hol.simp [])]]])
              (hol.note w (hol.forall-elim (hol.tm [: t [tree 'a]]) Wf))
              (hol.forward m all [w]) (hol.drop all) (hol.simp-at m []) (hol.simp [])])
           (hol.define-tree-rec))))

(define hol.define-tree-rec
  -> (let _ (hol.inductive [[f [nat -> 'a -> [nat -> [tree 'a]] -> [nat -> 'b] -> 'b]]]
                           [[tree.graph [[tree 'a] -> 'b -> bool]]]
              [[tree.graph tree.leaf arb]
               [==> [! k [tree.graph [r k] [zs k]]]
                    [tree.graph [tree.node c i r] [f c i r zs]]]])
          Def (hol.def tree.rec (hol.tm [lam f t [@ z [tree.graph f t z]]]))
          Vars (hol.abs-vars (hol.rhs Def))
          Ex (hol.prove-fm (hol.fm-in Vars [! t [? z [tree.graph f t z]]])
               [(hol.induct-with tree.induct)
                [cases
                  [(hol.exists arb) (hol.apply tree.graph.rules)]
                  [(hol.intros [c i r h])
                   (hol.exists [f c i r [lam k [@ z [tree.graph f [r k] z]]]])
                   (hol.apply tree.graph.rules) (hol.rewrite []) (hol.intros [k])
                   (hol.use h (/. H (hol.note s (hol.beta-thm (hol.exists-select-pred
                                                  (hol.forall-elim [var k nat] H))))))
                   (hol.simp [])]]])
          In (hol.chosen Ex (hol.unfold Vars Def))
          Only (hol.prove-fm (hol.fm-in Vars [! t z [==> [tree.graph f t z] [= z [tree.rec f t]]]])
                 [(hol.induct-with tree.induct)
                  [cases
                    [(hol.intros [z h]) (hol.note s (hol.forall-elim (hol.tm-in Vars tree.leaf) In))
                     (hol.forward i tree.graph.cases [h]) (hol.forward j tree.graph.cases [s])
                     (hol.auto [])]
                    [(hol.intros [c i r ih z h])
                     (hol.note s (hol.forall-elim (hol.tm-in Vars [tree.node c i r]) In))
                     (hol.have inv [! z [==> [tree.graph f [tree.node c i r] z]
                                             [= z [f c i r [lam k [tree.rec f [r k]]]]]]]
                       [(hol.intros [y g]) (hol.forward j tree.graph.cases [g]) (hol.simp-at j [])
                        (hol.destruct j [zs j]) (hol.destruct j [j1 j2])
                        (hol.have e [= zs [lam k [tree.rec f [r k]]]]
                          [(hol.ext n) (hol.rewrite []) (hol.apply ih) (hol.simp [])])
                        (hol.simp [])])
                     (hol.forward a inv [h]) (hol.forward b inv [s]) (hol.simp [])]]])
          Node (hol.prove-fm (hol.fm-in Vars [= [tree.rec f [tree.node c i r]]
                                                 [f c i r [lam k [tree.rec f [r k]]]]])
                 [(hol.note s (hol.forall-elim (hol.tm-in Vars [tree.node c i r]) In))
                  (hol.forward j tree.graph.cases [s]) (hol.simp-at j [])
                  (hol.destruct j [zs j]) (hol.destruct j [j1 j2])
                  (hol.have e [= zs [lam k [tree.rec f [r k]]]]
                    [(hol.ext n) (hol.rewrite []) (hol.apply Only) (hol.simp [])])
                  (hol.simp [])])
       (hol.simp-always [Node])))

\\ Pairs and bool as datatypes with no recursion.
(define hol.define-simple-recursors
  -> (let Pair (hol.def prod.rec (hol.tm [lam f p [f [fst p] [snd p]]]))
          Bool (hol.def bool.rec (hol.tm [lam x y b [if b x y]]))
       (do (hol.simp-always [(hol.prove [= [prod.rec f [pair x y]] [f x y]] [(hol.rewrite [Pair])])
                             (hol.prove [= [bool.rec x y true] x] [(hol.rewrite [Bool])])
                             (hol.prove [= [bool.rec x y false] y] [(hol.rewrite [Bool])])])
           (hol.simp-always [(hol.prove [= [pair [fst p] [snd p]] p] [(hol.cases-on p) (hol.simp [])])])
           (hol.register-type bool [bool] [] [[hol-true []] [hol-false []]])
           (hol.theorem bool.cases [! b [or [= b true] [= b false]]]
             [(hol.intros [b]) (hol.by-cases h b) (hol.simp [])])
           (hol.theorem bool.induct [! q [==> [and [q true] [q false]] [! b [q b]]]]
             [(hol.intros [q h b]) (hol.destruct h [h1 h2]) (hol.by-cases k b)
              [cases [(hol.have e [= b true] [(hol.simp [])]) (hol.drop k) (hol.simp [])]
                     [(hol.have e [= b false] [(hol.simp [])]) (hol.drop k) (hol.simp [])]]]))))

\\ --- Datatypes ---
\\ A constructor is kept as [J K Name ArgTypes]: it is number K in all, and
\\ belongs to type number J.

(define hol.datatype
  Params Specs ->
    (let _ (hol.init-theory)
         PTys (map (fn hol.ty) Params)
         Names (map (fn hd) Specs)
         Fam (map (/. N (hol.make-type N PTys)) Names)
         Cons (hol.number-cons 0 0 Specs)
         _ (map (/. C (hol.check-args Names Fam (hol.nth 2 C) (hol.nth 3 C))) Cons)
         Slots (hol.foldl (/. S C (hol.add-slots S (hol.plain-args Fam (hol.nth 3 C)))) [] Cons)
         Label (hol.product-type Slots)
         TreeTy [tree Label]
         Is (map (/. N [var (concat N .is) [fun TreeTy bool]]) Names)
         _ (hol.inductive [] (map (/. V (tl V)) Is)
             (map (/. C (hol.is-rule Fam Slots TreeTy Is C)) Cons))
         First (hd Names)
         Rules (hol.conjuncts-n (length Cons) (hol.thm (concat (concat First .is) .rules)))
         Inhabited (hol.inhabit Names Is Rules (map (/. N none) Names))
         Reps (hol.map3 (/. N V Th (hol.carve N Params V Th)) Names Is Inhabited)
         Built (hol.map2 (/. C Rule (hol.make-con Fam Slots TreeTy Reps C Rule)) Cons Rules)
         RepThs (map (/. B (hol.nth 2 B)) Built)
         _ (hol.simp-always (hol.distinct-and-injective Reps Cons Built RepThs))
         _ (hol.save (concat First .induct) (hol.family-induct Fam Is Reps Cons Built))
         _ (hol.map2 (/. N D (hol.register-type N Names PTys
                               (map (/. C (tl (tl C))) (hol.filter-list (/. C (= D (hd C))) Cons))))
                     Names (hol.upto 0 (length Names)))
         _ (hol.family-cases Names Fam Cons (hol.thm (concat First .induct)))
         _ (hol.family-recursors PTys Names Fam Slots TreeTy Reps Cons RepThs)
      Names))

(define hol.number-cons
  _ _ [] -> []
  J K [[_ | Cs] | Specs] ->
    (append (hol.map2 (/. C I [J I (hd C) (map (fn hol.ty) (tl C))]) Cs (hol.upto K (+ K (length Cs))))
            (hol.number-cons (+ J 1) (+ K (length Cs)) Specs)))

(define hol.check-args
  Names Fam Con [] -> ok
  Names Fam Con [A | As] ->
    (if (or (element? A Fam)
            (not (hol.some? (/. N (element? N Names)) (hol.ty-base-types A))))
        (hol.check-args Names Fam Con As)
        (error "hol.datatype: ~A has an argument of type ~A, which only contains a type being defined; define them together instead"
               Con (hol.show-type A))))

(define hol.plain-args
  Fam Tys -> (hol.filter-list (/. T (not (element? T Fam))) Tys))

\\ A label is a tuple of slots, enough for the plain arguments of any constructor.
(define hol.add-slots
  Slots Tys -> (append Slots (hol.unmet Tys Slots)))

(define hol.unmet
  [] _ -> []
  [T | Ts] Slots -> (if (element? T Slots)
                        (hol.unmet Ts (hol.remove-one T Slots))
                        [T | (hol.unmet Ts Slots)]))

(define hol.remove-one
  T [T | Ts] -> Ts
  T [S | Ts] -> [S | (hol.remove-one T Ts)])

(define hol.product-type
  [] -> nat
  [T] -> T
  [T | Ts] -> [prod T (hol.product-type Ts)])

(define hol.tuple
  [] -> (hol.zero-tm)
  [X] -> X
  [X | Xs] -> (hol.const-app pair [X (hol.tuple Xs)]))

\\ Put arguments in the first free slots of their types, and arb elsewhere.
(define hol.fill-slots
  [] _ -> []
  [S | Ss] Args -> (let Hit (hol.find-type S Args)
                     (if (empty? Hit)
                         [(hol.arb-of S) | (hol.fill-slots Ss Args)]
                         [(hd Hit) | (hol.fill-slots Ss (hol.remove-one (hd Hit) Args))])))

(define hol.find-type
  _ [] -> []
  S [A | As] -> (if (= S (hol.type-of A)) [A] (hol.find-type S As)))

\\ [[Arg Projection] ...] for the arguments that fill-slots places.
(define hol.slot-projections
  Slots Args Tm -> (hol.project-slots (hol.fill-slots Slots Args) Tm))

(define hol.project-slots
  [] _ -> []
  [X] Tm -> [[X Tm]]
  [X | Xs] Tm -> [[X (hol.const-app fst [Tm])] | (hol.project-slots Xs (hol.const-app snd [Tm]))])

(define hol.family-index
  T [T | _] -> 0
  T [_ | Ts] -> (+ 1 (hol.family-index T Ts)))

\\ tree.node K label children, with Sub giving the subtree for a recursive argument
(define hol.node-term
  Fam Slots TreeTy K Args Tys Sub ->
    (let Plain (hol.args-where Args Tys (/. T (not (element? T Fam))))
         Recs (hol.args-where Args Tys (/. T (element? T Fam)))
         Leaf (hol.const-at tree.leaf [[(hol.ty 'a) (hd (tl TreeTy))]])
      (hol.const-app tree.node
        [(hol.numeral K)
         (hol.tuple (hol.fill-slots Slots Plain))
         (hol.children (map Sub Recs) [abs k nat Leaf])])))

(define hol.children
  [] Rest -> Rest
  [R | Rs] Rest -> (hol.const-app scons [R (hol.children Rs Rest)]))

(define hol.args-where
  [] _ _ -> []
  [A | As] [T | Ts] P -> (if (P T) [A | (hol.args-where As Ts P)] (hol.args-where As Ts P)))

\\ Variables for a constructor's arguments. Raw ones have trees for the
\\ recursive arguments.
(define hol.con-vars
  Base Tys -> (hol.arg-vars Base [] Tys))

(define hol.raw-vars
  Fam TreeTy Base Tys -> (hol.con-vars Base (map (/. T (if (element? T Fam) TreeTy T)) Tys)))

(define hol.is-rule
  Fam Slots TreeTy Is [J K _ Tys] ->
    (let Xs (hol.raw-vars Fam TreeTy a Tys)
         Prems (hol.for-recs Fam Xs Tys (/. X I [app (hol.nth I Is) X]))
      (hol.imp-list Prems [app (hol.nth J Is) (hol.node-term Fam Slots TreeTy K Xs Tys (/. X X))])))

\\ F applied to each recursive argument and the number of its type.
(define hol.for-recs
  _ [] [] _ -> []
  Fam [X | Xs] [T | Ts] F -> (if (element? T Fam)
                                 [(F X (hol.family-index T Fam)) | (hol.for-recs Fam Xs Ts F)]
                                 (hol.for-recs Fam Xs Ts F)))

\\ A theorem that something satisfies each predicate, found by trying the rules
\\ until there is one for every type.
(define hol.inhabit
  Names Is Rules Found ->
    (if (element? none Found)
        (let Next (hol.inhabit-round Names Rules Found)
          (if (= (hol.count-none Next) (hol.count-none Found))
              (error "hol.datatype: a type of ~A would be empty" Names)
              (hol.inhabit Names Is Rules Next)))
        Found))

(define hol.count-none
  Xs -> (length (hol.filter-list (/. X (= X none)) Xs)))

(define hol.inhabit-round
  _ [] Found -> Found
  Names [R | Rs] Found -> (hol.inhabit-round Names Rs (hol.try-inhabit Names R Found)))

(define hol.try-inhabit
  Names Rule Found ->
    (let Spec (hol.open-rule (hol.thm-concl Rule))
         Ths (map (/. P (hol.nth (hol.is-index Names P) Found)) (hd (tl Spec)))
         J (hol.is-index Names (hd (tl (tl Spec))))
      (if (or (element? none Ths) (not (= none (hol.nth J Found))))
          Found
          (hol.set-nth J (hol.foldl (fn hol.mp-match) Rule Ths) Found))))

(define hol.is-index
  Names P -> (hol.is-index-h (hd (tl (hol.head P))) Names))

(define hol.is-index-h
  C [N | Ns] -> (if (= C (concat N .is)) 0 (+ 1 (hol.is-index-h C Ns))))

(define hol.set-nth
  0 X [_ | Xs] -> [X | Xs]
  K X [Y | Xs] -> [Y | (hol.set-nth (- K 1) X Xs)])

(define hol.spec-all
  Th -> (hol.spec-all-h Th (hol.thm-concl Th)))

(define hol.spec-all-h
  Th [app [const ! _] [abs N Ty B]] -> (let Th1 (hol.forall-elim [var N Ty] Th)
                                         (hol.spec-all-h Th1 (hol.thm-concl Th1)))
  Th _ -> Th)

\\ The new type: [RepAbs Holds Inj Abs Rep], that is
\\   |- is r = (rep (abs r) = r)    |- is (rep p)    |- (rep a = rep b) = (a = b)
\\ and the two constants.
(define hol.carve
  Name Params [var IsName [fun TreeTy bool]] Th ->
    (let IsC [const IsName [fun TreeTy bool]]
         Th1 (hol.spec-all Th)
         Witness (hd (tl (tl (hol.thm-concl Th1))))
         Closed (hol.subst-term (map (/. V [V (hol.arb-of (hd (tl (tl V))))]) (hol.fvars Witness)) Witness)
         RepAbs (hol.new-type Name Params (concat Name .abs) (concat Name .rep)
                  [abs x TreeTy [app IsC [var x TreeTy]]] Closed [(hol.apply Th)])
         Eq (hol.rhs RepAbs)
         Rep (hol.head (hd (hol.args Eq)))
         Abs (hol.head (hd (hol.args (hd (hol.args Eq)))))
      [RepAbs (hol.rep-holds RepAbs) (hol.rep-inj RepAbs) Abs Rep]))

(define hol.rep-of
  Reps I X -> [app (hol.nth 4 (hol.nth I Reps)) X])

(define hol.abs-of
  Reps I X -> [app (hol.nth 3 (hol.nth I Reps)) X])

\\ |- is r ==> rep (abs r) = r, at a given r with |- is r
(define hol.rep-abs-at
  Reps I IsTh -> (let R (hd (tl (tl (hol.thm-concl IsTh))))
                      RepAbs (hd (hol.nth I Reps))
                   (hol.r-eq-mp (hol.r-inst [[[var r (hol.type-of R)] R]] RepAbs) IsTh)))

\\ Define a constructor: [Name Def RepTh], where RepTh is |- rep (C args) = node.
(define hol.make-con
  Fam Slots TreeTy Reps [J K Name Tys] Rule ->
    (let Xs (hol.con-vars a Tys)
         Sub (/. X (hol.rep-of Reps (hol.family-index (hol.type-of X) Fam) X))
         Node (hol.node-term Fam Slots TreeTy K Xs Tys Sub)
         Def (hol.def Name (hol.abs-list Xs (hol.abs-of Reps J Node)))
         _ (put Name hol.constructor true)
         IsNode [app (hol.head (hol.lhs (hd (hol.nth J Reps)))) Node]
         Is (hol.prove-fm IsNode [(hol.apply Rule) (hol.simp (map (/. R (hol.nth 1 R)) Reps))])
         Rep (hol.nth 4 (hol.nth J Reps))
      [Name Def (hol.r-trans (hol.hol-ap-term Rep (hol.unfold Xs Def)) (hol.rep-abs-at Reps J Is))]))

\\ For every two constructors of a type, |- (C xs = D ys) = ... .
(define hol.distinct-and-injective
  Reps Cons Built RepThs ->
    (let SS (hol.simpset (append RepThs (map (/. R (hol.nth 2 R)) Reps)))
      (mapcan (/. C (mapcan (/. D (if (= (hd C) (hd D)) (hol.compare-cons SS Reps C D) [])) Cons))
              Cons)))

(define hol.compare-cons
  _ _ [_ K _ []] [_ K _ []] -> []
  SS Reps [J _ C As] [_ _ D Bs] ->
    (let Ty (hol.type-of (hol.app-list (hol.tc C) (hol.con-vars a As)))
         X (hol.app-list (hol.tc C) (hol.con-vars a As))
         Y (hol.app-list (hol.tc D) (hol.con-vars b Bs))
         Inj (hol.hol-sym (hol.r-inst [[[var a Ty] X] [[var b Ty] Y]] (hol.nth 2 (hol.nth J Reps))))
      [(hol.r-trans Inj (hol.conv-thm (hol.simp-conv SS (hol.rhs Inj)) (hol.rhs Inj)))]))

(define hol.tc
  Name -> [const Name (hol.const-type Name)])

\\ --- Induction for a family ---

(define hol.family-induct
  Fam Is Reps Cons Built ->
    (let Ps (hol.map2 (/. T I [var (concat p I) [fun T bool]]) Fam (hol.upto 1 (+ 1 (length Fam))))
         IHs (map (/. C (hol.induct-case Fam Ps C)) Cons)
         Closure (hol.conj-list IHs)
         Strong (hol.thm (concat (hd (tl (hd Is))) .strong))
         TreeTy (hd (tl (hd (tl (tl (hd Is))))))
         X [var x TreeTy]
         Inst (hol.beta-thm (hol.spec (hol.map2 (/. P I [abs x TreeTy [app P (hol.abs-of Reps I X)]])
                                                Ps (hol.upto 0 (length Ps)))
                                      Strong))
         Goals (hol.take-conj (length Cons) (hd (hol.dest-imp (hol.thm-concl Inst))))
         Given (hol.conjuncts-n (length Cons) (hol.r-assume Closure))
         Steps (hol.map2 (/. CB GH (hol.induct-step Fam Reps CB GH))
                         (hol.pairs Cons Built) (hol.pairs Goals Given))
         Alls (hol.conjuncts-n (length Fam) (hol.r-mp Inst (hol.conj-thms Steps)))
         Outs (hol.map3 (/. All P I
                          (let T (hd (tl (hol.type-of P)))
                               V [var t T]
                               Holds (hol.r-inst [[[var p T] V]] (hol.nth 1 (hol.nth I Reps)))
                               At (hol.r-mp (hol.forall-elim (hd (tl (tl (hol.thm-concl Holds)))) All) Holds)
                               Back (hol.simp-conv (value hol.*basic*) (hd (tl (tl (hol.thm-concl At)))))
                            (hol.forall-intro V (hol.r-eq-mp (hol.hol-ap-term P Back) At))))
                        Alls Ps (hol.upto 0 (length Ps)))
      (hol.gen Ps (hol.r-disch Closure (hol.conj-thms Outs)))))

\\ !args. P r ==> ... ==> P (C args)
(define hol.induct-case
  Fam Ps [J _ Name Tys] ->
    (let Xs (hol.con-vars a Tys)
      (hol.forall-list Xs
        (hol.imp-list (hol.for-recs Fam Xs Tys (/. X I [app (hol.nth I Ps) X]))
                      [app (hol.nth J Ps) (hol.app-list (hol.tc Name) Xs)]))))

(define hol.induct-step
  Fam Reps [[J K Name Tys] [_ Def _]] [Goal Given] ->
    (let G (hol.open-rule Goal)
         Vs (hd G)
         As (map (fn hol.r-assume) (hd (tl G)))
         Xs (hol.raw-vars Fam (hol.type-of (hd (tl (tl (hol.lhs (hd (hd Reps))))))) a Tys)
         Ws (hol.map2 (/. X T (if (element? T Fam) (hol.abs-of Reps (hol.family-index T Fam) X) X)) Xs Tys)
         Idx (hol.for-recs Fam Xs Tys (/. X I I))
         Ih (hol.foldl (/. T A (hol.r-mp T (hol.conj-elimr A))) (hol.spec Ws Given) As)
         Eqs (hol.map2 (/. I A (hol.rep-abs-at Reps I (hol.conj-eliml A))) Idx As)
         Un (hol.unfold Ws Def)
         Fix (hol.conv-thm (hol.simp-conv (hol.add-thms Eqs [[] [] 0]) (hol.rhs Un)) (hol.rhs Un))
         P (hd (tl (hol.thm-concl Ih)))
      (hol.gen Vs (hol.disch-list (hd (tl G))
                    (hol.r-eq-mp (hol.hol-ap-term P (hol.r-trans Un Fix)) Ih)))))

\\ |- !t. (?args. t = C args) or ..., for each type
(define hol.family-cases
  Names Fam Cons Induct ->
    (let Ways (hol.map2 (/. T J (/. Tm (hol.case-formulas Cons J Tm))) Fam (hol.upto 0 (length Fam)))
         Preds (hol.map2 (/. T W [abs t T (hol.disj-list (W [var t T]))]) Fam Ways)
         Inst (hol.beta-thm (hol.spec Preds Induct))
         Goals (hol.take-conj (length Cons) (hd (hol.dest-imp (hol.thm-concl Inst))))
         Steps (hol.map2 (/. C Goal
                           (let G (hol.open-rule Goal)
                                Tm (hol.app-list (hol.tc (hol.nth 2 C)) (hd G))
                                Fms ((hol.nth (hd C) Ways) Tm)
                                At (hol.rank-of-con C Cons)
                             (hol.gen (hd G) (hol.disch-list (hd (tl G))
                               (hol.disj-at At Fms (hol.exists-as (hol.nth At Fms) (hd G) (hol.r-refl Tm)))))))
                         Cons Goals)
         Res (hol.conjuncts-n (length Fam) (hol.r-mp Inst (hol.conj-thms Steps)))
      (hol.map2 (/. N Th (hol.save (concat N .cases) Th)) Names Res)))

(define hol.case-formulas
  [] _ _ -> []
  [[J _ Name Tys] | Cs] J Tm ->
    (let Xs (hol.arg-vars a (hol.fvars Tm) Tys)
      [(hol.exists-list Xs (hol.mk-eq Tm (hol.app-list (hol.tc Name) Xs)))
       | (hol.case-formulas Cs J Tm)])
  [_ | Cs] J Tm -> (hol.case-formulas Cs J Tm))

(define hol.rank-of-con
  C [C | _] -> 0
  C [D | Cs] -> (+ (if (= (hd C) (hd D)) 1 0) (hol.rank-of-con C Cs)))

\\ --- Recursors ---
\\ For types T1 ... Tk there is a constant Tj.rec for each. It takes one step
\\ function for every constructor of the family and then a value, and
\\   |- Tj.rec f1 ... fn (Ci args) = fi args z1 ... zm
\\ where the z are the results for the recursive arguments.

(define hol.result-types
  Fam -> (map (/. I [tyvar (concat 'result I)]) (hol.upto 1 (+ 1 (length Fam)))))

(define hol.family-recursors
  PTys Names Fam Slots TreeTy Reps Cons RepThs ->
    (let Zs (hol.result-types Fam)
         Out (hol.product-type Zs)
         Fs (hol.map2 (/. C I [var (concat f I) (hol.step-type Fam Zs C)]) Cons (hol.upto 1 (+ 1 (length Cons))))
         L [var l (hd (tl TreeTy))]
         R [var r [fun nat TreeTy]]
         Z [var z [fun nat Out]]
         Steps (hol.map2 (/. C F (hol.abs-list [L R Z] (hol.tree-step Fam Slots Zs Reps C F L R Z))) Cons Fs)
         Other [abs k nat (hol.abs-list [L R Z] (hol.arb-of Out))]
         Table (hol.children Steps Other)
         Defs (hol.map3 (/. N T J
                 (let X [var x T]
                   (hol.def (concat N .rec)
                     (hol.abs-list (append Fs [X])
                       (hol.component J Zs (hol.const-app tree.rec [Table (hol.rep-of Reps J X)]))))))
                 Names Fam (hol.upto 0 (length Fam)))
         Eqs (hol.map2 (/. C F
                (let Xs (hol.con-vars a (hol.nth 3 C))
                     RecOf (/. J X (hol.app-list (hol.tc (concat (hol.nth J Names) .rec)) (append Fs [X])))
                  (hol.prove-fm
                    (hol.mk-eq (RecOf (hd C) (hol.app-list (hol.tc (hol.nth 2 C)) Xs))
                               (hol.app-list F (append Xs (hol.for-recs Fam Xs (hol.nth 3 C)
                                                                        (/. X J (RecOf J X))))))
                    [(hol.rewrite (append Defs RepThs))])))
                Cons Fs)
      (hol.simp-always Eqs)))

(define hol.step-type
  Fam Zs [J _ _ Tys] ->
    (hol.fun-list (append Tys (hol.for-recs Fam Tys Tys (/. T I (hol.nth I Zs)))) (hol.nth J Zs)))

(define hol.tree-step
  Fam Slots Zs Reps [J _ _ Tys] F L R Z ->
    (let Xs (hol.con-vars a Tys)
         Plain (hol.args-where Xs Tys (/. T (not (element? T Fam))))
         Where (hol.slot-projections Slots Plain L)
         Idx (hol.for-recs Fam Xs Tys (/. X I I))
         At (/. W K [app W (hol.numeral K)])
         Kids (hol.map2 (/. I K (hol.abs-of Reps I (At R K))) Idx (hol.upto 0 (length Idx)))
         Results (hol.map2 (/. I K (hol.component I Zs (At Z K))) Idx (hol.upto 0 (length Idx)))
      (hol.inject J Zs (hol.app-list F (append (hol.place-args Fam Xs Tys Where Kids) Results)))))

(define hol.place-args
  _ [] _ _ _ -> []
  Fam [X | Xs] [T | Ts] Where Kids ->
    (if (element? T Fam)
        [(hd Kids) | (hol.place-args Fam Xs Ts Where (tl Kids))]
        [(hol.nth-of X Where) | (hol.place-args Fam Xs Ts Where Kids)]))

\\ The J-th component of a tuple, and the tuple with only that component.
(define hol.component
  _ [_] Tm -> Tm
  0 _ Tm -> (hol.const-app fst [Tm])
  J [_ | Zs] Tm -> (hol.component (- J 1) Zs (hol.const-app snd [Tm])))

(define hol.inject
  J Zs Tm -> (hol.tuple (hol.map2 (/. Z I (if (= I J) Tm (hol.arb-of Z))) Zs (hol.upto 0 (length Zs)))))

\\ --- Recursive functions ---
\\
\\ (hol.define Name Equations) defines the functions the equations mention that
\\ are not yet constants, proves the equations and saves them as Name.
\\
\\ A function may recurse on one argument, which must always be at the same
\\ place. There the left-hand side has a constructor applied to variables, and
\\ the other arguments are variables. A recursive call must be on one of the
\\ constructor's arguments; its other arguments are free. Functions on types
\\ defined together are defined together. A missing constructor leaves the
\\ function unspecified there (the value is arb). The simplifier learns the
\\ equations. With no constructor on the left, a single equation defines a
\\ function that the simplifier does not unfold unless told to.

(define hol.define
  Name Eqs ->
    (let Fs (hol.defined-heads Eqs [])
         Fms (hol.elab-equations Fs Eqs)
         Parts (map (fn hol.equation-parts) Fms)
         FVs (map (/. F (hol.head-var F Parts)) Fs)
         Pos (hol.recursive-places FVs Parts)
      (if (empty? Pos)
          (hol.save Name (hol.define-plain Parts))
          (let Defs (hol.define-family FVs Pos Parts)
               Cs (map (/. V [const (hd (tl V)) (hd (tl (tl V)))]) FVs)
               Ths (map (/. Fm (hol.prove-equation Defs (hol.subst-term (hol.pairs FVs Cs) Fm))) Fms)
               _ (hol.simp-always Ths)
            (hol.save Name (hol.conj-thms Ths))))))

(define hol.prove-equation
  Defs Fm -> (trap-error (hol.prove-fm Fm [(hol.rewrite Defs)])
               (/. E (error "hol.define: cannot show ~A (~A)" (hol.show Fm) (error-to-string E)))))

(define hol.defined-heads
  [] Acc -> (reverse Acc)
  [[= L _] | Eqs] Acc -> (let H (if (cons? L) (hd L) L)
                           (cases (element? H Acc) (hol.defined-heads Eqs Acc)
                                  (element? H (hol.defined-consts))
                                    (error "hol.define: ~A is already defined" H)
                                  true (hol.defined-heads Eqs [H | Acc])))
  [E | _] _ -> (error "hol.define: not an equation: ~S" E))

\\ The functions have one type throughout; other variables belong to an equation.
(define hol.elab-equations
  Fs Eqs -> (let Known (map (/. F [F (hol.meta)]) Fs)
                 Raw (map (/. E (let Free (absvector 1)
                                     _ (address-> Free 0 Known)
                                  (hd (hol.elab [] Free E)))) Eqs)
              (hol.unpack (hol.close-types (hol.pack Raw)))))

(define hol.pack
  [Tm] -> [app Tm Tm]
  [Tm | Tms] -> [app Tm (hol.pack Tms)])

(define hol.unpack
  [app Tm Tm] -> [Tm]
  [app Tm Rest] -> [Tm | (hol.unpack Rest)])

\\ [Function Patterns Right]
(define hol.equation-parts
  Fm -> (let LR (hol.dest-eq Fm)
          [(hol.head (hd LR)) (hol.args (hd LR)) (hd (tl LR))]))

(define hol.head-var
  F [[[var F Ty] _ _] | _] -> [var F Ty]
  F [_ | Ps] -> (hol.head-var F Ps))

(define hol.parts-of
  F Parts -> (hol.filter-list (/. P (= F (hd P))) Parts))

\\ [[Function Place] ...], or [] if no function has a constructor on the left.
(define hol.recursive-places
  FVs Parts ->
    (let Places (map (/. F (hol.place-of (map (/. P (hd (tl P))) (hol.parts-of F Parts)))) FVs)
      (cases (not (element? none Places)) (hol.pairs FVs Places)
             (and (= (length FVs) 1) (= (length Parts) 1)) []
             true (error "hol.define: every function needs a constructor pattern"))))

(define hol.place-of
  Rows -> (hol.place-of-h 0 (length (hd Rows)) Rows))

(define hol.place-of-h
  N N _ -> none
  K N Rows -> (if (hol.some? (/. Row (not (= var (hd (hol.nth K Row))))) Rows)
                  K
                  (hol.place-of-h (+ K 1) N Rows)))

(define hol.define-plain
  [[[var F Ty] Args R]] ->
    (do (hol.check-vars F Args)
        (if (hol.mentions? [[var F Ty]] R)
            (error "hol.define: ~A is circular; it needs a constructor pattern to recurse on" F)
            ok)
        (let Def (hol.def F (hol.abs-list Args R))
          (hol.unfold Args Def))))

(define hol.check-vars
  F Vs -> (if (and (hol.distinct? Vs) (not (hol.some? (/. V (not (= (hd V) var))) Vs)))
              ok
              (error "hol.define: the arguments of ~A must be different variables, apart from one constructor" F)))

(define hol.remove-nth
  0 [_ | Xs] -> Xs
  K [X | Xs] -> [X | (hol.remove-nth (- K 1) Xs)])

(define hol.insert-nth
  0 X Xs -> [X | Xs]
  K X [Y | Xs] -> [Y | (hol.insert-nth (- K 1) X Xs)])

\\ What is known of a function: [Var Place ArgTypes ResultType].
(define hol.function-info
  Parts [F K] -> (let N (length (hd (tl (hd (hol.parts-of F Parts)))))
                      Tys (hol.take N (hol.arg-types (hd (tl (tl F)))))
                   [F K Tys (hol.result-after N (hd (tl (tl F))))]))

(define hol.result-after
  0 Ty -> Ty
  N [fun _ B] -> (hol.result-after (- N 1) B))

(define hol.define-family
  FVs Pos Parts ->
    (let Infos (map (/. P (hol.function-info Parts P)) Pos)
         RecTy (hol.recursion-type (hd Infos))
         Info (hol.type-info RecTy)
         Names (hd Info)
         Args (hol.type-args RecTy)
         TySub (hol.pairs (hd (tl Info)) Args)
         Fam (map (/. N (hol.make-type N Args)) Names)
         ByType (map (/. T (hol.function-on T Infos)) Fam)
         _ (if (= (length (hol.filter-list (/. B (not (= B none))) ByType)) (length FVs))
               ok
               (error "hol.define: the functions are not on different types defined together"))
         Outs (map (fn hol.step-result) ByType)
         Steps (mapcan (/. J (map (/. C (hol.define-step Infos Fam ByType Outs TySub Parts J C))
                                  (hd (tl (tl (hol.type-info (hol.nth J Names)))))))
                       (hol.upto 0 (length Names)))
      (map (/. J (hol.define-one Steps (hol.nth J Names) (hol.nth J ByType)))
           (hol.filter-list (/. J (not (= none (hol.nth J ByType)))) (hol.upto 0 (length Names))))))

(define hol.recursion-type
  [_ K Tys _] -> (hol.nth K Tys))

(define hol.function-on
  _ [] -> none
  T [I | Is] -> (if (= T (hol.recursion-type I)) I (hol.function-on T Is)))

\\ The recursor's result: a function of the other arguments.
(define hol.step-result
  none -> bool
  [_ K Tys R] -> (hol.fun-list (hol.remove-nth K Tys) R))

\\ The step function for one constructor.
(define hol.define-step
  Infos Fam ByType Outs TySub Parts J [C GenTys] ->
    (let Tys (map (/. T (hol.subst-type TySub T)) GenTys)
         Out (hol.nth J Outs)
         ZTys (hol.for-recs Fam Tys Tys (/. T I (hol.nth I Outs)))
         Info (hol.nth J ByType)
         Mine (if (= Info none) [] (hol.equation-for C (hd (tl Info)) (hol.parts-of (hd Info) Parts)))
      (if (empty? Mine)
          (hol.abs-list (append (hol.con-vars a Tys) (hol.con-vars z ZTys)) (hol.arb-of Out))
          (let K (hd (tl Info))
               Pats (hd (tl (hd Mine)))
               Right (hd (tl (tl (hd Mine))))
               Xs (hol.args (hol.nth K Pats))
               Others (hol.remove-nth K Pats)
               _ (hol.check-vars (hd (tl (hd Info))) (append Xs Others))
               _ (if (= (length Xs) (length Tys))
                     ok
                     (error "hol.define: ~A has the wrong number of arguments" C))
               Zs (hol.arg-vars z (append Xs (append Others (hol.fvars Right))) ZTys)
               Calls (hol.pairs (hol.args-where Xs Tys (/. T (element? T Fam))) Zs)
            (hol.abs-list (append Xs (append Zs Others)) (hol.replace-calls Infos Calls Right))))))

(define hol.equation-for
  _ _ [] -> []
  C K [[F Pats R] | Ps] -> (let H (hol.head (hol.nth K Pats))
                             (cases (= (hd H) var)
                                      (error "hol.define: give one equation for each constructor, not a variable")
                                    (= (hd (tl H)) C) [[F Pats R]]
                                    true (hol.equation-for C K Ps))))

\\ Recursive calls become uses of the results the recursor supplies.
(define hol.replace-calls
  Infos Calls [abs N Ty B] -> [abs N Ty (hol.replace-calls Infos Calls B)]
  Infos Calls Tm ->
    (let H (hol.head Tm)
         Args (hol.args Tm)
         Info (hol.assoc-info H Infos)
      (cases (empty? Info)
               (if (empty? Args)
                   Tm
                   (hol.app-list (if (= (hd H) abs) (hol.replace-calls Infos Calls H) H)
                                 (map (/. A (hol.replace-calls Infos Calls A)) Args)))
             (<= (length Args) (hd (tl (hd Info)))) (hol.bad-call Tm)
             true
               (let K (hd (tl (hd Info)))
                    Hit (hol.assoc-pair (hol.nth K Args) Calls)
                 (if (empty? Hit)
                     (hol.bad-call Tm)
                     (hol.app-list (hd (tl Hit))
                       (map (/. A (hol.replace-calls Infos Calls A)) (hol.remove-nth K Args))))))))

(define hol.bad-call
  Tm -> (error "hol.define: the recursive call ~A is not on an argument of the constructor" (hol.show Tm)))

(define hol.assoc-info
  _ [] -> []
  F [[F | I] | _] -> [[F | I]]
  F [_ | Is] -> (hol.assoc-info F Is))

(define hol.define-one
  Steps TName [[var F _] K Tys _] ->
    (let Xs (hol.con-vars x Tys)
      (hol.def F (hol.abs-list Xs
                   (hol.app-list (hol.const-app (concat TName .rec) (append Steps [(hol.nth K Xs)]))
                                 (hol.remove-nth K Xs))))))
