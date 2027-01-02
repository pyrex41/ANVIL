\\ tests/hol-datatype.shen
\\ Tests for terms, the simplifier, tactics, inductive relations, datatypes and
\\ recursive functions. Each theorem is compared with what it should say.

(define hol-dt.proves
  Name S Th ->
    (if (and (empty? (hol.thm-hyps Th)) (hol.alpha-eq? (hol.fm S) (hol.thm-concl Th)))
        (output "~A ... PASS~%" Name)
        (do (hol.print-thm Th) (error "~A ... FAIL" Name))))

\\ The attempt must stop with an error that mentions Part.
(define hol-dt.refuses
  Name Part Thunk ->
    (let R (trap-error (do (thaw Thunk) accepted) (/. E (error-to-string E)))
      (cases (= R accepted) (error "~A ... FAIL (accepted)" Name)
             (hol-dt.within? Part R) (output "~A ... PASS (refused)~%" Name)
             true (error "~A ... FAIL (wrong error: ~A)" Name R))))

(define hol-dt.within?
  _ "" -> false
  P (@s C S) -> (or (hol-dt.prefix? P (@s C S)) (hol-dt.within? P S)))

(define hol-dt.prefix?
  "" _ -> true
  _ "" -> false
  (@s C P) (@s C S) -> (hol-dt.prefix? P S)
  _ _ -> false)

(define hol-dt.simp
  S -> (hol.prove S [(hol.simp [])]))

(hol.init-theory)

\\ --- The simplifier ---
(hol-dt.proves "one-point-forall" [= [! x [==> [= x a] [p x]]] [p a]]
  (hol-dt.simp [= [! x [==> [= x a] [p x]]] [p a]]))
(hol-dt.proves "one-point-exists" [= [? x y [and [q y] [= x a] [p x]]] [and [? y [q y]] [p a]]]
  (hol.prove [= [? x y [and [q y] [= x a] [p x]]] [and [? y [q y]] [p a]]]
    [(hol.by-cases h [p a]) (hol.auto [])]))
(hol-dt.proves "conditional-rewrite" [==> [! n [==> [p n] [= [f n] 0]]] [p 3] [= [f 3] 0]]
  (hol.prove [==> [! n [==> [p n] [= [f n] 0]]] [p 3] [= [f 3] 0]] [(hol.auto [])]))
(hol-dt.proves "eta" [= [lam x [f x]] f] (hol-dt.simp [= [lam x [f x]] f]))
(hol-dt.proves "arithmetic" [= [+ 2 [* 2 3]] 8] (hol-dt.simp [= [+ 2 [* 2 3]] 8]))
(hol-dt.proves "bound-variable-of-an-assumption" [==> [= x 0] [! x [= [+ 0 x] x]]]
  (hol.prove [==> [= x 0] [! x [= [+ 0 x] x]]] [(hol.simp [])]))
(hol-dt.refuses "simp-cannot-prove-false" "goal is left" (freeze (hol-dt.simp [= [+ 1 1] 3])))
(hol-dt.refuses "simp-cannot-generalise" "goal is left"
  (freeze (hol.prove [==> [= [f x] 0] [! y [= [f y] 0]]] [(hol.simp [])])))
(hol-dt.refuses "type-error" "does not fit" (freeze (hol.fm [= 0 true])))
(hol-dt.refuses "infinite-type" "infinite type" (freeze (hol.tm [f f])))

\\ --- Inductive relations ---
(hol.inductive [] [[even [nat -> bool]] [odd [nat -> bool]]]
  [[even 0] [==> [odd n] [even [suc n]]] [==> [even n] [odd [suc n]]]])
(hol-dt.proves "inductive-rules"
  [and [even 0] [! n [==> [odd n] [even [suc n]]]] [! n [==> [even n] [odd [suc n]]]]]
  (hol.thm even.rules))
(hol-dt.proves "inductive-cases"
  [and [! z [==> [even z] [or [= z 0] [? n [and [= z [suc n]] [odd n]]]]]]
       [! z [==> [odd z] [? n [and [= z [suc n]] [even n]]]]]]
  (hol.thm even.cases))
(hol-dt.proves "inversion" [~ [odd 2]]
  (hol.prove [~ [odd 2]]
    [(hol.intros [h]) (hol.forward a even.cases [h]) (hol.simp-at a []) (hol.forward b even.cases [a])
     (hol.simp-at b []) (hol.forward c even.cases [b]) (hol.simp-at c [])]))
(hol.inductive [[r ['a -> 'a -> bool]]] [[star ['a -> 'a -> bool]]]
  [[star x x] [==> [r x y] [star y z] [star x z]]])
(hol-dt.proves "transitive-closure"
  [! x y [==> [star r x y] [! z [==> [star r y z] [star r x z]]]]]
  (hol.prove [! x y [==> [star r x y] [! z [==> [star r y z] [star r x z]]]]]
    [(hol.use-theorem i star.induct [r [lam x y [! z [==> [star r y z] [star r x z]]]]])
     (hol.apply i) (fn hol.split)
     [cases [(hol.auto [])]
            [(hol.intros [x y z h ih w k]) (hol.forward m ih [k])
             (hol.forward n star.rules [h m]) (hol.simp [])]]]))
(hol-dt.refuses "relation-left-of-implication" "left of"
  (freeze (hol.inductive [] [[bad [nat -> bool]]] [[==> [==> [bad n] false] [bad n]]])))

\\ --- Datatypes ---
(hol.datatype ['a] [[list [nil] [cons 'a [list 'a]]]])
(hol-dt.proves "list-induct"
  [! p [==> [and [p nil] [! x xs [==> [p xs] [p [cons x xs]]]]] [! l [p l]]]] (hol.thm list.induct))
(hol-dt.proves "list-cases" [! l [or [= l nil] [? x xs [= l [cons x xs]]]]] (hol.thm list.cases))
(hol-dt.proves "distinct" [~ [= nil [cons x xs]]] (hol-dt.simp [~ [= nil [cons x xs]]]))
(hol-dt.proves "one-to-one" [= [= [cons x xs] [cons y ys]] [and [= x y] [= xs ys]]]
  (hol-dt.simp [= [= [cons x xs] [cons y ys]] [and [= x y] [= xs ys]]]))
\\ Repeated argument types, a parameter used twice, and a function argument.
(hol.datatype ['k 'v] [[bush [tip] [node [bush 'k 'v] 'k 'k 'v ['k -> 'v] [bush 'k 'v]]]])
(hol-dt.proves "one-to-one-six-arguments"
  [= [= [node l a b v f r] [node l2 a2 b2 v2 f2 r2]]
     [and [= l l2] [= a a2] [= b b2] [= v v2] [= f f2] [= r r2]]]
  (hol.prove [= [= [node l a b v f r] [node l2 a2 b2 v2 f2 r2]]
                [and [= l l2] [= a a2] [= b b2] [= v v2] [= f f2] [= r r2]]]
    [(hol.by-cases h [= l l2]) (hol.simp [])
     [cases [(hol.by-cases i [= f f2]) (hol.simp []) (hol.by-cases j [= r r2]) (hol.simp [])
             (hol.auto [])]]]))
(hol.datatype [] [[term [var-of nat] [fn-of nat terms]] [terms [done] [more term terms]]])
(hol-dt.refuses "nested-type" "define them together"
  (freeze (hol.datatype [] [[rose [rose-node [list rose]]]])))
(hol-dt.refuses "empty-type" "empty" (freeze (hol.datatype [] [[void [loop void]]])))
(hol-dt.refuses "type-defined-twice" "already defined" (freeze (hol.datatype [] [[list [nil2]]])))

\\ --- Recursive functions ---
(hol.define ++ [[= [++ nil ys] ys] [= [++ [cons x xs] ys] [cons x [++ xs ys]]]])
(hol.define rev [[= [rev nil] nil] [= [rev [cons x xs]] [++ [rev xs] [cons x nil]]]])
(hol.define onto [[= [onto ys nil] ys] [= [onto ys [cons x xs]] [onto [cons x ys] xs]]])
(hol.define size
  [[= [size [var-of n]] 1] [= [size [fn-of n ts]] [suc [sizes ts]]]
   [= [sizes done] 0] [= [sizes [more t ts]] [+ [size t] [sizes ts]]]])
(hol.define same
  [[= [same [var-of n]] [var-of n]] [= [same [fn-of n ts]] [fn-of n [sames ts]]]
   [= [sames done] done] [= [sames [more t ts]] [more [same t] [sames ts]]]])
(hol.define flip [[= [flip [pair a b]] [pair b a]]])
(hol.define xor [[= [xor true b] [~ b]] [= [xor false b] b]])
(hol.define first [[= [first [cons x xs]] x]])

(hol.theorem app-nil [! xs [= [++ xs nil] xs]] [(fn hol.induct) (hol.auto [])])
(hol.theorem app-assoc [! xs ys zs [= [++ [++ xs ys] zs] [++ xs [++ ys zs]]]]
  [(fn hol.induct) (hol.auto [])])
(hol.theorem rev-app [! xs ys [= [rev [++ xs ys]] [++ [rev ys] [rev xs]]]]
  [(fn hol.induct) (hol.auto [app-nil app-assoc])])
(hol-dt.proves "rev-rev" [! xs [= [rev [rev xs]] xs]]
  (hol.prove [! xs [= [rev [rev xs]] xs]] [(fn hol.induct) (hol.auto [rev-app])]))
(hol-dt.proves "accumulator" [! xs ys [= [onto ys xs] [++ [rev xs] ys]]]
  (hol.prove [! xs ys [= [onto ys xs] [++ [rev xs] ys]]] [(fn hol.induct) (hol.auto [app-assoc])]))
(hol-dt.proves "mutual-induction" [and [! t [= [same t] t]] [! ts [= [sames ts] ts]]]
  (hol.prove [and [! t [= [same t] t]] [! ts [= [sames ts] ts]]] [(fn hol.induct) (hol.auto [])]))
(hol-dt.proves "pair-pattern" [! p [= [flip [flip p]] p]]
  (hol.prove [! p [= [flip [flip p]] p]] [(fn hol.induct) (hol.auto [])]))
(hol-dt.proves "bool-pattern" [! a b [= [xor a b] [xor b a]]]
  (hol.prove [! a b [= [xor a b] [xor b a]]]
    [(fn hol.induct) (hol.auto []) (hol.by-cases h b) (hol.simp [])]))
(hol-dt.proves "cases-on" [! n [==> [~ [= n 0]] [? m [= n [suc m]]]]]
  (hol.prove [! n [==> [~ [= n 0]] [? m [= n [suc m]]]]]
    [(hol.intros [n h]) (hol.cases-on n) (hol.auto [])]))
(hol-dt.proves "missing-case-is-unspecified" [= [first [cons 1 nil]] 1]
  (hol-dt.simp [= [first [cons 1 nil]] 1]))
(hol-dt.refuses "missing-case-proves-nothing" "goal is left"
  (freeze (hol-dt.simp [= [first nil] 0])))
(hol-dt.refuses "recursion-not-on-a-part" "not on an argument"
  (freeze (hol.define spin [[= [spin 0] 0] [= [spin [suc n]] [suc [spin [suc n]]]]])))
(hol-dt.refuses "recursion-without-a-pattern" "circular"
  (freeze (hol.define grow [[= [grow n] [suc [grow n]]]])))
(hol-dt.refuses "repeated-variable" "different variables"
  (freeze (hol.define eqq [[= [eqq nil y] y] [= [eqq [cons x y] y] y]])))
(hol-dt.refuses "defined-twice" "already defined" (freeze (hol.define again [[= [rev nil] nil]])))

(if (= (hol.axioms) [eta select infinity])
    (output "axioms ... PASS~%")
    (error "unexpected axioms ~A" (hol.axioms)))
(output "ALL HOL DATATYPE TESTS PASSED~%")
