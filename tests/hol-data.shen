\\ tests/hol-data.shen
\\ Tests for options, lists, strings and the chain tactic.

(define hol-data.proves
  Name S Script -> (let Th (hol.prove S Script)
                     (if (empty? (hol.thm-hyps Th))
                         (output "~A ... PASS~%" Name)
                         (error "~A ... FAIL" Name))))

(define hol-data.refuses
  Name S Script -> (if (= refused (trap-error (hol.prove S Script) (/. E refused)))
                       (output "~A ... PASS (refused)~%" Name)
                       (error "~A ... FAIL (accepted)" Name)))

(hol.init-data)

(hol-data.proves "different-strings" [~ [= "abc" "abd"]] [(hol.simp [])])
(hol-data.proves "prefix-strings" [~ [= "ab" "abc"]] [(hol.simp [])])
(hol-data.proves "a-string-is-its-bits" [= "A" [string.1 [string.0 [string.0 [string.0
  [string.0 [string.0 [string.1 [string.0 string.end]]]]]]]]] [(hol.simp [])])
(hol-data.refuses "equal-strings-differ" [~ [= "abc" "abc"]] [(hol.simp [])])
(hol-data.refuses "different-strings-equal" [= "abc" "abd"] [(hol.simp [])])
(if (= (hol.show (hol.tm "c#0;az~c#255;")) "c#0;az~c#255;")
    (output "strings-print-as-written ... PASS~%")
    (error "strings-print-as-written ... FAIL"))

(hol-data.proves "look-finds-the-first"
  [= [look [cons [pair "a" 1] [cons [pair "b" 2] [cons [pair "b" 3] nil]]] "b"] [some 2]] [(hol.simp [])])
(hol-data.proves "look-missing" [= [look [cons [pair "a" 1] nil] "b"] none] [(hol.simp [])])
(hol-data.proves "map-append" [! xs [= [map f [append xs ys]] [append [map f xs] [map f ys]]]]
  [(fn hol.induct) (hol.auto [])])

\\ chain settles y from an assumption, and goes through several facts.
(hol-data.proves "chain-transitive"
  [==> [! x y z [==> [r x y] [r y z] [r x z]]] [r a b] [r b c] [r c d] [r a d]] [(hol.chain [])])
(hol-data.proves "chain-contradiction" [==> [! x [==> [p x] [~ [q x]]]] [p a] [q a] [= 0 1]] [(hol.chain [])])
(hol-data.proves "chain-nested-premise"
  [==> [==> [! x [==> [p x] [q x]]] t] [! x [==> [p x] [s x]]] [! x [==> [s x] [q x]]] t] [(hol.chain [])])
(hol-data.refuses "chain-converse" [==> [! x [==> [p x] [q x]]] [q a] [p a]] [(hol.chain [])])
(hol-data.refuses "chain-wrong-witness" [==> [! x [==> [r x x] [p x]]] [r a b] [p a]] [(hol.chain [])])
(hol-data.refuses "chain-generalise" [==> [p a] [! x [p x]]] [(hol.chain [])])

\\ Induction over one type of a family that has two.
(hol.datatype [] [[tree2 [tip2 nat] [fork trees2]] [trees2 [none2] [more2 tree2 trees2]]])
(hol.define grow.eqs
  [[= [grow [tip2 n]] [tip2 [suc n]]] [= [grow [fork ts]] [fork [grows ts]]]
   [= [grows none2] none2] [= [grows [more2 t ts]] [more2 [grow t] [grows ts]]]])
(hol-data.proves "induct-one-of-a-family" [! t [~ [= [grow t] [tip2 0]]]]
  [(fn hol.induct) (hol.auto [])])
(hol-data.refuses "induct-one-of-a-family-false" [! t [= [grow t] t]] [(fn hol.induct) (hol.auto [])])

(if (= (hol.axioms) [eta select infinity])
    (output "axioms ... PASS~%")
    (error "unexpected axioms ~A" (hol.axioms)))
(output "ALL HOL DATA TESTS PASSED~%")
