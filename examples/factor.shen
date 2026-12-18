\\ examples/factor.shen
\\ Demonstrates native `-m egraph` bidirectional saturation + cost-guided KLambda
\\ extraction during ANVIL forging.
\\ Run: anvil forge --closed --print-kl examples/factor.shen -e app-main -o factor-app factor-expr factor-comm factor-fold

(anvil.declare [ac + *])

\\ Fuzz-check and verify distributivity from ring axioms; ANVIL registers both
\\ directions in its native e-graph without KBO looping.
(anvil.fuzz-law mul-dist-fuzz [[a int] [b int] [c int]]
  [[* a [+ b c]] = [+ [* a b] [* a c]]] 1 100)

(anvil.verify-law mul-dist
  [all a [all b [all c [[* a [+ b c]] = [+ [* a b] [* a c]]]]]]
  [[all x [all y [all z [[* x [+ y z]] = [+ [* x y] [* x z]]]]]]])

\\ Direct factoring: (+ (* A B) (* A C)) -> (* A (+ B C))
(define factor-expr
  A B C -> (+ (* A B) (* A C)))

\\ Commutativity + distributivity in e-graph: (+ (* B A) (* C A)) -> (* A (+ B C))
(define factor-comm
  A B C -> (+ (* B A) (* C A)))

\\ Factoring followed by constant folding: (+ (* X 2) (* X 3)) -> (* X (+ 2 3)) -> (* X 5)
(define factor-fold
  X -> (+ (* X 2) (* X 3)))

(define app-main
  -> (output "expr=~S comm=~S fold=~S~%"
             (factor-expr 7 3 4)
             (factor-comm 7 3 4)
             (factor-fold 9)))
