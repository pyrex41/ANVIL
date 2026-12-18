\\ examples/tree.shen
\\ Demonstrates algebraic datatype declaration (defdata), multi-constructor
\\ structural induction, AC e-graph discharge, and compile-time mirror elimination.
\\ Run: anvil forge --closed --print-kl examples/tree.shen -e app-main -o tree-app

(anvil.declare [ac +])
(defdata tree [leaf int] [node tree tree])

(defverified mirror
  [leaf X]   -> [leaf X]
  [node L R] -> [node (mirror R) (mirror L)])

(defverified tree-sum
  [leaf X]   -> X
  [node L R] -> (+ (tree-sum L) (tree-sum R)))

(anvil.verify-law mirror-involutive
  [all t [[mirror [mirror t]] = t]] [])

(anvil.verify-law sum-mirror-invariant
  [all t [[tree-sum [mirror t]] = [tree-sum t]]] [])

(define fast-sum
  T -> (tree-sum (mirror T)))

(define app-main
  -> (output "~S~%" (fast-sum [node [node [leaf 2] [leaf 5]] [leaf 8]])))
