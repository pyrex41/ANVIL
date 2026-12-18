\\ Random THORN problems, shrunk with prop. Each problem is checked by anvil_generate.py, which runs it
\\ under stock THORN and the optional prover with caching off, automatic and aggressive.
\\ Every draw shrinks toward 0, so choice 0 is always the simplest option.

(define anvil-gen.pick
  S Xs -> (nth (+ 1 (prop.draw-nat S (- (length Xs) 1))) Xs))

\\ Classes: one unary predicate with Horn rules (the Horn cache), several predicates with Horn
\\ rules, and full first-order formulas (the non-Horn cache).
(define anvil-gen.preds
  horn1 -> [[p 1]]
  _ -> [[p 1] [q 1] [r 2]])

(define anvil-gen.funs
  horn1 -> [[e 2] [n 1]]
  _ -> [[g 1] [h 2]])

(define anvil-gen.consts -> [a b d])

(define anvil-gen.vars -> [x y z])

(define anvil-gen.term
  Class S Vars 0 -> (anvil-gen.pick S (append (anvil-gen.consts) Vars))
  Class S Vars D -> (if (< (prop.draw-nat S 2) 2)
                        (anvil-gen.term Class S Vars 0)
                        (let F (anvil-gen.pick S (anvil-gen.funs Class))
                          [(hd F) | (anvil-gen.terms Class S Vars (- D 1) (hd (tl F)))])))

(define anvil-gen.terms
  _ _ _ _ 0 -> []
  Class S Vars D N -> (let T (anvil-gen.term Class S Vars D)
                        [T | (anvil-gen.terms Class S Vars D (- N 1))]))

(define anvil-gen.atom
  Class S Vars -> (let P (anvil-gen.pick S (anvil-gen.preds Class))
                    [(hd P) | (anvil-gen.terms Class S Vars 2 (hd (tl P)))]))

\\ Quantify every variable in order of first use.
(define anvil-gen.used
  [] Acc -> Acc
  [X | Y] Acc -> (anvil-gen.used Y (anvil-gen.used X Acc))
  X Acc -> (if (and (element? X (anvil-gen.vars)) (not (element? X Acc))) (append Acc [X]) Acc))

(define anvil-gen.wrap
  [] F -> F
  [V | Vs] F -> [all V (anvil-gen.wrap Vs F)])

(define anvil-gen.close
  F -> (anvil-gen.wrap (anvil-gen.used F []) F))

(define anvil-gen.conj
  [A] -> A
  [A | As] -> [A & (anvil-gen.conj As)])

(define anvil-gen.atoms
  _ _ 0 -> []
  Class S N -> (let A (anvil-gen.atom Class S (anvil-gen.vars))
                 [A | (anvil-gen.atoms Class S (- N 1))]))

\\ A Horn clause: a fact, or a body of one to three atoms implying a head.
(define anvil-gen.clause
  Class S -> (let Body (prop.draw-nat S 3)
                  Atoms (anvil-gen.atoms Class S (+ Body 1))
               (anvil-gen.close (if (= Body 0) (hd Atoms) [(anvil-gen.conj (tl Atoms)) => (hd Atoms)]))))

\\ A first-order formula over the variables already bound.
(define anvil-gen.formula
  Class S Vars 0 -> (anvil-gen.atom Class S Vars)
  Class S Vars D ->
    (let K (prop.draw-nat S 8)
         Free (difference (anvil-gen.vars) Vars)
         D1 (- D 1)
      (cases (< K 2) (anvil-gen.atom Class S Vars)
             (= K 2) [~ (anvil-gen.formula Class S Vars D1)]
             (= K 3) [(anvil-gen.formula Class S Vars D1) & (anvil-gen.formula Class S Vars D1)]
             (= K 4) [(anvil-gen.formula Class S Vars D1) v (anvil-gen.formula Class S Vars D1)]
             (= K 5) [(anvil-gen.formula Class S Vars D1) => (anvil-gen.formula Class S Vars D1)]
             (= K 6) [(anvil-gen.formula Class S Vars D1) <=> (anvil-gen.formula Class S Vars D1)]
             (empty? Free) (anvil-gen.atom Class S Vars)
             true [(if (= K 7) all exists) (hd Free)
                   (anvil-gen.formula Class S [(hd Free) | Vars] D1)])))

(define anvil-gen.take
  0 _ -> []
  N [X | Xs] -> [X | (anvil-gen.take (- N 1) Xs)])

\\ Start with some universal variables so that rules have something to range over.
(define anvil-gen.sentence
  Class S -> (let Vars (anvil-gen.take (prop.draw-nat S 2) (anvil-gen.vars))
               (anvil-gen.wrap Vars (anvil-gen.formula Class S Vars 3))))

(define anvil-gen.axiom
  fol S -> (anvil-gen.sentence fol S)
  Class S -> (anvil-gen.clause Class S))

\\ Queries: a ground atom or a closed formula of the class's shape.
(define anvil-gen.query
  fol S -> (anvil-gen.sentence fol S)
  Class S -> (if (= 0 (prop.draw-nat S 3))
                 (anvil-gen.close [(anvil-gen.atom Class S [x]) => (anvil-gen.atom Class S [x])])
                 (anvil-gen.atom Class S [])))

(define anvil-gen.repeat
  _ 0 -> []
  G N -> (let X (thaw G) [X | (anvil-gen.repeat G (- N 1))]))

\\ Optionally a small Prolog memory, so that searches run near exhaustion, where cache keys
\\ depend on the free variable offset. A draw of 0 keeps the default.
(define anvil-gen.problem
  S -> (let Class (anvil-gen.pick S [horn1 fol horn])
            Depth (+ 2 (prop.draw-nat S 12))
            Memory (if (and (value anvil-gen.memory?) (> (prop.draw-nat S 2) 0))
                       (+ 12 (prop.draw-nat S 120)) 0)
            MP (if (and (= Class horn1) (= 1 (prop.draw-nat S 1)))
                   [[all x [all y [[[p [e x y]] & [p x]] => [p y]]]]] [])
            KB (anvil-gen.repeat (freeze (anvil-gen.axiom Class S)) (+ 1 (prop.draw-nat S 5)))
            Qs (anvil-gen.repeat (freeze (anvil-gen.query Class S)) (+ 1 (prop.draw-nat S 3)))
         [Depth Memory (append MP KB) Qs]))

\\ Encode a four-vertex graph as Horn rules. Three steps suffice for
\\ every simple path. Compute the closure independently by forward
\\ propagation, then ask THORN about each vertex and repeat the first.
(define anvil-gen.graph
  S -> (let Nodes [a b c d]
            Start (anvil-gen.pick S Nodes)
            Edges (anvil-gen.repeat (freeze [(anvil-gen.pick S Nodes) (anvil-gen.pick S Nodes)])
                                    (prop.draw-nat S 8))
         [graph Start Edges]))

(define anvil-gen.reachable
  [] Seen -> Seen
  [[A B] | Rest] Seen ->
    (anvil-gen.reachable Rest (if (element? A Seen) (adjoin B Seen) Seen)))

(define anvil-gen.rule
  [A B] -> [[p A] => [p B]])

(define anvil-gen.assertions
  [] _ -> ""
  [V | Vs] Seen ->
    (cn (make-string "(if (= (<-kb [p ~A]) ~A) ok (simple-error ~Awrong reachability for ~A~A))~%"
                     V (element? V Seen) (n->string 34) V (n->string 34))
        (anvil-gen.assertions Vs Seen)))

(define anvil-gen.render
  [graph Start Edges] ->
    (let Pass (anvil-gen.reachable Edges [Start])
         Seen (anvil-gen.reachable Edges (anvil-gen.reachable Edges Pass))
         KB [[p Start] | (map (fn anvil-gen.rule) Edges)]
      (cn (make-string "(thorn.defaults)~%(set thorn.*depth* 4)~%(kb-> ~A)~%" KB)
          (anvil-gen.assertions [a b c d a] Seen)))
  [Depth Memory KB Qs] ->
    (cn (make-string "(thorn.defaults)~%(set thorn.*depth* ~A)~%~A(kb-> ~A)~%" Depth
                     (if (= Memory 0) "" (make-string "(prolog-memory ~A)~%" Memory)) KB)
        (anvil-gen.queries Qs)))

(define anvil-gen.queries
  [] -> ""
  [Q | Qs] -> (cn (make-string "(<-kb ~A)~%" Q) (anvil-gen.queries Qs)))

(set anvil-gen.n 0)

\\ Exit 0 agrees, 1 differs, 3 stock was too slow: discard.
(define anvil-gen.agree?
  Problem ->
    (let N (set anvil-gen.n (+ 1 (value anvil-gen.n)))
         Dir (value anvil-gen.dir)
         File (make-string "~A/p~A.shen" Dir N)
         _ (write-to-file File (anvil-gen.render Problem))
         R (process.run "python3" ["-B" (value anvil-gen.check) "check" File (cn Dir "/stats.txt")]
             (buffer.from-string "") [[timeout 900000]])
      (anvil-gen.verdict File R)))

(define anvil-gen.verdict
  File (:result.ok Report) ->
    (let Code (anvil-gen.code (process.status Report))
         Out (buffer.string (process.output-bytes Report))
      (cases (= Code 0) true
             (= Code 3) (simple-error "prop:discard")
             (= Code 1) (do (output "~%DIFF ~A~%~A" File Out) false)
             true (error "check exited ~A: ~A~A" Code Out (buffer.string (process.error-bytes Report)))))
  _ (:result.err (@p E _)) -> (error "check failed to run: ~A" (io.error-message E)))

(define anvil-gen.code
  (:process.exited N) -> N
  _ -> 99)

(define anvil-gen.main
  Dir Check Seed Trials Memory Graph ->
    (let _ (set anvil-gen.dir Dir)
         _ (set anvil-gen.check Check)
         _ (set anvil-gen.memory? Memory)
         Gen (if Graph (fn anvil-gen.graph) (fn anvil-gen.problem))
         Name (if Graph "THORN graph reachability" "THORN prover agrees with stock")
         R (prop.check-seed Name Seed Trials Gen (fn anvil-gen.agree?))
      (do (output "~%~A~%" (prop.format R))
          (if (prop.failed? R)
              (do (output "~%Shrunk:~%")
                  (anvil-gen.agree? (prop.shrunk R))
                  (write-to-file (cn Dir "/shrunk.shen") (anvil-gen.render (prop.shrunk R)))
                  (output "~A/shrunk.shen~%" Dir))
              skip)
          (prop.passed? R))))
