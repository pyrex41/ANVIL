\\ examples/hol-programs.shen
\\ Two proofs about programs, checked by the kernel in tools/hol-kernel.shen.

(hol.init-theory)
(hol.datatype ['a] [[list [nil] [cons 'a [list 'a]]]])

\\ --- 1. A compiler for sums and products is correct ---

(hol.datatype [] [[aexp [lit nat] [plus aexp aexp] [times aexp aexp]]])
(hol.datatype [] [[instr [push nat] [add] [mul]]])

(hol.define value
  [[= [value [lit n]] n]
   [= [value [plus a b]] [+ [value a] [value b]]]
   [= [value [times a b]] [* [value a] [value b]]]])

(hol.define ++
  [[= [++ nil ys] ys]
   [= [++ [cons x xs] ys] [cons x [++ xs ys]]]])

(hol.define compile
  [[= [compile [lit n]] [cons [push n] nil]]
   [= [compile [plus a b]] [++ [compile a] [++ [compile b] [cons add nil]]]]
   [= [compile [times a b]] [++ [compile a] [++ [compile b] [cons mul nil]]]]])

\\ on-top f s replaces the two values on top of the stack by f of them.
(hol.define head [[= [head [cons x s]] x]])
(hol.define tail [[= [tail nil] nil] [= [tail [cons x s]] s]])
(hol.define on-top [[= [on-top f s] [cons [f [head [tail s]] [head s]] [tail [tail s]]]]])

(hol.define step
  [[= [step [push n] s] [cons n s]]
   [= [step add s] [on-top + s]]
   [= [step mul s] [on-top * s]]])

(hol.define exec
  [[= [exec nil s] s]
   [= [exec [cons i is] s] [exec is [step i s]]]])

(hol.theorem exec-append
  [! xs ys s [= [exec [++ xs ys] s] [exec ys [exec xs s]]]]
  [(fn hol.induct) (hol.auto [])])

(hol.theorem compiler-correct
  [! e s [= [exec [compile e] s] [cons [value e] s]]]
  [(fn hol.induct) (hol.auto [exec-append on-top])])

\\ --- 2. Running a part of a program is running the program ---
\\ A program maps the number of a function to its body. Functions take one
\\ argument and call each other freely, so they may not stop: run has a bound on
\\ nested calls and gives none when it is reached. If every function in s has
\\ the same body in p and q, and calls only functions in s, then p and q agree
\\ on the functions in s, at every bound.

(hol.datatype ['a] [[opt [none] [some 'a]]])
(hol.datatype [] [[exp [num nat] [arg] [sum exp exp] [ifz exp exp exp] [call nat exp]]])

(hol.define then
  [[= [then none f] none]
   [= [then [some x] f] [f x]]])

(hol.define choose
  [[= [choose 0 a b] a]
   [= [choose [suc n] a b] b]])

(hol.define eval
  [[= [eval c v [num n]] [some n]]
   [= [eval c v arg] [some v]]
   [= [eval c v [sum a b]] [then [eval c v a] [lam x [then [eval c v b] [lam y [some [+ x y]]]]]]]
   [= [eval c v [ifz a t e]] [then [eval c v a] [lam x [choose x [eval c v t] [eval c v e]]]]]
   [= [eval c v [call f a]] [then [eval c v a] [c f]]]])

(hol.define run
  [[= [run p 0 f v] none]
   [= [run p [suc k] f v] [eval [run p k] v [p f]]]])

(hol.define calls-only
  [[= [calls-only s [num n]] true]
   [= [calls-only s arg] true]
   [= [calls-only s [sum a b]] [and [calls-only s a] [calls-only s b]]]
   [= [calls-only s [ifz a t e]] [and [calls-only s a] [calls-only s t] [calls-only s e]]]
   [= [calls-only s [call f a]] [and [s f] [calls-only s a]]]])

(hol.theorem eval-same
  [! e v [==> [! f [==> [s f] [= [c f] [d f]]]]
            [calls-only s e]
            [= [eval c v e] [eval d v e]]]]
  [(fn hol.induct) (hol.auto [])])

(hol.theorem slice-runs-the-same
  [==> [! f [==> [s f] [and [= [p f] [q f]] [calls-only s [q f]]]]]
       [! k f [==> [s f] [= [run p k f] [run q k f]]]]]
  [(hol.intros [same]) (fn hol.induct)
   [cases
     [(hol.intros [f sf]) (hol.ext v) (hol.simp [])]
     [(hol.intros [k ih f sf]) (hol.forward bodies eval-same [ih])
      (hol.ext v) (hol.simp [])]]])

(map (/. N (do (output "~A~%  " N) (hol.print-thm (hol.thm N))))
     [compiler-correct slice-runs-the-same])
(output "axioms: ~A~%" (hol.axioms))
