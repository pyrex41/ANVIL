\\ tools/hol-numbers.shen
\\ Number tower (int, rat, real via Cauchy sequences, complex) and analysis
\\ layer (limits, partial sums, Dirichlet series for zeta, RH statement)
\\ built on top of the hol.* kernel.

\\ --- Integers (int) as Pairs of nat ---

(define hol-num.mk-int-tm -> [const mk-int [fun nat [fun nat int]]])
(define hol-num.mk-int A B -> [app [app (hol-num.mk-int-tm) A] B])

(define hol-num.int-add-tm -> [const int+ [fun int [fun int int]]])
(define hol-num.int-neg-tm -> [const int-neg [fun int int]])
(define hol-num.int-mul-tm -> [const int* [fun int [fun int int]]])
(define hol-num.int-eq-tm  -> [const int= [fun int [fun int bool]]])

(define hol-num.mk-int-add X Y -> [app [app (hol-num.int-add-tm) X] Y])
(define hol-num.mk-int-neg X   -> [app (hol-num.int-neg-tm) X])
(define hol-num.mk-int-mul X Y -> [app [app (hol-num.int-mul-tm) X] Y])
(define hol-num.mk-int-eq  X Y -> [app [app (hol-num.int-eq-tm) X] Y])

(define hol-num.nat-to-int N -> (hol-num.mk-int N (hol.zero-tm)))

(define hol-num.ax-int-eq
  A B C D ->
    [thm [] (hol.mk-eq (hol-num.mk-int-eq (hol-num.mk-int A B) (hol-num.mk-int C D))
                       (hol.mk-eq (hol.mk-add A D) (hol.mk-add C B)))])

(define hol-num.ax-int-add
  A B C D ->
    [thm [] (hol.mk-eq (hol-num.mk-int-add (hol-num.mk-int A B) (hol-num.mk-int C D))
                       (hol-num.mk-int (hol.mk-add A C) (hol.mk-add B D)))])

(define hol-num.ax-int-neg
  A B ->
    [thm [] (hol.mk-eq (hol-num.mk-int-neg (hol-num.mk-int A B))
                       (hol-num.mk-int B A))])

(define hol-num.ax-int-mul
  A B C D ->
    [thm [] (hol.mk-eq (hol-num.mk-int-mul (hol-num.mk-int A B) (hol-num.mk-int C D))
                       (hol-num.mk-int (hol.mk-add (hol.mk-mul A C) (hol.mk-mul B D))
                                       (hol.mk-add (hol.mk-mul A D) (hol.mk-mul B C))))])

(define hol-num.prove-int-add-comm
  A B C D ->
    (let L1 (hol-num.ax-int-add A B C D)
         R1 (hol-num.ax-int-add C D A B)
         C1 (hol.prove-add-comm A C)
         C2 (hol.prove-add-comm B D)
         Cong (hol.hol-ap-term-2 (hol-num.mk-int-tm) C1 C2)
      (hol.r-trans L1 (hol.r-trans Cong (hol.hol-sym R1)))))

(define hol-num.prove-int-add-inv
  A B ->
    (let Neg (hol-num.ax-int-neg A B)
         ZeroInt (hol-num.mk-int (hol.zero-tm) (hol.zero-tm))
         AddStep (hol.hol-ap-term-2 (hol-num.int-add-tm) (hol.r-refl (hol-num.mk-int A B)) Neg)
         Def (hol-num.ax-int-add A B B A)
         SumEq (hol.r-trans AddStep Def)
         LHS (hol.r-trans (hol.prove-add-right-zero (hol.mk-add A B))
                          (hol.prove-add-comm A B))
         RHS (hol.hol-sym (hol.ax-add-zero (hol.mk-add B A)))
         NatEq (hol.r-trans LHS RHS)
         EqDef (hol-num.ax-int-eq (hol.mk-add A B) (hol.mk-add B A) (hol.zero-tm) (hol.zero-tm))
         SetoidEq (hol.r-eq-mp (hol.hol-sym EqDef) NatEq)
         LiftEq (hol.hol-sym (hol.hol-ap-term-2 (hol-num.int-eq-tm) SumEq (hol.r-refl ZeroInt)))
      (hol.r-eq-mp LiftEq SetoidEq)))

\\ --- Rationals (rat) as Pairs of int ---

(define hol-num.mk-rat-tm -> [const mk-rat [fun int [fun int rat]]])
(define hol-num.mk-rat P Q -> [app [app (hol-num.mk-rat-tm) P] Q])

(define hol-num.rat-add-tm -> [const rat+ [fun rat [fun rat rat]]])
(define hol-num.rat-mul-tm -> [const rat* [fun rat [fun rat rat]]])
(define hol-num.rat-eq-tm  -> [const rat= [fun rat [fun rat bool]]])

(define hol-num.mk-rat-add X Y -> [app [app (hol-num.rat-add-tm) X] Y])
(define hol-num.mk-rat-mul X Y -> [app [app (hol-num.rat-mul-tm) X] Y])
(define hol-num.mk-rat-eq  X Y -> [app [app (hol-num.rat-eq-tm) X] Y])

(define hol-num.int-one -> (hol-num.mk-int (hol.mk-suc (hol.zero-tm)) (hol.zero-tm)))
(define hol-num.int-to-rat P -> (hol-num.mk-rat P (hol-num.int-one)))

(define hol-num.ax-rat-eq
  P Q R S ->
    [thm [] (hol.mk-eq (hol-num.mk-rat-eq (hol-num.mk-rat P Q) (hol-num.mk-rat R S))
                       (hol-num.mk-int-eq (hol-num.mk-int-mul P S) (hol-num.mk-int-mul R Q)))])

(define hol-num.ax-rat-add
  P Q R S ->
    [thm [] (hol.mk-eq (hol-num.mk-rat-add (hol-num.mk-rat P Q) (hol-num.mk-rat R S))
                       (hol-num.mk-rat (hol-num.mk-int-add (hol-num.mk-int-mul P S) (hol-num.mk-int-mul R Q))
                                       (hol-num.mk-int-mul Q S)))])

(define hol-num.ax-rat-mul
  P Q R S ->
    [thm [] (hol.mk-eq (hol-num.mk-rat-mul (hol-num.mk-rat P Q) (hol-num.mk-rat R S))
                       (hol-num.mk-rat (hol-num.mk-int-mul P R) (hol-num.mk-int-mul Q S)))])

\\ --- Reals (real) via Cauchy Sequences of rat ---

(define hol-num.mk-real-tm -> [const mk-real [fun [fun nat rat] real]])
(define hol-num.mk-real Seq -> [app (hol-num.mk-real-tm) Seq])

(define hol-num.rat-to-real Q -> (hol-num.mk-real [abs n nat Q]))

(define hol-num.real-add-tm -> [const real+ [fun real [fun real real]]])
(define hol-num.real-neg-tm -> [const real-neg [fun real real]])
(define hol-num.real-mul-tm -> [const real* [fun real [fun real real]]])
(define hol-num.real-eq-tm  -> [const real= [fun real [fun real bool]]])
(define hol-num.real-lt-tm  -> [const real< [fun real [fun real bool]]])

(define hol-num.mk-real-add X Y -> [app [app (hol-num.real-add-tm) X] Y])
(define hol-num.mk-real-neg X   -> [app (hol-num.real-neg-tm) X])
(define hol-num.mk-real-mul X Y -> [app [app (hol-num.real-mul-tm) X] Y])
(define hol-num.mk-real-eq  X Y -> [app [app (hol-num.real-eq-tm) X] Y])
(define hol-num.mk-real-lt  X Y -> [app [app (hol-num.real-lt-tm) X] Y])

(define hol-num.cauchy-eq-tm -> [const cauchy-equiv [fun [fun nat rat] [fun [fun nat rat] bool]]])
(define hol-num.mk-cauchy-eq A B -> [app [app (hol-num.cauchy-eq-tm) A] B])

(define hol-num.real-zero -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.mk-int (hol.zero-tm) (hol.zero-tm)) (hol-num.int-one))))
(define hol-num.real-one  -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.int-one) (hol-num.int-one))))
(define hol-num.half-real -> (hol-num.rat-to-real (hol-num.mk-rat (hol-num.int-one) (hol-num.mk-int (hol.mk-suc (hol.mk-suc (hol.zero-tm))) (hol.zero-tm)))))

(define hol-num.ax-real-add
  A B ->
    [thm [] (hol.mk-eq (hol-num.mk-real-add (hol-num.mk-real A) (hol-num.mk-real B))
                       (hol-num.mk-real [abs n nat (hol-num.mk-rat-add [app A [var n nat]] [app B [var n nat]])]))])

(define hol-num.ax-real-mul
  A B ->
    [thm [] (hol.mk-eq (hol-num.mk-real-mul (hol-num.mk-real A) (hol-num.mk-real B))
                       (hol-num.mk-real [abs n nat (hol-num.mk-rat-mul [app A [var n nat]] [app B [var n nat]])]))])

(define hol-num.ax-real-neg
  A ->
    [thm [] (hol.mk-eq (hol-num.mk-real-neg (hol-num.mk-real A))
                       (hol-num.mk-real [abs n nat [app [const rat-neg [fun rat rat]] [app A [var n nat]]]]))])

(define hol-num.ax-real-eq
  A B ->
    [thm [] (hol.mk-eq (hol-num.mk-real-eq (hol-num.mk-real A) (hol-num.mk-real B))
                       (hol-num.mk-cauchy-eq A B))])

\\ --- Complex Numbers (complex) as Pairs of real ---

(define hol-num.mk-c-tm -> [const mk-c [fun real [fun real complex]]])
(define hol-num.mk-c Re Im -> [app [app (hol-num.mk-c-tm) Re] Im])

(define hol-num.re-tm -> [const re [fun complex real]])
(define hol-num.im-tm -> [const im [fun complex real]])
(define hol-num.mk-re Z -> [app (hol-num.re-tm) Z])
(define hol-num.mk-im Z -> [app (hol-num.im-tm) Z])

(define hol-num.c-add-tm  -> [const c+ [fun complex [fun complex complex]]])
(define hol-num.c-neg-tm  -> [const c-neg [fun complex complex]])
(define hol-num.c-mul-tm  -> [const c* [fun complex [fun complex complex]]])
(define hol-num.c-conj-tm -> [const c-conj [fun complex complex]])
(define hol-num.c-eq-tm   -> [const c= [fun complex [fun complex bool]]])

(define hol-num.mk-c-add X Y -> [app [app (hol-num.c-add-tm) X] Y])
(define hol-num.mk-c-neg X   -> [app (hol-num.c-neg-tm) X])
(define hol-num.mk-c-mul X Y -> [app [app (hol-num.c-mul-tm) X] Y])
(define hol-num.mk-c-conj X  -> [app (hol-num.c-conj-tm) X])
(define hol-num.mk-c-eq X Y  -> [app [app (hol-num.c-eq-tm) X] Y])

(define hol-num.c-zero -> (hol-num.mk-c (hol-num.real-zero) (hol-num.real-zero)))
(define hol-num.c-one  -> (hol-num.mk-c (hol-num.real-one) (hol-num.real-zero)))
(define hol-num.c-i    -> (hol-num.mk-c (hol-num.real-zero) (hol-num.real-one)))

(define hol-num.ax-re-mk A B -> [thm [] (hol.mk-eq (hol-num.mk-re (hol-num.mk-c A B)) A)])
(define hol-num.ax-im-mk A B -> [thm [] (hol.mk-eq (hol-num.mk-im (hol-num.mk-c A B)) B)])

(define hol-num.ax-c-add
  A B C D ->
    [thm [] (hol.mk-eq (hol-num.mk-c-add (hol-num.mk-c A B) (hol-num.mk-c C D))
                       (hol-num.mk-c (hol-num.mk-real-add A C) (hol-num.mk-real-add B D)))])

(define hol-num.ax-c-mul
  A B C D ->
    [thm [] (hol.mk-eq (hol-num.mk-c-mul (hol-num.mk-c A B) (hol-num.mk-c C D))
                       (hol-num.mk-c (hol-num.mk-real-add (hol-num.mk-real-mul A C)
                                                          (hol-num.mk-real-neg (hol-num.mk-real-mul B D)))
                                     (hol-num.mk-real-add (hol-num.mk-real-mul A D)
                                                          (hol-num.mk-real-mul B C))))])

(define hol-num.ax-c-conj
  A B ->
    [thm [] (hol.mk-eq (hol-num.mk-c-conj (hol-num.mk-c A B))
                       (hol-num.mk-c A (hol-num.mk-real-neg B)))])

\\ --- Analysis Layer: Limits, Partial Sums, Dirichlet Series for zeta, RH ---

(define hol-num.c-tendsto-tm -> [const c-tendsto [fun [fun nat complex] [fun complex bool]]])
(define hol-num.mk-c-tendsto Seq Lim -> [app [app (hol-num.c-tendsto-tm) Seq] Lim])

(define hol-num.psum-tm -> [const partial-sum [fun [fun nat complex] [fun nat complex]]])
(define hol-num.mk-psum F N -> [app [app (hol-num.psum-tm) F] N])

(define hol-num.c-sums-tm -> [const c-sums [fun [fun nat complex] [fun complex bool]]])
(define hol-num.mk-c-sums F L -> [app [app (hol-num.c-sums-tm) F] L])

(define hol-num.c-summable-tm -> [const c-summable [fun [fun nat complex] bool]])
(define hol-num.mk-c-summable F -> [app (hol-num.c-summable-tm) F])

(define hol-num.c-tsum-tm -> [const c-tsum [fun [fun nat complex] complex]])
(define hol-num.mk-c-tsum F -> [app (hol-num.c-tsum-tm) F])

(define hol-num.c-pow-tm -> [const c-pow [fun complex [fun complex complex]]])
(define hol-num.c-div-tm -> [const c-div [fun complex [fun complex complex]]])
(define hol-num.nat-to-c-tm -> [const nat->c [fun nat complex]])

(define hol-num.mk-c-pow B E -> [app [app (hol-num.c-pow-tm) B] E])
(define hol-num.mk-c-div A B -> [app [app (hol-num.c-div-tm) A] B])
(define hol-num.mk-nat-to-c N -> [app (hol-num.nat-to-c-tm) N])

(define hol-num.zeta-tm -> [const zeta [fun complex complex]])
(define hol-num.mk-zeta S -> [app (hol-num.zeta-tm) S])

(define hol-num.zeta-term
  S N -> (hol-num.mk-c-div (hol-num.c-one)
                           (hol-num.mk-c-pow (hol-num.mk-nat-to-c (hol.mk-suc N)) S)))

(define hol-num.zeta-series
  S -> [abs n nat (hol-num.zeta-term S [var n nat])])

(define hol-num.ax-zeta-dirichlet
  S -> [thm [(hol-num.mk-real-lt (hol-num.real-one) (hol-num.mk-re S))]
            (hol.mk-eq (hol-num.mk-zeta S)
                       (hol-num.mk-c-tsum (hol-num.zeta-series S)))])

(define hol-num.is-nontrivial-zero-tm -> [const nontrivial-zero [fun complex bool]])
(define hol-num.mk-nontrivial-zero S -> [app (hol-num.is-nontrivial-zero-tm) S])

(define hol-num.rh-statement
  -> (let S (hol.mk-var s complex)
       [abs s complex
         (hol.mk-imp (hol-num.mk-nontrivial-zero S)
                     (hol-num.mk-real-eq (hol-num.mk-re S) (hol-num.half-real)))]))
