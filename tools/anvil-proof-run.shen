\\ Show in the HOL kernel that one piece of KLambda gives every answer that
\\ another gives, by running both side by side on unknown arguments.
\\ Nothing here need be trusted: the kernel checks each step.
\\ Load anvil-proof-replace.shen first.

\\ -------------------- strings --------------------
\\ A program mentions the same few strings many times, so each gets a constant,
\\ such as $shen.app. It is defined as the string it stands for.

(define anvil.pf.str-const
  S -> (let N (anvil.pf.str-name S)
            _ (if (anvil.pf.str-known? N)
                  ok
                  (do (put N anvil.pf.string S) (put N anvil.pf.def (hol.def N (hol.string-tm S)))))
         N))

(define anvil.pf.str-name
  S -> (let N (intern (cn "$" S)) (if (symbol? N) N (anvil.pf.text-name S))))

\\ The string is not a symbol, so number it.
(set anvil.pf.*texts* 0)
(define anvil.pf.text-name
  S -> (trap-error (get S anvil.pf.text)
         (/. E (put S anvil.pf.text (concat text. (set anvil.pf.*texts* (+ 1 (value anvil.pf.*texts*))))))))

(define anvil.pf.str-known?
  N -> (trap-error (string? (get N anvil.pf.string)) (/. E false)))

(define anvil.pf.str-tm
  S -> [const (anvil.pf.str-const S) string])

\\ Replace the strings in a term by their constants.
(define anvil.pf.name-strings
  S -> (anvil.pf.str-const S)  where (string? S)
  [X | Xs] -> [(anvil.pf.name-strings X) | (anvil.pf.name-strings Xs)]
  X -> X)

(define anvil.pf.list-of
  Ty [] -> (hol.const-at nil [[[tyvar 'a] Ty]])
  Ty [X | Xs] -> (hol.const-app cons [X (anvil.pf.list-of Ty Xs)]))

(define anvil.pf.str-list
  Ss -> (anvil.pf.list-of string (map (fn anvil.pf.str-tm) Ss)))

(define anvil.pf.use
  Name Terms Ths -> (anvil.pf.use-each Name (hol.specialise Terms (hol.thm Name)) Ths))

(define anvil.pf.use-each
  _ Th [] -> Th
  Name Th [A | As] ->
    (if (hol.alpha-eq? (hd (hol.dest-imp (hol.thm-concl Th))) (hol.thm-concl A))
        (anvil.pf.use-each Name (hol.r-mp Th A) As)
        (error "the rule ~A needs ~A, not ~A" Name (hol.show (hd (hol.dest-imp (hol.thm-concl Th))))
               (hol.show (hol.thm-concl A)))))

\\ -------------------- strings --------------------

(define anvil.pf.recall
  Key1 Key2 Make -> (trap-error (get Key1 Key2)
                                (/. E (put Key1 Key2 (thaw Make)))))

\\ -------------------- names for long code and data --------------------
\\ A long program is a list, and code made from it is as long. Every step of a
\\ proof goes over the terms it is about, so their parts get names: constants,
\\ such as $code.7, each defined as a term of at most a few dozen parts, which
\\ has the names of its own parts. The same part always gets the same name.
\\ Once the proof is done, the names are spelled out.

(set anvil.pf.*names* 0)
(set anvil.pf.*name-from* 30)

(define anvil.pf.named?
  N -> (trap-error (do (get N anvil.pf.part) true) (/. E false)))

\\ The constant for a part, which is made up of constants.
(define anvil.pf.name-of
  Prefix Tm -> (anvil.pf.recall Tm anvil.pf.name
                 (freeze (let N (concat Prefix (set anvil.pf.*names* (+ 1 (value anvil.pf.*names*))))
                              Th (hol.def N Tm)
                              _ (put N anvil.pf.part Th)
                           [const N (hol.const-type N)]))))

(define anvil.pf.opened
  [const N Ty] -> (if (anvil.pf.named? N) (hol.rhs (get N anvil.pf.part)) [const N Ty])
  Tm -> Tm)

\\ |- N = what it is the name of, or same.
(define anvil.pf.open-name
  [const N _] -> (if (anvil.pf.named? N) (get N anvil.pf.part) same)
  _ -> same)

\\ Open the arguments that are names, and those in a list of arguments.
(define anvil.pf.open-args
  [app F X] -> (hol.comb (anvil.pf.open-args F) (anvil.pf.open-arg X) F X)
  _ -> same)
(define anvil.pf.open-arg
  [app [app [const cons Ty] X] Xs] ->
    (hol.comb (hol.comb same (anvil.pf.open-name X) [const cons Ty] X) (anvil.pf.open-arg Xs)
              [app [const cons Ty] X] Xs)
  Tm -> (anvil.pf.open-name Tm))

\\ |- Tm = the same with every name spelled out, or same.
(define anvil.pf.spell-out
  [const N _] -> (if (anvil.pf.named? N)
                     (anvil.pf.recall N anvil.pf.full
                       (freeze (let Th (get N anvil.pf.part)
                                 (hol.then-conv Th (anvil.pf.spell-out (hol.rhs Th))))))
                     same)
  [app F X] -> (hol.comb (anvil.pf.spell-out F) (anvil.pf.spell-out X) F X)
  [abs N Ty B] -> (let Th (anvil.pf.spell-out B)
                    (if (= Th same) same (hol.r-abs [var N Ty] Th)))
  _ -> same)

(define anvil.pf.spell-out-thm
  Th -> (let Th1 (hol.foldl (fn anvil.pf.spell-out-hyp) Th (hol.thm-hyps Th))
             Eq (anvil.pf.spell-out (hol.thm-concl Th1))
          (if (= Eq same) Th1 (hol.r-eq-mp Eq Th1))))
(define anvil.pf.spell-out-hyp
  Th H -> (let Eq (anvil.pf.spell-out H)
            (if (= Eq same)
                Th
                (hol.r-mp (hol.r-disch H Th) (hol.r-eq-mp (hol.hol-sym Eq) (hol.r-assume (hol.rhs Eq)))))))

\\ The term for code written as lists with strings.
(define anvil.pf.exp-term
  S -> (anvil.pf.str-tm S)  where (string? S)
  [C | Args] -> (hol.foldl (/. F A [app F (anvil.pf.exp-term A)]) (anvil.pf.exp-term C) Args)
  true -> (hol.true-tm)
  false -> (hol.false-tm)
  C -> [const C (hol.const-type C)])

\\ The same with names for its long parts, as [Term Size].
(define anvil.pf.exp-short
  [C | Args] -> (hol.foldl (fn anvil.pf.exp-add) [(anvil.pf.exp-term C) 1] Args)
  X -> [(anvil.pf.exp-term X) 1])
(define anvil.pf.exp-add
  [F N] A -> (let Short (anvil.pf.exp-short A)
                  Long (> (hd (tl Short)) (value anvil.pf.*name-from*))
               [[app F (if Long (anvil.pf.name-of $code. (hd Short)) (hd Short))]
                (+ N (if Long 1 (hd (tl Short))))]))

\\ Name a long value made of constants, whose parts are named already.
(define anvil.pf.fold-value
  Tm -> (if (> (anvil.pf.value-size Tm) (value anvil.pf.*name-from*))
            (hol.hol-sym (anvil.pf.open-name (anvil.pf.name-of $data. Tm)))
            same))
(define anvil.pf.value-size
  [app F X] -> (+ (anvil.pf.value-size F) (anvil.pf.value-size X))
  _ -> 1)


(define anvil.pf.str-of
  [const N _] -> (get N anvil.pf.string))

\\ |- ~ (A = B) for two different string constants.
(define anvil.pf.differ
  [const A _] [const B _] ->
    (anvil.pf.recall A (concat B ..differs)
      (freeze (let Fm (hol.mk-eq [const A string] [const B string])
                   Fold (hol.r-mk-comb (hol.hol-ap-term (anvil.pf.hol-head-of-eq Fm) (get A anvil.pf.def)) (get B anvil.pf.def))
                (hol.r-eq-mp (hol.hol-sym (hol.hol-ap-term (hol.not-tm) Fold))
                             (anvil.pf.strings-differ (get A anvil.pf.string) (get B anvil.pf.string)))))))

(define anvil.pf.hol-head-of-eq
  [app [app Eq _] _] -> Eq)

(set anvil.pf.*s* [var s string])
(set anvil.pf.*t* [var t string])

(define anvil.pf.byte
  C Rest -> (hol.byte-tm 8 (string->n C) Rest))

(define anvil.pf.byte-key
  C -> (concat anvil.pf.byte (string->n C)))

(define anvil.pf.strings-differ
  "" "" -> (error "the strings are the same")
  "" (@s B Bs) -> (hol.not-sym (anvil.pf.strings-differ (@s B Bs) ""))
  (@s A As) "" -> (hol.r-inst [[(value anvil.pf.*s*) (hol.string-tm As)]]
                    (anvil.pf.recall (anvil.pf.byte-key A) end
                      (freeze (hol.prove-fm (hol.mk-not (hol.mk-eq (anvil.pf.byte A (value anvil.pf.*s*)) (hol.string-tm "")))
                                            [(hol.simp [])]))))
  (@s A As) (@s A Bs) ->
    (hol.r-mp (hol.r-inst [[(value anvil.pf.*s*) (hol.string-tm As)] [(value anvil.pf.*t*) (hol.string-tm Bs)]]
                (anvil.pf.recall (anvil.pf.byte-key A) same
                  (freeze (let S (value anvil.pf.*s*)
                               T (value anvil.pf.*t*)
                            (hol.prove-fm (hol.mk-imp (hol.mk-not (hol.mk-eq S T))
                                                      (hol.mk-not (hol.mk-eq (anvil.pf.byte A S) (anvil.pf.byte A T))))
                                          [(hol.simp [])])))))
              (anvil.pf.strings-differ As Bs))
  (@s A As) (@s B Bs) ->
    (hol.r-inst [[(value anvil.pf.*s*) (hol.string-tm As)] [(value anvil.pf.*t*) (hol.string-tm Bs)]]
      (anvil.pf.recall (anvil.pf.byte-key A) (anvil.pf.byte-key B)
        (freeze (hol.prove-fm (hol.mk-not (hol.mk-eq (anvil.pf.byte A (value anvil.pf.*s*)) (anvil.pf.byte B (value anvil.pf.*t*))))
                              [(hol.simp [])])))))

\\ Run a function in the model with an unknown argument, by derived rules.
\\ The code here need not be trusted: every step is a theorem of the kernel.
\\
\\ A computation is taken to one of
\\   [pair r s]                 a result and a state
\\   [go r s [lam v s1 ...]]    a primitive whose result r is not known, and
\\                              what follows it
\\   [choose v x y s]           a test whose outcome is not known
\\   [then [d env b s] f]       a call of the code b, and what follows it. d is
\\                              [below port full apps fns k] or [answer port full apps fns]
\\   [then m f]                 another step m whose result is not known: a call
\\                              of a function or value that is not known, or an
\\                              error handler

\\ -------------------- what is assumed of the primitives --------------------
\\ numeq says which numerals are equal. What a proof needs to know about
\\ particular numbers becomes an assumption of its theorem.
(hol.define same-num.eqs
  [[= [same-num numeq n [lnum m]] [numeq n m]]
   [= [same-num numeq n [lstr x]] false]
   [= [same-num numeq n [lbool x]] false]
   [= [same-num numeq n lnil] false]
   [= [same-num numeq n [lsym x]] false]])
(hol.define same-lit.eqs
  [[= [same-lit numeq [lnum n] l] [same-num numeq n l]]
   [= [same-lit numeq [lstr x] l] [= l [lstr x]]]
   [= [same-lit numeq [lbool x] l] [= l [lbool x]]]
   [= [same-lit numeq lnil l] [= l lnil]]
   [= [same-lit numeq [lsym x] l] [= l [lsym x]]]])

(hol.define list-prims
  (anvil.pf.name-strings [[= [list-prims port numeq]
      [and [! a b w [= [port "cons" [cons a [cons b nil]] w] [pair [ok [kcons a b]] w]]]
           [! a b w [= [port "hd" [cons [kcons a b] nil] w] [pair [ok a] w]]]
           [! a b w [= [port "tl" [cons [kcons a b] nil] w] [pair [ok b] w]]]
           [! a b w [= [port "cons?" [cons [kcons a b] nil] w] [pair [ok [atom [lbool true]]] w]]]
           [! l w [= [port "cons?" [cons [atom l] nil] w] [pair [ok [atom [lbool false]]] w]]]
           [! l m w [= [port "=" [cons [atom l] [cons [atom m] nil]] w]
                       [pair [ok [atom [lbool [same-lit numeq l m]]]] w]]]
           [! l a b w [= [port "=" [cons [atom l] [cons [kcons a b] nil]] w]
                         [pair [ok [atom [lbool false]]] w]]]
           [! l a b w [= [port "=" [cons [kcons a b] [cons [atom l] nil]] w]
                         [pair [ok [atom [lbool false]]] w]]]]]]))

\\ -------------------- rules for computations --------------------
(hol.define choose [[= [choose v x y s] [branch v [lam z x] [lam z y] s]]])
(hol.theorem branch-choose [! v f g s [= [branch v f g s] [choose v [f s] [g s] s]]]
  [(fn hol.induct) (hol.auto [choose]) (hol.cases-on a1) (hol.auto [])])
(hol.theorem choose-known
  [! b x y s [= [choose [atom [lbool b]] x y s] [if b x y]]]
  [(hol.simp [choose])])
(hol.theorem then-choose
  [! v x y s f [= [then [choose v x y s] f] [choose v [then x f] [then y f] s]]]
  [(fn hol.induct) (hol.auto [choose]) (hol.cases-on a1) (hol.auto [])])
(hol.theorem then-go
  [! r s f g [= [then [go r s f] g] [go r s [lam v s1 [then [f v s1] g]]]]]
  [(fn hol.induct) (hol.auto [])])
(hol.theorem then-pair
  [! r s f [= [then [pair r s] f] [go r s [lam v s1 [f v s1]]]]]
  [(hol.simp [])])
(hol.theorem then-then
  [! m f g [= [then [then m f] g] [then m [lam v s1 [then [f v s1] g]]]]]
  [(hol.intros [m f g]) (hol.cases-on m) (hol.simp [then-go])])
(hol.theorem go-end [! r s [= [go r s [lam v s1 [pair [ok v] s1]]] [pair r s]]]
  [(fn hol.induct) (hol.auto [])])

\\ -------------------- steps --------------------
\\ A conversion takes a term t and gives |- t = t', or the symbol same.

\\ Rules for computations go before the definitions they replace.
\\ [reads env env2 e]: code e finds the same values in both environments. Code
\\ that makes a closure keeps all of its environment.
(hol.define reads.eqs
  [[= [reads env env2 [quote l]] true]
   [= [reads env env2 [local x]] [= [lookup x env] [lookup x env2]]]
   [= [reads env env2 [prim p es]] [reads-all env env2 es]]
   [= [reads env env2 [call f es]] [reads-all env env2 es]]
   [= [reads env env2 [appl a b]] [and [reads env env2 a] [reads env env2 b]]]
   [= [reads env env2 [thaw a]] [reads env env2 a]]
   [= [reads env env2 [ifte a b d]] [and [reads env env2 a] [reads env env2 b] [reads env env2 d]]]
   [= [reads env env2 [bind x a b]] [and [reads env env2 a] [! v [reads [with x v env] [with x v env2] b]]]]
   [= [reads env env2 [lambda x b]] [= env env2]]
   [= [reads env env2 [freeze b]] [= env env2]]
   [= [reads env env2 [trap a h]] [and [reads env env2 a] [reads env env2 h]]]
   [= [reads env env2 [set g a]] [reads env env2 a]]
   [= [reads env env2 [global g]] true]
   [= [reads env env2 [match-fail f]] true]
   [= [reads-all env env2 no-exps] true]
   [= [reads-all env env2 [exps-cons e es]] [and [reads env env2 e] [reads-all env env2 es]]]])

(hol.theorem reads-more
  [==> [deepens d d2]
    [and [! e env env2 s [==> [reads env env2 e] [more [ev port full apps fns d e env s] [ev port full apps fns d2 e env2 s]]]]
         [! es env env2 s [==> [reads-all env env2 es] [more [evs port full apps fns d es env s] [evs port full apps fns d2 es env2 s]]]]]]
  [(hol.intros [de]) (fn hol.induct) (hol.auto [])
   (hol.chain [then-more catch-more perform-more open-frozen-more enter-more branch-more more-refl])])
(hol.theorem same-code
  [! port full apps fns k e env env2 s
    [==> [reads env env2 e]
         [more [ev port full apps fns [below port full apps fns k] e env s]
               [ev port full apps fns [answer port full apps fns] e env2 s]]]]
  [(hol.intros [port full apps fns k e env env2 s h])
   (hol.note d (hol.thm below-deepens-answer)) (hol.chain [reads-more])])

\\ With all their arguments, as runs have them.
(hol.theorem below-none [! port full apps fns env b s [= [below port full apps fns 0 env b s] [pair timeout s]]]
  [(hol.simp [])])
(hol.theorem below-some
  [! port full apps fns k env b s [= [below port full apps fns [suc k] env b s]
                                     [ev port full apps fns [below port full apps fns k] b env s]]]
  [(hol.simp [eval-ev])])

(define anvil.pf.run-rules
  Facts -> (hol.simpset (append (map (fn hol.thm)
                                     [branch-choose choose-known then-choose then-go then-pair
                                      then-then go-end below-none below-some reads.eqs])
                                Facts)))

\\ A step at the root. If there is none, open the names among the arguments.
(define anvil.pf.run-root
  SS Tm -> (let Th (anvil.pf.run-root-h SS Tm)
                Open (if (= Th same) (anvil.pf.open-args Tm) same)
                Th2 (if (= Open same) same (anvil.pf.run-root-h SS (hol.rhs Open)))
             (if (= Th2 same) Th (hol.then-conv Open Th2))))

(define anvil.pf.run-root-h
  SS Tm -> (let Th (anvil.pf.run-known Tm) (if (= Th same) (hol.simp-root SS Tm) Th)))

(define anvil.pf.run-known
  [app [app [const = _] [const A string]] [const B string]] ->
    (hol.eqf-intro (anvil.pf.differ [const A string] [const B string]))
    where (and (not (= A B)) (anvil.pf.str-known? A) (anvil.pf.str-known? B))
  [app [app [var numeq _] [const A _]] [const B _]] ->
    (anvil.pf.run-same-number (anvil.pf.run-number A) (anvil.pf.run-number B) [const A string] [const B string])
    where (and (anvil.pf.run-numeral? A) (anvil.pf.run-numeral? B))
  [app [app [app [var port _] [const P _]] Vs] W] ->
    (anvil.pf.run-arithmetic (get P anvil.pf.string) (anvil.pf.run-two-numbers Vs) P Vs W)
    where (not (empty? (anvil.pf.run-two-numbers Vs)))
  [app [app [app [app [app [app [app [const answer T] Port] Full] Apps] Fns] Env] B] S] ->
    (anvil.pf.list-answer [app [app [app [app [app [app [app [const answer T] Port] Full] Apps] Fns] Env] B] S])
  _ -> same)

\\ --- Numbers ---
\\ Facts about particular numbers are worked out here and assumed, so they show
\\ among the hypotheses of the theorem. Only integers in their usual form count.
(define anvil.pf.run-numeral?
  N -> (and (anvil.pf.str-known? N)
            (trap-error (= (str (anvil.pf.run-number N)) (get N anvil.pf.string)) (/. E false))))

(define anvil.pf.run-number
  N -> (let X (hd (read-from-string (get N anvil.pf.string)))
         (if (integer? X) X (error "not an integer"))))

(define anvil.pf.run-same-number
  X X A B -> (hol.hol-eqt-intro (hol.r-assume (hol.fm [[: numeq [string -> string -> bool]] A B])))
  X Y A B -> (hol.eqf-intro (hol.r-assume (hol.fm [~ [[: numeq [string -> string -> bool]] A B]]))))

(define anvil.pf.run-two-numbers
  [app [app _ [app [const atom _] [app [const lnum _] [const A _]]]]
       [app [app _ [app [const atom _] [app [const lnum _] [const B _]]]] [const nil _]]] ->
    [(anvil.pf.run-number A) (anvil.pf.run-number B)]
    where (and (anvil.pf.run-numeral? A) (anvil.pf.run-numeral? B))
  _ -> [])

(define anvil.pf.run-arithmetic
  Op [X Y] P Vs W ->
    (let R (anvil.pf.run-compute Op X Y)
      (if (= R none)
          same
          (let Lit (if (boolean? R) [lbool R] [lnum (anvil.pf.str-tm (str R))])
               Port [var port (anvil.pf.run-port-type)]
               Fact (hol.fm [! w [= [Port [const P string] Vs w] [pair [ok [atom Lit]] w]]])
            (hol.forall-elim W (hol.r-assume Fact))))))

(define anvil.pf.run-port-type
  -> [fun string [fun [list val] [fun [tyvar 'a] [prod [res val] [tyvar 'a]]]]])

\\ A sum that overflows is left for the program to do, as in the specialiser.
(define anvil.pf.run-compute
  Op X Y -> (trap-error (anvil.pf.run-compute-h Op X Y) (/. E none)))
(define anvil.pf.run-compute-h
  "+" X Y -> (+ X Y)
  "-" X Y -> (- X Y)
  "*" X Y -> (* X Y)
  "<" X Y -> (< X Y)
  ">" X Y -> (> X Y)
  "<=" X Y -> (<= X Y)
  ">=" X Y -> (>= X Y)
  _ _ _ -> none)

\\ --- Full simplification, for values, states and environments ---
(define anvil.pf.run-full
  _ Tm -> (anvil.pf.fold-value Tm)  where (anvil.pf.literal? Tm)
  _ Tm -> same  where (anvil.pf.plain? Tm)
  SS Tm -> (let Th1 (anvil.pf.run-parts SS Tm)
                Tm1 (hol.after Th1 Tm)
                Th2 (anvil.pf.run-root SS Tm1)
             (if (= Th2 same)
                 Th1
                 (hol.then-conv (hol.then-conv Th1 Th2) (anvil.pf.run-full SS (hol.rhs Th2))))))

\\ Lists of literals need no simplifying. A specialised program is one.
(define anvil.pf.literal?
  [app [app [const kcons _] A] B] -> (and (anvil.pf.literal? A) (anvil.pf.literal? B))
  [app [const atom _] [const _ _]] -> true
  [app [const atom _] [app [const _ _] [const _ _]]] -> true
  [const N _] -> (anvil.pf.named? N)
  _ -> false)

\\ Nothing to do in a term of constructors, variables and names. A list of
\\ literals may need a name.
(define anvil.pf.plain?
  [app [app [const kcons _] A] B] ->
    (and (anvil.pf.plain? A) (and (anvil.pf.plain? B) (not (and (anvil.pf.literal? A) (anvil.pf.literal? B)))))
  [app F X] -> (and (anvil.pf.plain? X) (anvil.pf.plain-head? F))
  [var _ _] -> true
  Tm -> (anvil.pf.plain-head? Tm))
(define anvil.pf.plain-head?
  [app F X] -> (and (anvil.pf.plain? X) (anvil.pf.plain-head? F))
  [const N _] -> (or (element? N [with empty-env atom lnil lnum lstr lbool lsym ok err cons nil kcons pair some none
                                  clo frz exn opaque hol-true hol-false])
                     (or (anvil.pf.str-known? N) (anvil.pf.named? N)))
  _ -> false)

(define anvil.pf.run-parts
  SS [app F X] -> (hol.comb (anvil.pf.run-full SS F) (anvil.pf.run-full SS X) F X)
  SS [abs N Ty B] -> (hol.simp-abs SS N Ty B (fn anvil.pf.run-full))
  _ _ -> same)

\\ --- Running ---
\\ Steps are taken outside first, and an argument is looked at only when it
\\ decides what happens next. So code that is not reached is left alone.
(define anvil.pf.run-steps
  _ Tm -> same  where (and (value anvil.pf.*pause*) (anvil.pf.pause? Tm))
  SS Tm -> (let Before0 (if (element? (hol.head-name Tm) [ev evs]) (anvil.pf.quick-go SS Tm) same)
                Before (if (= Before0 same) (anvil.pf.run-look SS Tm (anvil.pf.run-first (hol.head Tm))) Before0)
                Th (if (= Before same) (anvil.pf.run-root SS Tm) Before)
                Th2 (if (= Th same) (anvil.pf.run-look SS Tm (anvil.pf.run-needs (hol.head Tm))) Th)
             (if (= Th2 same) same (hol.then-conv Th2 (anvil.pf.run-steps SS (hol.rhs Th2))))))

\\ While this is true, running stops before each piece of code that needs more
\\ than one step.
(set anvil.pf.*pause* false)

(define anvil.pf.pause?
  [app [app [app [app [const ev _] _] _] _] _] -> false
  [app [app [app Ev E] _] _] ->
    (and (= (hol.head-name Ev) ev) (= (length (hol.args Ev)) 5)
         (element? (hol.head-name (anvil.pf.opened E)) [prim call appl thaw ifte bind trap set]))
  _ -> false)

(define anvil.pf.run-to-code
  SS Tm -> (let _ (set anvil.pf.*pause* true)
                Th (anvil.pf.run-steps SS Tm)
                _ (set anvil.pf.*pause* false)
             Th))

\\ A step can copy these, so they are simplified before it.
(define anvil.pf.run-first
  [const below _] -> [[6 full] [7 steps] [8 full]]
  [const answer _] -> [[5 full] [6 steps] [7 full]]
  [const go _] -> [[1 full] [2 full]]
  [const rescue _] -> [[1 full] [2 full]]
  _ -> [])

(define anvil.pf.run-needs
  [abs _ _ _] -> [[0 steps]]
  [const ev _] -> [[6 full]]
  [const then _] -> [[1 steps]]
  [const catch _] -> [[1 steps]]
  [const choose _] -> [[1 full] [4 full]]
  [const cond _] -> [[1 full]]
  [const enter _] -> [[2 full] [3 full] [4 full]]
  [const perform _] -> [[2 full] [3 full]]
  [const open-frozen _] -> [[2 full] [3 full]]
  _ -> [])

(define anvil.pf.run-conv
  full -> (fn anvil.pf.run-full)
  steps -> (fn anvil.pf.run-steps))

\\ Convert the first listed argument that changes.
(define anvil.pf.run-look
  _ _ [] -> same
  SS Tm [[I Conv] | Rest] ->
    (let Th (anvil.pf.run-at-arg SS Tm I (length (hol.args Tm)) (anvil.pf.run-conv Conv))
      (if (= Th same) (anvil.pf.run-look SS Tm Rest) Th)))

(define anvil.pf.run-at-arg
  SS [app F X] 0 1 Conv -> same
  SS [app F X] 0 N Conv -> (hol.comb (Conv SS F) same F X)
  SS [app F X] N N Conv -> (hol.comb same (Conv SS X) F X)
  SS [app F X] I N Conv -> (hol.comb (anvil.pf.run-at-arg SS F I (- N 1) Conv) same F X)  where (< I N)
  _ _ _ _ _ -> same)

\\ -------------------- rules --------------------
(hol.theorem more-go
  [! r s f g [==> [! v s1 [more [f v s1] [g v s1]]] [more [go r s f] [go r s g]]]]
  [(hol.intros [r s f g h]) (hol.chain [go-more more-refl])])
(hol.theorem more-choose
  [! v s x y x2 y2 [==> [more x x2] [more y y2] [more [choose v x y s] [choose v x2 y2 s]]]]
  [(hol.simp [choose]) (hol.chain [branch-more])])
(hol.theorem choose-then-more
  [! v s x y f x2 y2 g
    [==> [more x x2] [more y y2] [! v s [more [f v s] [g v s]]]
         [more [choose v [then x f] [then y f] s] [choose v [then x2 g] [then y2 g] s]]]]
  [(hol.intros [v s x y f x2 y2 g h1 h2 h3]) (hol.chain [more-choose then-more])])
(hol.theorem then-ret [! m [= m [then m [lam v s1 [pair [ok v] s1]]]]]
  [(hol.intros [m]) (hol.cases-on m) (hol.simp []) (hol.cases-on x) (hol.simp [])])
(hol.theorem ret-go [! r s [= [pair r s] [go r s [lam v s1 [pair [ok v] s1]]]]]
  [(hol.intros [r s]) (hol.cases-on r) (hol.simp [])])

(hol.theorem below-step
  [! port full apps fns k env b s [more [below port full apps fns k env b s]
                                   [ev port full apps fns [below port full apps fns k] b env s]]]
  [(hol.intros [port full apps fns]) (fn hol.induct)
   [cases
     [(hol.simp []) (hol.chain [more-timeout])]
     [(hol.intros [k ih env b s]) (hol.drop ih)
      (hol.use-theorem d below-deepens [k [suc 0]]) (hol.simp-at d [add-suc add-0])
      (hol.simp [eval-ev]) (hol.chain [ev-more])]]])
(hol.theorem unfold-first
  [! port full apps fns k env b s f y
    [==> [more [then [ev port full apps fns [below port full apps fns k] b env s] f] y]
         [more [then [below port full apps fns k env b s] f] y]]]
  [(hol.intros [port full apps fns k env b s f y h])
   (hol.have a [more [then [below port full apps fns k env b s] f]
                     [then [ev port full apps fns [below port full apps fns k] b env s] f]]
     [(hol.chain [then-more below-step more-refl])])
   (hol.chain [more-trans])])
(hol.theorem unfold-second
  [! port full apps fns env b s f y
    [==> [more y [then [ev port full apps fns [answer port full apps fns] b env s] f]]
         [more y [then [answer port full apps fns env b s] f]]]]
  [(hol.intros [port full apps fns env b s f y h])
   (hol.have a [more [then [ev port full apps fns [answer port full apps fns] b env s] f]
                     [then [answer port full apps fns env b s] f]]
     [(hol.chain [then-more answer-step more-refl])])
   (hol.chain [more-trans])])
(hol.theorem same-call
  [! port full apps fns k env b s [more [below port full apps fns k env b s] [answer port full apps fns env b s]]]
  [(hol.chain [answer-below])])

\\ Calls of functions and values that are not known.
(hol.theorem same-enter
  [! port full apps fns k g vs s
    [more [enter [below port full apps fns k] g vs s] [enter [answer port full apps fns] g vs s]]]
  [(hol.chain [enter-more below-deepens-answer])])
(hol.theorem same-perform
  [! port full apps fns k a s
    [more [perform [below port full apps fns k] a s] [perform [answer port full apps fns] a s]]]
  [(hol.chain [perform-more below-deepens-answer])])
(hol.theorem same-open
  [! port full apps fns k f s
    [more [open-frozen [below port full apps fns k] f s] [open-frozen [answer port full apps fns] f s]]]
  [(hol.chain [open-frozen-more below-deepens-answer])])
(hol.theorem more-rescue
  [! r s f g [==> [! v s1 [more [f v s1] [g v s1]]] [more [rescue r s f] [rescue r s g]]]]
  [(hol.intros [r s f g h]) (hol.chain [rescue-more more-refl])])

(hol.theorem first-call
  [! port full apps fns env b s y [more [below port full apps fns 0 env b s] y]]
  [(hol.simp []) (hol.chain [more-timeout])])
(hol.theorem next-call
  [! port full apps fns k env b s y
    [==> [more [ev port full apps fns [below port full apps fns k] b env s] y]
         [more [below port full apps fns [suc k] env b s] y]]]
  [(hol.simp [eval-ev])])
(hol.theorem open-answer
  [! port full apps fns x env b s
    [==> [more x [ev port full apps fns [answer port full apps fns] b env s]]
         [more x [answer port full apps fns env b s]]]]
  [(hol.intros [port full apps fns x env b s h]) (hol.chain [more-trans answer-step])])
(hol.theorem by-calls
  [! p [==> [p 0] [! k [==> [p k] [p [suc k]]]] [! k [p k]]]]
  [(hol.intros [p z st]) (fn hol.induct) (hol.chain [])])

\\ -------------------- code whose result is known --------------------
\\ A run of an original spends most of its steps on tests and parts of known
\\ data, such as (= add-const (hd (hd Program))). These rules do each in one step.
(hol.theorem quick-quote
  [! port full apps fns d l env s [= [ev port full apps fns d [quote l] env s] [pair [ok [atom l]] s]]]
  [(hol.simp [])])
(hol.theorem quick-local
  [! port full apps fns d x env s v
    [==> [= [lookup x env] [some v]] [= [ev port full apps fns d [local x] env s] [pair [ok v] s]]]]
  [(hol.intros [port full apps fns d x env s v h]) (hol.simp [])])
(hol.theorem quick-prim
  [! port full apps fns d p a env s v r
    [==> [= [ev port full apps fns d a env s] [pair [ok v] s]]
         [! w [= [port p [cons v nil] w] [pair [ok r] w]]]
         [= [ev port full apps fns d [prim p [exps-cons a no-exps]] env s] [pair [ok r] s]]]]
  [(hol.intros [port full apps fns d p a env s v r h1 h2]) (hol.simp [])])
(hol.theorem quick-prim-2
  [! port full apps fns d p a b env s v u r
    [==> [= [ev port full apps fns d a env s] [pair [ok v] s]]
         [= [ev port full apps fns d b env s] [pair [ok u] s]]
         [! w [= [port p [cons v [cons u nil]] w] [pair [ok r] w]]]
         [= [ev port full apps fns d [prim p [exps-cons a [exps-cons b no-exps]]] env s] [pair [ok r] s]]]]
  [(hol.intros [port full apps fns d p a b env s v u r h1 h2 h3]) (hol.simp [])])
(hol.theorem quick-if-true
  [! port full apps fns d a b c env s
    [==> [= [ev port full apps fns d a env s] [pair [ok [atom [lbool true]]] s]]
         [= [ev port full apps fns d [ifte a b c] env s] [ev port full apps fns d b env s]]]]
  [(hol.intros [port full apps fns d a b c env s h]) (hol.simp [])])
(hol.theorem quick-if-false
  [! port full apps fns d a b c env s
    [==> [= [ev port full apps fns d a env s] [pair [ok [atom [lbool false]]] s]]
         [= [ev port full apps fns d [ifte a b c] env s] [ev port full apps fns d c env s]]]]
  [(hol.intros [port full apps fns d a b c env s h]) (hol.simp [])])
(hol.theorem quick-bind
  [! port full apps fns d x a b env s v
    [==> [= [ev port full apps fns d a env s] [pair [ok v] s]]
         [= [ev port full apps fns d [bind x a b] env s] [ev port full apps fns d b [with x v env] s]]]]
  [(hol.intros [port full apps fns d x a b env s v h]) (hol.simp [])])
(hol.theorem quick-lambda
  [! port full apps fns d x b env s [= [ev port full apps fns d [lambda x b] env s] [pair [ok [clo env x b]] s]]]
  [(hol.simp [])])
(hol.theorem quick-freeze
  [! port full apps fns d b env s [= [ev port full apps fns d [freeze b] env s] [pair [ok [frz env b]] s]]]
  [(hol.simp [])])
\\ A primitive whose result is not known, on values that are, and the arguments
\\ of a call.
(hol.theorem known-args
  [! port full apps fns d p es env s vs
    [==> [= [evs port full apps fns d es env s] [pair [ok vs] s]]
         [= [ev port full apps fns d [prim p es] env s]
            [pair [fst [port p vs [snd s]]] [pair [fst s] [snd [port p vs [snd s]]]]]]]]
  [(hol.intros [port full apps fns d p es env s vs h]) (hol.simp [])])
(hol.theorem known-call
  [! port full apps fns d f es env s vs
    [==> [= [evs port full apps fns d es env s] [pair [ok vs] s]]
         [= [ev port full apps fns d [call f es] env s] [enter d [fns f] vs s]]]]
  [(hol.intros [port full apps fns d f es env s vs h]) (hol.simp [])])
(hol.theorem evs-none
  [! port full apps fns d env s [= [evs port full apps fns d no-exps env s] [pair [ok nil] s]]]
  [(hol.simp [])])
(hol.theorem evs-one
  [! port full apps fns d e es env s v vs
    [==> [= [ev port full apps fns d e env s] [pair [ok v] s]]
         [= [evs port full apps fns d es env s] [pair [ok vs] s]]
         [= [evs port full apps fns d [exps-cons e es] env s] [pair [ok [cons v vs]] s]]]]
  [(hol.intros [port full apps fns d e es env s v vs h1 h2]) (hol.simp [])])
(hol.theorem evs-first
  [! port full apps fns d e es env s v
    [==> [= [ev port full apps fns d e env s] [pair [ok v] s]]
         [= [evs port full apps fns d [exps-cons e es] env s]
            [then [evs port full apps fns d es env s] [lam vs s2 [pair [ok [cons v vs]] s2]]]]]]
  [(hol.intros [port full apps fns d e es env s v h]) (hol.simp [])])
(hol.theorem lookup-here [! x v env [= [lookup x [with x v env]] [some v]]] [(hol.simp [])])
(hol.theorem lookup-there
  [! x y v env r [==> [= [= x y] false] [= [lookup x env] r] [= [lookup x [with y v env]] r]]]
  [(hol.intros [x y v env r h1 h2]) (hol.simp [])])

\\ A rule with its variables free and its premises as assumptions, so that a use
\\ takes one substitution and two steps for each premise: [Vars Theorem].
(define anvil.pf.quick-rule
  Name -> (let Th (hol.spec-all (hol.thm Name))
            [(anvil.pf.bound-vars (hol.thm-concl (hol.thm Name))) (anvil.pf.undisch Th (hol.thm-concl Th))]))
(define anvil.pf.undisch
  Th [app [app [const ==> _] A] B] -> (anvil.pf.undisch (hol.r-mp Th (hol.r-assume A)) B)
  Th _ -> Th)
(define anvil.pf.bound-vars
  [app [const ! _] [abs N Ty B]] -> [[var N Ty] | (anvil.pf.bound-vars B)]
  _ -> [])

(define anvil.pf.quick-use
  [Vs Th] Tms Ths -> (hol.foldl (/. T A (hol.cut A T)) (hol.r-inst (anvil.pf.quick-sub Vs Tms) Th) Ths))
(define anvil.pf.quick-sub
  [] [] -> []
  [V | Vs] [V | Ts] -> (anvil.pf.quick-sub Vs Ts)
  [V | Vs] [T | Ts] -> [[V T] | (anvil.pf.quick-sub Vs Ts)])

(set anvil.pf.*quick* (map (/. N [N (anvil.pf.quick-rule N)])
  [quick-quote quick-local quick-prim quick-prim-2 quick-if-true quick-if-false quick-bind quick-lambda quick-freeze
   known-args known-call evs-none evs-one evs-first lookup-here lookup-there]))
(define anvil.pf.quick-by
  Name Tms Ths -> (anvil.pf.quick-use (hd (tl (assoc Name (value anvil.pf.*quick*)))) Tms Ths))

\\ Take a run of code as far as it goes with known results: |- M = M2, or same.
(define anvil.pf.quick
  SS M -> (let Th (anvil.pf.quick-step SS M (hol.args M))
            (if (= Th same) same (hol.then-conv Th (anvil.pf.quick SS (hol.rhs Th))))))

(define anvil.pf.quick-step
  SS M [Port Full Apps Fns D E Env St] ->
    (let Open (anvil.pf.open-name E)
      (if (= Open same)
          (anvil.pf.quick-code SS [Port Full Apps Fns D] Env St (hol.head-name E) (hol.args E))
          (anvil.pf.quick-open Open M)))
  _ _ _ -> same)

(define anvil.pf.quick-open
  Open [app [app [app Ev E] Env] St] ->
    (hol.comb (hol.comb (hol.comb same Open Ev E) same [app Ev E] Env) same [app [app Ev E] Env] St))

(define anvil.pf.quick-code
  _ Sys Env St quote [L] -> (anvil.pf.quick-by quick-quote (append Sys [L Env St]) [])
  _ Sys Env St local [X] ->
    (let Th (anvil.pf.quick-lookup X Env)
      (if (= Th none) same (anvil.pf.quick-by quick-local (append Sys [X Env St (hd (hol.args (hol.rhs Th)))]) [Th])))
  SS Sys Env St prim [P Es] -> (anvil.pf.quick-prim SS Sys Env St P (anvil.pf.exps-list Es))
  SS Sys Env St ifte [A B C] ->
    (let Th (anvil.pf.quick-value SS Sys A Env St)
         V (if (= Th none) none (anvil.pf.value-in Th))
      (cases (= V [app [const atom [fun lit val]] [app [const lbool [fun bool lit]] (hol.true-tm)]])
             (anvil.pf.quick-by quick-if-true (append Sys [A B C Env St]) [Th])
             (= V [app [const atom [fun lit val]] [app [const lbool [fun bool lit]] (hol.false-tm)]])
             (anvil.pf.quick-by quick-if-false (append Sys [A B C Env St]) [Th])
             true same))
  SS Sys Env St bind [X A B] ->
    (let Th (anvil.pf.quick-value SS Sys A Env St)
      (if (= Th none) same (anvil.pf.quick-by quick-bind (append Sys [X A B Env St (anvil.pf.value-in Th)]) [Th])))
  _ Sys Env St lambda [X B] -> (anvil.pf.quick-by quick-lambda (append Sys [X B Env St]) [])
  _ Sys Env St freeze [B] -> (anvil.pf.quick-by quick-freeze (append Sys [B Env St]) [])
  _ _ _ _ _ _ -> same)

\\ |- ev ... E Env St = pair (ok v) St, or none.
(define anvil.pf.quick-value
  SS Sys E Env St -> (let M (hol.foldl (/. F A [app F A]) (anvil.pf.ev-const) (append Sys [E Env St]))
                          Th (anvil.pf.quick SS M)
                       (if (= Th same) none (anvil.pf.quick-ok Th (hol.rhs Th)))))
(define anvil.pf.quick-ok
  Th [app [app [const pair _] [app [const ok _] _]] _] -> Th
  _ _ -> none)
(define anvil.pf.value-in
  Th -> (hd (hol.args (hd (hol.args (hol.rhs Th))))))

(define anvil.pf.ev-const
  -> (hol.head (hol.lhs (hd (tl (hd (tl (assoc quick-quote (value anvil.pf.*quick*)))))))))

(define anvil.pf.exps-list
  [app [app [const exps-cons _] E] Es] -> [E | (anvil.pf.exps-list Es)]
  [const no-exps _] -> []
  _ -> none)

(define anvil.pf.quick-prim
  SS Sys Env St P [A] ->
    (let ThA (anvil.pf.quick-value SS Sys A Env St)
         V (if (= ThA none) none (anvil.pf.value-in ThA))
         ThP (if (= V none) none (anvil.pf.quick-port SS (hd Sys) P [V]))
      (if (= ThP none)
          same
          (anvil.pf.quick-by quick-prim (append Sys [P A Env St V (anvil.pf.port-value ThP)]) [ThA ThP])))
  SS Sys Env St P [A B] ->
    (let ThA (anvil.pf.quick-value SS Sys A Env St)
         ThB (if (= ThA none) none (anvil.pf.quick-value SS Sys B Env St))
         V (if (= ThB none) none (anvil.pf.value-in ThA))
         U (if (= ThB none) none (anvil.pf.value-in ThB))
         ThP (if (= ThB none) none (anvil.pf.quick-port SS (hd Sys) P [V U]))
      (if (= ThP none)
          same
          (anvil.pf.quick-by quick-prim-2 (append Sys [P A B Env St V U (anvil.pf.port-value ThP)]) [ThA ThB ThP])))
  _ _ _ _ _ _ -> same)

\\ |- evs ... Es Env St = pair (ok vs) St, or none.
(define anvil.pf.quick-values
  SS Sys Es Env St ->
    (let Open (anvil.pf.open-name Es)
      (if (= Open same)
          (anvil.pf.quick-values-h SS Sys Es Env St)
          (let Th (anvil.pf.quick-values-h SS Sys (hol.rhs Open) Env St)
            (if (= Th none)
                none
                (hol.then-conv
                  (anvil.pf.quick-open Open
                    (hol.foldl (/. F A [app F A]) (anvil.pf.evs-const) (append Sys [Es Env St])))
                  Th))))))
(define anvil.pf.quick-values-h
  _ Sys [const no-exps _] Env St -> (anvil.pf.quick-by evs-none (append Sys [Env St]) [])
  SS Sys [app [app [const exps-cons _] E] Es] Env St ->
    (let Th (anvil.pf.quick-value SS Sys E Env St)
         Th2 (if (= Th none) none (anvil.pf.quick-values SS Sys Es Env St))
      (if (= Th2 none)
          none
          (anvil.pf.quick-by evs-one (append Sys [E Es Env St (anvil.pf.value-in Th) (anvil.pf.value-in Th2)]) [Th Th2])))
  _ _ _ _ _ -> none)
(define anvil.pf.evs-const
  -> (hol.head (hol.lhs (hd (tl (hd (tl (assoc evs-none (value anvil.pf.*quick*)))))))))

\\ One step of a run that stands at code: a primitive or a call on values that
\\ are known, or the first of some arguments if it is. Or same.
(define anvil.pf.quick-go
  SS [app [app [const then Ty] M] F] ->
    (let Th (anvil.pf.quick-go SS M) (if (= Th same) same (anvil.pf.match-in Th [app [app [const then Ty] M] F])))
  SS M -> (anvil.pf.quick-go-h SS (hol.head-name M) (hol.args M)))
(define anvil.pf.quick-go-h
  SS ev [Port Full Apps Fns D E Env St] ->
    (let Kind (hol.head-name E)
         PE (if (element? Kind [prim call]) (hol.args E) [])
         Sys [Port Full Apps Fns D]
         Th (if (= PE []) none (anvil.pf.quick-values SS Sys (hd (tl PE)) Env St))
      (if (= Th none)
          same
          (anvil.pf.quick-by (if (= Kind prim) known-args known-call)
                             (append Sys [(hd PE) (hd (tl PE)) Env St (anvil.pf.value-in Th)]) [Th])))
  SS evs [Port Full Apps Fns D [app [app [const exps-cons _] E] Es] Env St] ->
    (let Sys [Port Full Apps Fns D]
         Th (anvil.pf.quick-value SS Sys E Env St)
      (if (= Th none) same (anvil.pf.quick-by evs-first (append Sys [E Es Env St (anvil.pf.value-in Th)]) [Th])))
  _ _ _ -> same)

\\ |- ! w. port P Vs w = pair (ok r) w, or none. Each is worked out once.
(define anvil.pf.quick-port
  SS Port P Vs ->
    (let Tm (hol.const-app pair [P (anvil.pf.list-of val Vs)])
      (anvil.pf.recall Tm (value anvil.pf.*quick-ports*)
        (freeze (let Run [app [app [app Port P] (anvil.pf.list-of val Vs)] (anvil.pf.quick-state)]
                     Th (anvil.pf.run-full SS Run)
                     R (if (= Th same) none (anvil.pf.quick-ok Th (hol.rhs Th)))
                  (if (= R none) none
                  (if (= (hd (tl (hol.args (hol.rhs Th)))) (anvil.pf.quick-state)) (hol.forall-intro (anvil.pf.quick-state) Th) none)))))))
(define anvil.pf.port-value
  Th -> (let Eq (hd (tl (tl (tl (hd (tl (tl (hol.thm-concl Th))))))))
          (hd (hol.args (hd (hol.args (hd (tl (hol.args Eq)))))))))
(set anvil.pf.*quick-ports* none)
(define anvil.pf.quick-state -> [var w [tyvar 'a]])

(define anvil.pf.quick-lookup
  X [app [app [app [const with _] X] V] Env] -> (anvil.pf.quick-by lookup-here [X V Env] [])
  X [app [app [app [const with _] Y] V] Env] ->
    (let Th (anvil.pf.quick-lookup X Env)
      (if (= Th none)
          none
          (anvil.pf.quick-by lookup-there [X Y V Env (hol.rhs Th)] [(hol.eqf-intro (anvil.pf.differ X Y)) Th])))
    where (and (anvil.pf.str-known? (hd (tl X))) (anvil.pf.str-known? (hd (tl Y))))
  _ _ -> none)

\\ -------------------- variables that are not read again --------------------
\\ Code made from a long program has a variable for each instruction, and reads
\\ few of them later. Dropping the rest keeps the environment short.
(hol.theorem then-same
  [! m m2 f f2 [==> [= m m2] [! v s [= [f v s] [f2 v s]]] [= [then m f] [then m2 f2]]]]
  [(hol.intros [m m2 f f2 h0 h]) (hol.have e [= f f2] [(hol.ext v) (hol.ext s) (hol.chain [])]) (hol.simp [])])
(hol.theorem catch-same
  [! m m2 f f2 [==> [= m m2] [! v s [= [f v s] [f2 v s]]] [= [catch m f] [catch m2 f2]]]]
  [(hol.intros [m m2 f f2 h0 h]) (hol.have e [= f f2] [(hol.ext v) (hol.ext s) (hol.chain [])]) (hol.simp [])])
(hol.theorem branch-same
  [! v f g f2 g2 s [==> [= [f s] [f2 s]] [= [g s] [g2 s]] [= [branch v f g s] [branch v f2 g2 s]]]]
  [(fn hol.induct) (hol.auto []) (hol.cases-on a1) (hol.auto [])])
(hol.theorem itself [! x [= x x]] [(hol.simp [])])
(hol.theorem ev-reads
  [and [! e env env2 s [==> [reads env env2 e] [= [ev port full apps fns d e env s] [ev port full apps fns d e env2 s]]]]
       [! es env env2 s [==> [reads-all env env2 es] [= [evs port full apps fns d es env s] [evs port full apps fns d es env2 s]]]]]
  [(fn hol.induct) (hol.auto []) (hol.chain [then-same catch-same branch-same itself])])
(hol.theorem trim
  [! port full apps fns d e env s env2
    [==> [reads env env2 e] [= [ev port full apps fns d e env s] [ev port full apps fns d e env2 s]]]]
  [(hol.intros [port full apps fns d e env s env2 h]) (hol.chain [ev-reads])])
(hol.theorem reads-quote [! env env2 l [reads env env2 [quote l]]] [(hol.simp [])])
(hol.theorem reads-global [! env env2 g [reads env env2 [global g]]] [(hol.simp [])])
(hol.theorem reads-match-fail [! env env2 f [reads env env2 [match-fail f]]] [(hol.simp [])])
(hol.theorem reads-local
  [! env env2 x [==> [= [lookup x env] [lookup x env2]] [reads env env2 [local x]]]] [(hol.auto [])])
(hol.theorem reads-prim [! env env2 p es [==> [reads-all env env2 es] [reads env env2 [prim p es]]]] [(hol.auto [])])
(hol.theorem reads-call [! env env2 f es [==> [reads-all env env2 es] [reads env env2 [call f es]]]] [(hol.auto [])])
(hol.theorem reads-thaw [! env env2 a [==> [reads env env2 a] [reads env env2 [thaw a]]]] [(hol.auto [])])
(hol.theorem reads-set [! env env2 g a [==> [reads env env2 a] [reads env env2 [set g a]]]] [(hol.auto [])])
(hol.theorem reads-appl
  [! env env2 a b [==> [reads env env2 a] [reads env env2 b] [reads env env2 [appl a b]]]] [(hol.auto [])])
(hol.theorem reads-trap
  [! env env2 a b [==> [reads env env2 a] [reads env env2 b] [reads env env2 [trap a b]]]] [(hol.auto [])])
(hol.theorem reads-ifte
  [! env env2 a b c [==> [reads env env2 a] [reads env env2 b] [reads env env2 c] [reads env env2 [ifte a b c]]]]
  [(hol.auto [])])
(hol.theorem reads-bind
  [! env env2 x a b
    [==> [reads env env2 a] [! v [reads [with x v env] [with x v env2] b]] [reads env env2 [bind x a b]]]]
  [(hol.auto [])])
(hol.theorem reads-no-exps [! env env2 [reads-all env env2 no-exps]] [(hol.simp [])])
(hol.theorem reads-exps-cons
  [! env env2 e es [==> [reads env env2 e] [reads-all env env2 es] [reads-all env env2 [exps-cons e es]]]]
  [(hol.auto [])])
(hol.theorem same-here [! x v env env2 [= [lookup x [with x v env]] [lookup x [with x v env2]]]] [(hol.simp [])])
(hol.theorem same-there
  [! x y v env env2 [==> [= [= x y] false] [= [lookup x env] [lookup x env2]]
                         [= [lookup x [with y v env]] [lookup x [with y v env2]]]]]
  [(hol.intros [x y v env env2 h1 h2]) (hol.simp [])])

(set anvil.pf.*quick* (append (value anvil.pf.*quick*) (map (/. N [N (anvil.pf.quick-rule N)])
  [trim reads-quote reads-global reads-match-fail reads-local reads-prim reads-call reads-thaw reads-set reads-appl
   reads-trap reads-ifte reads-bind reads-no-exps reads-exps-cons same-here same-there])))

(define anvil.pf.env-1 -> [var env env])
(define anvil.pf.env-2 -> [var env2 env])

\\ [Xs Theorem]: Code gives the same in env and env2 if each of Xs is the same in
\\ both, which the theorem assumes. Or none, if the code keeps its environment.
(define anvil.pf.reads-of
  [const N Ty] ->
    (anvil.pf.recall N anvil.pf.reads
      (freeze (let Open (anvil.pf.open-name [const N Ty])
                   R (anvil.pf.reads-of (hol.rhs Open))
                (if (= R none)
                    none
                    (let C (hol.thm-concl (hd (tl R)))
                         Eq (hol.comb same Open (hd (tl C)) [const N Ty])
                      [(hd R) (hol.r-eq-mp (hol.hol-sym Eq) (hd (tl R)))])))))
    where (anvil.pf.named? N)
  Code -> (anvil.pf.reads-h (hol.head-name Code) (hol.args Code)))

(define anvil.pf.reads-h
  local [X] -> [[X] (anvil.pf.reads-by reads-local [X] [])]
  quote [L] -> [[] (anvil.pf.reads-by reads-quote [L] [])]
  global [G] -> [[] (anvil.pf.reads-by reads-global [G] [])]
  match-fail [F] -> [[] (anvil.pf.reads-by reads-match-fail [F] [])]
  no-exps [] -> [[] (anvil.pf.reads-by reads-no-exps [] [])]
  prim [P Es] -> (anvil.pf.reads-parts reads-prim [P Es] [Es])
  call [F Es] -> (anvil.pf.reads-parts reads-call [F Es] [Es])
  set [G A] -> (anvil.pf.reads-parts reads-set [G A] [A])
  thaw [A] -> (anvil.pf.reads-parts reads-thaw [A] [A])
  appl [A B] -> (anvil.pf.reads-parts reads-appl [A B] [A B])
  trap [A B] -> (anvil.pf.reads-parts reads-trap [A B] [A B])
  exps-cons [A B] -> (anvil.pf.reads-parts reads-exps-cons [A B] [A B])
  ifte [A B C] -> (anvil.pf.reads-parts reads-ifte [A B C] [A B C])
  bind [X A B] ->
    (let RA (anvil.pf.reads-of A)
         RB (if (= RA none) none (anvil.pf.reads-of B))
      (if (= RB none)
          none
          (let Under (anvil.pf.reads-under X RB)
            [(union (hd RA) (hd Under)) (anvil.pf.reads-by reads-bind [X A B] [(hd (tl RA)) (hd (tl Under))])])))
  _ _ -> none)

(define anvil.pf.reads-by
  Name Tms Ths -> (anvil.pf.quick-by Name [(anvil.pf.env-1) (anvil.pf.env-2) | Tms] Ths))

(define anvil.pf.reads-parts
  Name Tms Codes ->
    (let Rs (map (fn anvil.pf.reads-of) Codes)
      (if (element? none Rs)
          none
          [(hol.foldl (/. Xs R (union (hd R) Xs)) [] Rs) (anvil.pf.reads-by Name Tms (map (/. R (hd (tl R))) Rs))])))

\\ The same for code in which X is bound: for any value of X.
(define anvil.pf.reads-under
  X [Xs Th] ->
    (let V [var v val]
         With (/. Env (hol.const-app with [X V Env]))
         E (anvil.pf.env-1)
         E2 (anvil.pf.env-2)
         Th1 (hol.r-inst [[E (With E)] [E2 (With E2)]] Th)
         Th2 (hol.foldl (/. T Y (hol.cut (if (= X Y)
                                            (anvil.pf.quick-by same-here [X V E E2] [])
                                            (anvil.pf.quick-by same-there [Y X V E E2] [(hol.eqf-intro (anvil.pf.differ Y X))]))
                                        T)) Th1 Xs)
      [(remove X Xs) (hol.forall-intro V Th2)]))

\\ |- M = the same with only the variables that its code reads, or same.
(define anvil.pf.trim
  M -> (anvil.pf.trim-h (hol.args M)))
(define anvil.pf.trim-h
  [Port Full Apps Fns D E Env St] ->
    (let R (anvil.pf.reads-of E)
         Xs (if (= R none) [] (hd R))
         Env2 (if (= R none) Env (anvil.pf.env-only Xs Env))
      (if (or (= R none) (> (* 2 (anvil.pf.env-size Env2)) (anvil.pf.env-size Env)))
          same
          (let Th (hol.r-inst [[(anvil.pf.env-1) Env] [(anvil.pf.env-2) Env2]] (hd (tl R)))
               Found (map (/. X [(anvil.pf.quick-lookup X Env) (anvil.pf.quick-lookup X Env2)]) Xs)
            (if (element? [none none] Found)
                same
                (anvil.pf.quick-by trim [Port Full Apps Fns D E Env St Env2]
                  [(hol.foldl (/. T F (hol.cut (hol.r-trans (hd F) (hol.hol-sym (hd (tl F)))) T)) Th Found)])))))
    where (> (anvil.pf.env-size Env) 16)
  _ -> same)

(define anvil.pf.env-size
  [app _ Env] -> (+ 1 (anvil.pf.env-size Env))
  _ -> 0)
\\ The entries for Xs, each where it is found first.
(define anvil.pf.env-only
  Xs [app [app [app With X] V] Env] ->
    (if (element? X Xs)
        [app [app [app With X] V] (anvil.pf.env-only (remove X Xs) Env)]
        (anvil.pf.env-only Xs Env))
  _ Env -> Env)

\\ -------------------- using them --------------------
(define anvil.pf.zip
  _ [] _ -> []
  F [X | Xs] [Y | Ys] -> [(F X Y) | (anvil.pf.zip F Xs Ys)])

\\ A rule's conclusion, with its premises proved in turn by the functions given.
(define anvil.pf.match-rule
  Name Args Solvers ->
    (let R (anvil.pf.recall Name anvil.pf.rule (freeze (anvil.pf.quick-rule Name)))
         T (hol.foldl (/. T P (hol.match-type (hd P) (hol.type-of (hd (tl P))) T)) []
                      (anvil.pf.zip (/. V A [(hd (tl (tl V))) A]) (hd R) Args))
         Vs (map (/. V (hol.subst-term-ty T V)) (hd R))
         Th1 (if (hol.trivial-type-sub? T) (hd (tl R)) (hol.r-inst-type T (hd (tl R))))
         Th2 (hol.r-inst (anvil.pf.quick-sub Vs Args) Th1)
         Th (anvil.pf.match-premises Th2 (hol.thm-hyps Th2) Solvers)
      (if (element? Name [by-calls split-list]) (hol.beta-thm Th) Th)))

(define anvil.pf.match-premises
  Th [] [] -> Th
  Th [P | Ps] [Solve | Solvers] ->
    (let Beta (hol.simp-conv [[] [] -1] P)
         ThP (Solve (hol.after Beta P))
      (anvil.pf.match-premises
        (hol.cut (if (= Beta same) ThP (hol.r-eq-mp (hol.hol-sym Beta) ThP)) Th) Ps Solvers)))

\\ From |- X = X2, |- Y = Y2 and |- more X2 Y2 to |- more X Y.
(define anvil.pf.match-from
  ThX ThY Th [app [app More X] Y] ->
    (let Eq (hol.comb (hol.comb same ThX More X) ThY [app More X] Y)
      (if (= Eq same) Th (hol.r-eq-mp (hol.hol-sym Eq) Th))))

\\ Take a run to its first primitive, test or call, or to its end.
(define anvil.pf.match-head
  SS Tm -> (let Th1 (anvil.pf.run-steps SS Tm)
                Th (hol.then-conv Th1 (hol.simp-conv [[] [] -1] (hol.after Th1 Tm)))
                Tm1 (hol.after Th Tm)
                C (hol.head-name Tm1)
             (cases (anvil.pf.match-call? C) (hol.then-conv Th (anvil.pf.match-ret then-ret [Tm1]))
                    (= C pair) (hol.then-conv Th (anvil.pf.run-full SS Tm1))
                    (element? C [go choose then cond]) Th
                    true (error "cannot follow ~A" (hol.show Tm1)))))

(define anvil.pf.match-call?
  C -> (element? C [below answer enter perform open-frozen catch rescue]))

(define anvil.pf.match-ret
  Name Args -> (anvil.pf.match-rule Name Args []))

(define anvil.pf.match-fail
  X Y -> (let A (anvil.pf.match-does X)
              B (anvil.pf.match-does Y)
           (if (= A B)
               (if (= A "nothing more")
                   (error "the two bodies end with different values, or with functions whose code differs")
                   (error "the two bodies run ~A on different values" A))
               (error "one body runs ~A where the other runs ~A" A B))))

\\ What a run does next, in a few words.
(define anvil.pf.match-does
  [app [app [app [const go _] [app _ [app [app [app [var port _] [const P _]] _] _]]] _] _] ->
    (get P anvil.pf.string)
  X -> (cases (= (hol.head-name X) choose) "a test"
              (element? (hol.head-name X) [pair go]) "nothing more"
              true "a call"))

\\ Env is [Rules Known Side]. Known holds what is known of the loops: theorems
\\ |- more M M2, each with the variables that may be anything, where M and M2
\\ are calls, or one is a call and the other is the code it replaces. Side says
\\ which run is the original, first or second.
\\ |- more X Y, where at most Fuel more calls are followed on each path. Where
\\ both runs are about to run the same code it is taken as one step, so that
\\ the paths through it meet again. Otherwise both go on to what happens next.
(define anvil.pf.match-more
  Env Fuel [app [app More X] Y] ->
    (let _ (anvil.pf.match-count)
         ThX (anvil.pf.match-beta (anvil.pf.match-code (hd Env) X) X)
         ThY (anvil.pf.match-beta (anvil.pf.match-code (hd Env) Y) Y)
         X1 (hol.after ThX X)
         Y1 (hol.after ThY Y)
      (anvil.pf.match-lists Env Fuel ThX ThY [app [app More X] Y] X1 Y1
        (freeze (anvil.pf.match-codes Env Fuel (anvil.pf.match-paused X1) (anvil.pf.match-paused Y1) X1 Y1)))))

\\ If a run is at a call of a list function with a known answer, go on from that,
\\ and if it waits to know whether a value is a proper list, take both cases.
(define anvil.pf.match-lists
  Env Fuel ThX ThY Goal X1 Y1 Else ->
    (let VX (anvil.pf.match-list-test X1)
         V (if (= VX none) (anvil.pf.match-list-test Y1) VX)
      (if (= V none)
          (let Skip (anvil.pf.match-skip Env Fuel X1 Y1)
            (anvil.pf.match-from ThX ThY (if (= Skip none) (thaw Else) Skip) Goal))
          (anvil.pf.match-split Env Fuel V Goal))))

\\ Beta reduce everything too, as the rules do with what they are given.
(define anvil.pf.match-beta
  Th Tm -> (hol.then-conv Th (hol.simp-conv [[] [] -1] (hol.after Th Tm))))

\\ Take a run to the next piece of code, as [then [ev ...] f], if there is one.
(define anvil.pf.match-code
  SS Tm -> (let Th (anvil.pf.run-to-quick SS Tm)
                Tm1 (hol.after Th Tm)
                Ret (if (or (anvil.pf.pause? Tm1) (= (hol.head-name Tm1) catch)) (anvil.pf.match-ret then-ret [Tm1]) same)
                Tm2 (hol.after Ret Tm1)
                At (anvil.pf.match-paused Tm2)
                Trim (if (empty? At) same (anvil.pf.trim (hd At)))
                Short (if (= Trim same) same (anvil.pf.match-in Trim Tm2))
                Tidy (if (empty? At) same (anvil.pf.match-tidy SS (hol.after Short Tm2)))
             (hol.then-conv (hol.then-conv (hol.then-conv Th Ret) Short) Tidy)))

\\ Stop only at code whose result is not known.
(define anvil.pf.run-to-quick
  SS Tm -> (let Th (anvil.pf.run-to-code SS Tm)
                Quick (anvil.pf.quick-first SS (hol.after Th Tm))
             (if (= Quick same) Th (hol.then-conv (hol.then-conv Th Quick) (anvil.pf.run-to-quick SS (hol.rhs Quick))))))
(define anvil.pf.quick-first
  SS [app [app [const then Ty] M] F] ->
    (let Th (anvil.pf.quick-first SS M)
      (if (= Th same) same (anvil.pf.match-in Th [app [app [const then Ty] M] F])))
  SS [app [app [const catch Ty] M] F] ->
    (let Th (anvil.pf.quick-first SS M)
      (if (= Th same) same (anvil.pf.match-in Th [app [app [const catch Ty] M] F])))
  SS M -> (if (anvil.pf.pause? M) (anvil.pf.quick SS M) same))

(define anvil.pf.match-paused
  [app [app [const then Ty] M] F] -> [M F]  where (anvil.pf.pause? M)
  _ -> [])

\\ Simplify the environment and the state of the code.
(define anvil.pf.match-tidy
  SS [app [app Then [app [app [app Ev E] Env] St]] F] ->
    (let ThE (hol.comb same (anvil.pf.open-name E) Ev E)
         ThM (hol.comb (hol.comb ThE (anvil.pf.run-full SS Env) [app Ev E] Env) (anvil.pf.run-full SS St) [app [app Ev E] Env] St)
      (anvil.pf.match-in ThM [app [app Then [app [app [app Ev E] Env] St]] F])))

\\ From |- M = M2 to |- then M F = then M2 F.
(define anvil.pf.match-in
  Th [app [app Then M] F] -> (hol.comb (hol.comb same Th Then M) same [app Then M] F))

(define anvil.pf.match-codes
  Env Fuel [M F] [M2 G] X Y ->
    (let A (hol.args M)
         B (hol.args M2)
         Code (anvil.pf.nth-arg 5 A)
         Code2 (anvil.pf.nth-arg 5 B)
      (cases (and (hol.alpha-eq? Code Code2) (hol.alpha-eq? (anvil.pf.nth-arg 7 A) (anvil.pf.nth-arg 7 B)))
             (anvil.pf.match-same-code Env Fuel [M F] [M2 G] X Y)
             (anvil.pf.match-nested? (hol.head-name Code) (hol.head-name Code2) F G)
             (anvil.pf.match-join Env Fuel [M F] [M2 G]
               (freeze (anvil.pf.match-apart Env Fuel [M F] [M2 G] Code Code2 X Y)))
             true (anvil.pf.match-apart Env Fuel [M F] [M2 G] Code Code2 X Y)))
  \\ Inside an error handler in both.
  Env Fuel [] [] [app [app [const then Ty] [app [app [const catch Ty2] M] H]] F]
                 [app [app [const then Ty] [app [app [const catch Ty2] M2] H2]] G] ->
    (anvil.pf.match-rule then-more
      [[app [app [const catch Ty2] M] H] [app [app [const catch Ty2] M2] H2] F G]
      [(/. P (anvil.pf.match-rule catch-more [M M2 H H2] [(anvil.pf.match-more Env Fuel) (anvil.pf.match-all Env Fuel)]))
       (anvil.pf.match-all Env Fuel)])
  Env Fuel [M F] [] [app [app Then _] _] [app [app Then2 M2] G] ->
    (anvil.pf.match-replaced Env Fuel M M2 F G [app [app Then M] F] [app [app Then2 M2] G])
  Env Fuel [] [M2 G] [app [app Then M] F] [app [app Then2 _] _] ->
    (anvil.pf.match-replaced Env Fuel M M2 F G [app [app Then M] F] [app [app Then2 M2] G])
  Env Fuel _ _ X Y -> (anvil.pf.match-next Env Fuel X Y))

\\ At different code.
(define anvil.pf.match-apart
  Env Fuel [M F] [M2 G] Code Code2 X Y ->
    (let SS (hd Env)
      (cases
        \\ Calls of different functions: the new code goes first, since its
        \\ call may replace the original's.
        (and (= (hol.head-name Code) call) (= (hol.head-name Code2) call)
             (not (= (hd (hol.args Code)) (hd (hol.args Code2)))))
        (if (= (hd (tl (tl Env))) first)
            (anvil.pf.match-step Env Fuel same (anvil.pf.run-root SS M2) X Y)
            (anvil.pf.match-step Env Fuel (anvil.pf.run-root SS M) same X Y))
        (= (hol.head-name Code) (hol.head-name Code2))
        (anvil.pf.match-step Env Fuel (anvil.pf.run-root SS M) (anvil.pf.run-root SS M2) X Y)
        true (anvil.pf.match-advance Env Fuel [M F] [M2 G] X Y))))

\\ Both runs have more to do after the code they are at, F and G. Following that
\\ with the rest still to do is slow where code is nested, as in (do A (do B ...)),
\\ and where a test is not known, the rest would be gone over once for each branch.
\\ So show first that the two come to the same, and then go on once. If they do
\\ not, go on as for other code. Only *waste* steps in all may be lost to that.
(define anvil.pf.match-nested?
  Kind Kind2 F G -> (and (anvil.pf.match-more-to-do? F) (anvil.pf.match-more-to-do? G))
    where (and (or (element? Kind [call ifte]) (element? Kind2 [call ifte]))
               (not (or (= Kind prim) (= Kind2 prim))))
  _ _ _ _ -> false)
(define anvil.pf.match-more-to-do?
  [abs V _ [abs W _ [app [app [const pair _] [app [const ok _] [var V _]]] [var W _]]]] -> false
  _ -> true)

(set anvil.pf.*waste* 1000)
(define anvil.pf.match-join?
  F G -> (and (> (value anvil.pf.*waste*) 0) (and (anvil.pf.match-more-to-do? F) (anvil.pf.match-more-to-do? G))))
(define anvil.pf.match-try
  Prove -> (let Start (value anvil.pf.*steps*)
                R (trap-error (thaw Prove) (/. E (anvil.pf.match-wasted Start E)))
                _ (if (= R none) ok (set anvil.pf.*joined* true))
             R))
\\ With none left to waste, give up.
(define anvil.pf.match-wasted
  Start E -> (let Left (- (value anvil.pf.*waste*) (- (value anvil.pf.*steps*) Start))
                  _ (set anvil.pf.*waste* Left)
               (if (> Left 0) none (error (error-to-string E)))))
(define anvil.pf.match-join
  Env Fuel [M F] [M2 G] Else ->
    (let Th (anvil.pf.match-try (freeze (anvil.pf.match-more Env Fuel (hol.tm [: [more M M2] bool]))))
      (if (= Th none)
          (thaw Else)
          (anvil.pf.match-rule then-more [M M2 F G] [(/. P Th) (anvil.pf.match-all Env Fuel)])))
    where (anvil.pf.match-join? F G)
  _ _ _ _ Else -> (thaw Else))

\\ The runs are at different code. Take a step in one if that does not go past
\\ a primitive whose result is not known, or else go on in both.
(define anvil.pf.match-advance
  Env Fuel P Q X Y ->
    (let ThM (anvil.pf.match-quiet (hd Env) P)
         ThM2 (if (= ThM same) (anvil.pf.match-quiet (hd Env) Q) same)
      (if (and (= ThM same) (= ThM2 same))
          (anvil.pf.match-next Env Fuel X Y)
          (anvil.pf.match-step Env Fuel ThM ThM2 X Y))))

(define anvil.pf.match-quiet
  _ [] -> same
  SS [M F] ->
    (let Kind (hol.head-name (anvil.pf.nth-arg 5 (hol.args M)))
      (if (element? Kind [ifte bind]) (anvil.pf.run-root SS M) same)))

(define anvil.pf.nth-arg
  0 [X | _] -> X
  N [_ | Xs] -> (anvil.pf.nth-arg (- N 1) Xs))

(define anvil.pf.match-step
  Env Fuel ThM ThM2 X Y ->
    (let ThX (if (= ThM same) same (anvil.pf.match-in ThM X))
         ThY (if (= ThM2 same) same (anvil.pf.match-in ThM2 Y))
      (anvil.pf.match-onward Env Fuel ThX ThY X Y)))

(define anvil.pf.match-onward
  Env Fuel ThX ThY X Y ->
    (let Goal (hol.tm [: [more X Y] bool])
      (anvil.pf.match-from ThX ThY
        (anvil.pf.match-more Env Fuel (hol.tm [: [more (hol.after ThX X) (hol.after ThY Y)] bool])) Goal)))

\\ Both runs are at the same code in the same state.
(define anvil.pf.match-same-code
  Env Fuel [M F] [M2 G] X Y ->
    (let SS (hd Env)
         Reads (anvil.pf.match-reads SS M M2)
      (if (= Reads none)
          (anvil.pf.match-join Env Fuel [M F] [M2 G]
            (freeze (anvil.pf.match-step Env Fuel (anvil.pf.run-root SS M) (anvil.pf.run-root SS M2) X Y)))
          (anvil.pf.match-rule then-more [M M2 F G] [(/. P Reads) (anvil.pf.match-all Env Fuel)]))))

\\ |- more M M2 if the code of M finds the same values in both environments.
(define anvil.pf.match-reads
  SS M M2 ->
    (let A (hol.args M)
         Deep (hol.args (anvil.pf.nth-arg 4 A))
         Code (anvil.pf.nth-arg 5 A)
         E (anvil.pf.nth-arg 6 A)
         E2 (anvil.pf.nth-arg 6 (hol.args M2))
         Goal (hol.tm [: [reads E E2 Code] bool])
         Th (if (= (length Deep) 5) (anvil.pf.run-full SS Goal) same)
      (if (= (hol.after Th Goal) (hol.true-tm))
          (anvil.pf.match-rule same-code
            (append (anvil.pf.first-args 4 A) [(anvil.pf.nth-arg 4 Deep) Code E E2 (anvil.pf.nth-arg 7 A)])
            [(/. P (hol.hol-eqt-elim Th))])
          none)))

(define anvil.pf.first-args
  0 _ -> []
  N [X | Xs] -> [X | (anvil.pf.first-args (- N 1) Xs)])

\\ One run is at a call and the other at code. See whether the call is known to
\\ replace that code.
(define anvil.pf.match-replaced
  Env Fuel M M2 F G X Y ->
    (let Th (if (or (element? (hol.head-name M) [below answer]) (element? (hol.head-name M2) [below answer]))
                (anvil.pf.match-entry (hd Env) (hd (tl Env)) M M2)
                none)
      (if (= Th none)
          (anvil.pf.match-advance Env Fuel (anvil.pf.match-paused X) (anvil.pf.match-paused Y) X Y)
          (anvil.pf.match-rule then-more [M M2 F G] [(/. P Th) (anvil.pf.match-all Env Fuel)]))))

(define anvil.pf.match-entry
  _ [] _ _ -> none
  SS [[Vs Known] | Ih] M M2 ->
    (let L (anvil.pf.match-left Known)
         R (anvil.pf.match-right Known)
         Fixed (hol.without-all Vs (hol.fvars (hol.thm-concl Known)))
         Sub (cases (not (and (= (hol.head-name L) (hol.head-name M)) (= (hol.head-name R) (hol.head-name M2)))) fail
                    (= (hol.head-name M) ev) (hol.match Fixed R M2)
                    true (hol.match Fixed L M))
         Th (if (= Sub fail) none (hol.inst-sub Sub Known))
         ThL (if (= Th none) none (anvil.pf.match-equal SS M (anvil.pf.match-left Th)))
         ThR (if (= ThL none) none (anvil.pf.match-equal SS M2 (anvil.pf.match-right Th)))
      (if (= ThR none)
          (anvil.pf.match-entry SS Ih M M2)
          (anvil.pf.match-from ThL ThR Th (hol.tm [: [more M M2] bool])))))

\\ |- M = M2 if both come to the same, or none.
(define anvil.pf.match-equal
  _ M M2 -> same  where (hol.alpha-eq? M M2)
  SS M M2 ->
    (let Th (anvil.pf.run-full SS M)
         Th2 (anvil.pf.run-full SS M2)
      (cases (not (hol.alpha-eq? (hol.after Th M) (hol.after Th2 M2))) none
             (= Th2 same) Th
             true (hol.then-conv Th (hol.hol-sym Th2))))
    where (= (hol.head-name M) ev)
  _ _ _ -> none)

(define anvil.pf.match-next
  Env Fuel X Y ->
    (let SS (hd Env)
         ThX (anvil.pf.match-head SS X)
         ThY (anvil.pf.match-head SS Y)
         X1 (hol.after ThX X)
         Y1 (hol.after ThY Y)
         GoX (anvil.pf.match-as-go X1 (hol.head-name Y1))
         GoY (anvil.pf.match-as-go Y1 (hol.head-name X1))
         X2 (hol.after GoX X1)
         Y2 (hol.after GoY Y1)
         Goal (hol.tm [: [more X Y] bool])
      (if (anvil.pf.match-timeout? X1)
          (anvil.pf.match-from ThX same (anvil.pf.match-rule more-timeout [(hd (tl (hol.args X1))) Y] []) Goal)
          (anvil.pf.match-lists Env Fuel (hol.then-conv ThX GoX) (hol.then-conv ThY GoY) Goal X2 Y2
            (freeze (anvil.pf.match-heads Env Fuel [(hol.head-name X2) | (hol.args X2)] [(hol.head-name Y2) | (hol.args Y2)] X2 Y2))))))

(define anvil.pf.match-timeout?
  [app [app [const pair _] [const timeout _]] _] -> true
  _ -> false)

\\ A proof that takes too long is given up, so that forge does not hang. The
\\ work grows with the length of the code. Code that runs in the same way after
\\ a test, whatever its result, is gone over once (see match-join), and a part of
\\ the proof that fails is tried in another way, in at most *waste* steps.
(set anvil.*proof-seconds* 10)
(set anvil.pf.*until* 0)
(define anvil.pf.match-start
  -> (do (set anvil.pf.*pause* false)
         (set anvil.pf.*waste* 1000)
         (set anvil.pf.*joined* false)
         (set anvil.pf.*most-steps* -1)
         (set anvil.pf.*steps* 0)
         (set anvil.pf.*quick-ports* (gensym anvil.pf.ports))
         (set anvil.pf.*list-calls* [])
         (set anvil.pf.*list-laws* [])
         (set anvil.pf.*list-notes* [])
         (set anvil.pf.*until* (+ (get-time run) (value anvil.*proof-seconds*)))))
\\ What follows a test may run the same only because of what the test showed. So
\\ after a proof that went over such code once has failed, go over it for each
\\ result, but only for so many steps, since those can double with each test.
(define anvil.pf.match-again
  -> (do (anvil.pf.match-start)
         (set anvil.pf.*waste* 0)
         (set anvil.pf.*most-steps* 1000)))
(define anvil.pf.match-count
  -> (cases (> (get-time run) (value anvil.pf.*until*))
            (error "not finished in ~A seconds" (value anvil.*proof-seconds*))
            (= (value anvil.pf.*steps*) (value anvil.pf.*most-steps*))
            (error "not finished in ~A steps" (value anvil.pf.*steps*))
            true (do (set hol.*steps* 0) (set anvil.pf.*steps* (+ 1 (value anvil.pf.*steps*))))))
(set anvil.pf.*steps* 0)

(define anvil.pf.match-as-go
  X go -> (anvil.pf.match-ret ret-go (hol.args X))  where (= (hol.head-name X) pair)
  _ _ -> same)

(define anvil.pf.match-heads
  _ _ [pair | _] [pair | _] X Y -> (anvil.pf.match-rule more-refl [X] [])  where (hol.alpha-eq? X Y)
  Env Fuel [go R S F] [go R2 S2 G] X Y ->
    (anvil.pf.match-rule more-go [R S F G] [(anvil.pf.match-all Env Fuel)])
    where (and (hol.alpha-eq? R R2) (hol.alpha-eq? S S2))
  Env Fuel [choose V [app [app [const then Ty] A] F] [app [app [const then Ty2] B] F2] S]
           [choose V2 [app [app [const then Ty3] A2] G] [app [app [const then Ty4] B2] G2] S2] X Y ->
    (let Parts (anvil.pf.match-try
                 (freeze [(anvil.pf.match-more Env Fuel (hol.tm [: [more A A2] bool]))
                          (anvil.pf.match-more Env Fuel (hol.tm [: [more B B2] bool]))]))
      (if (= Parts none)
          (anvil.pf.match-rule more-choose
            [V S [app [app [const then Ty] A] F] [app [app [const then Ty2] B] F2]
                 [app [app [const then Ty3] A2] G] [app [app [const then Ty4] B2] G2]]
            [(anvil.pf.match-more Env Fuel) (anvil.pf.match-more Env Fuel)])
          (anvil.pf.match-rule choose-then-more [V S A B F A2 B2 G]
            [(/. P (hd Parts)) (/. P (hd (tl Parts))) (anvil.pf.match-all Env Fuel)])))
    where (and (and (hol.alpha-eq? V V2) (hol.alpha-eq? S S2))
               (and (and (hol.alpha-eq? F F2) (hol.alpha-eq? G G2)) (anvil.pf.match-join? F G)))
  Env Fuel [choose V A B S] [choose V2 A2 B2 S2] X Y ->
    (anvil.pf.match-rule more-choose [V S A B A2 B2] [(anvil.pf.match-more Env Fuel) (anvil.pf.match-more Env Fuel)])
    where (and (hol.alpha-eq? V V2) (hol.alpha-eq? S S2))
  Env Fuel [then M F] [then M2 G] X Y ->
    (let Th (anvil.pf.match-calls Env Fuel M M2 (hol.head-name M) (hol.head-name M2))
      (if (= Th none)
          (anvil.pf.match-unfold Env Fuel X Y)
          (anvil.pf.match-rule then-more [M M2 F G] [(/. P Th) (anvil.pf.match-all Env Fuel)])))
  Env Fuel _ _ X Y -> (anvil.pf.match-unfold Env Fuel X Y)
    where (or (anvil.pf.match-at-call? X) (anvil.pf.match-at-call? Y))
  _ _ _ _ X Y -> (anvil.pf.match-fail X Y))

(define anvil.pf.match-at-call?
  X -> (and (= (hol.head-name X) then)
            (element? (hol.head-name (hd (hol.args X))) [below answer])))

\\ For all v and s.
(define anvil.pf.match-all
  Env Fuel [app [const ! T] [abs N Ty B]] ->
    (let V [var (gensym v) Ty]
         Body (hol.subst-term [[[var N Ty] V]] B)
      (anvil.pf.match-generalise V (anvil.pf.match-all Env Fuel Body) [app [const ! T] [abs N Ty B]]))
  Env Fuel Tm -> (anvil.pf.match-more Env Fuel Tm))

(define anvil.pf.match-generalise
  V Th Goal -> (hol.r-eq-mp (hol.r-refl Goal) (hol.forall-intro V Th)))

\\ |- more M M2 for two calls or other steps, or none.
(define anvil.pf.match-calls
  Env Fuel M M2 catch catch ->
    (anvil.pf.match-rule catch-more (anvil.pf.match-mix (hol.args M) (hol.args M2))
      [(anvil.pf.match-more Env Fuel) (anvil.pf.match-all Env Fuel)])
  Env Fuel M M2 rescue rescue ->
    (let A (hol.args M)
         B (hol.args M2)
      (if (and (hol.alpha-eq? (hd A) (hd B)) (hol.alpha-eq? (hd (tl A)) (hd (tl B))))
          (anvil.pf.match-rule more-rescue (append A [(hd (tl (tl B)))]) [(anvil.pf.match-all Env Fuel)])
          (anvil.pf.match-fail M M2)))
  _ _ M M2 enter enter -> (anvil.pf.match-same same-enter M M2)
  _ _ M M2 perform perform -> (anvil.pf.match-same same-perform M M2)
  _ _ M M2 open-frozen open-frozen -> (anvil.pf.match-same same-open M M2)
  [_ Ih _] _ M M2 below answer ->
    (let Th (anvil.pf.match-known Ih M M2)
      (if (= Th none) (anvil.pf.match-same same-call M M2) Th))
  _ _ _ _ _ _ -> none)

(define anvil.pf.match-mix
  [M F] [M2 G] -> [M M2 F G])

\\ From a rule that says the same step gives the same answer in both runs.
(define anvil.pf.match-same
  Name M M2 ->
    (let A (hol.args M)
         Th (anvil.pf.match-ret Name (if (= Name same-call) A (append (hol.args (hd A)) (tl A))))
      (if (and (hol.alpha-eq? (anvil.pf.match-left Th) M) (hol.alpha-eq? (anvil.pf.match-right Th) M2)) Th none)))

(define anvil.pf.match-known
  [] _ _ -> none
  [[Vs Th] | Ih] M M2 ->
    (let C (hol.thm-concl Th)
         Fixed (hol.without-all Vs (hol.fvars C))
         R (hol.match Fixed (anvil.pf.match-left Th) M)
         Found (if (= R fail) none (hol.inst-sub R Th))
      (if (or (= Found none) (not (hol.alpha-eq? (anvil.pf.match-right Found) M2))) (anvil.pf.match-known Ih M M2) Found)))

\\ Go into a call: the original's, unless it is waiting at something else or the
\\ other run has not reached its loop.
(define anvil.pf.match-unfold
  _ 0 _ _ -> (error "more than ~A nested calls were followed without reaching a known loop" (value anvil.pf.*most-calls*))
  Env Fuel X Y ->
    (let Side (hd (tl (tl Env)))
         CallX (anvil.pf.match-at-call? X)
         CallY (anvil.pf.match-at-call? Y)
         First (if (= Side first) CallX (not CallY))
      (if (not (or CallX CallY)) (anvil.pf.match-fail X Y)
      (if First
          (let A (hol.args X)
            (anvil.pf.match-rule unfold-first (append (hol.args (hd A)) [(hd (tl A)) Y])
                        [(anvil.pf.match-more Env (- Fuel 1))]))
          (let A (hol.args Y)
            (anvil.pf.match-rule unfold-second (append (hol.args (hd A)) [(hd (tl A)) X])
                        [(anvil.pf.match-more Env (- Fuel 1))]))))))

(define anvil.pf.match-for-all
  Vs Th -> (hol.foldl (/. T V (hol.forall-intro V T)) Th Vs))

\\ The sides of |- more M M2.
(define anvil.pf.match-left
  Th -> (hd (hol.args (hol.thm-concl Th))))
(define anvil.pf.match-right
  Th -> (hd (tl (hol.args (hol.thm-concl Th)))))
