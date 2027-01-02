\\ Laws about proper lists, for the proofs of anvil-proof.shen.
\\ Load anvil-proof-run.shen first. Nothing here need be trusted but what
\\ value-prims assumes of the primitives.
\\
\\ Each list function in reach, such as rev, gets a model: a function on HOL's
\\ lists. It is shown that the code gives what the model says, by induction. The
\\ laws are then proved again, of the models. A run that comes to a call of a
\\ list function on proper lists goes on from its answer.

\\ -------------------- lists as values --------------------
(hol.define emb.eqs
  [[= [emb nil] [atom lnil]]
   [= [emb [cons x xs]] [kcons x [emb xs]]]])

(hol.theorem emb-nil [= [emb nil] [atom lnil]] [(hol.simp [])])
(hol.theorem emb-cons [! x xs [= [emb [cons x xs]] [kcons x [emb xs]]]] [(hol.simp [])])

(hol.define is-list.eqs
  [[= [is-list [atom l]] [= l lnil]]
   [= [is-list [kcons a b]] [is-list b]]
   [= [is-list [exn m]] false]
   [= [is-list [opaque n]] false]
   [= [is-list [clo env x b]] false]
   [= [is-list [frz env b]] false]])

(hol.theorem is-list-emb [! l [is-list [emb l]]] [(fn hol.induct) (hol.auto [])])
(hol.simp-always [(hol.thm is-list-emb)])

(hol.theorem list-of [! v [==> [is-list v] [? l [= v [emb l]]]]]
  [(fn hol.induct)
   [cases [(hol.intros [l h]) (hol.exists nil) (hol.auto [])]
          [(hol.intros [a b ih1 ih2 h]) (hol.simp-at h []) (hol.forward g ih2 [h]) (hol.destruct g [l g])
           (hol.exists [cons a l]) (hol.simp [])]
          [(hol.auto [])] [(hol.auto [])] [(hol.auto [])] [(hol.auto [])]
          \\ environments, which values are defined together with
          [(hol.auto [])]]])
\\ A value is a proper list, or is known not to be one.
(hol.theorem split-list
  [! p v [==> [! l [p [emb l]]] [==> [= [is-list v] false] [p v]] [p v]]]
  [(hol.intros [p v h1 h2]) (hol.by-cases c [is-list v])
   [cases [(hol.forward g (hol.thm list-of) [c]) (hol.destruct g [l g]) (hol.simp [])]
          [(hol.have e [= [is-list v] false] [(hol.simp [])]) (hol.chain [])]]])

\\ -------------------- what is assumed of the primitives --------------------
\\ Besides list-prims: only a pair is a cons, nothing but the empty list equals
\\ it, and a value equals itself.
(hol.define value-prims
  (anvil.pf.name-strings [[= [value-prims port]
      [and [! m w [= [port "cons?" [cons [exn m] nil] w] [pair [ok [atom [lbool false]]] w]]]
           [! n w [= [port "cons?" [cons [opaque n] nil] w] [pair [ok [atom [lbool false]]] w]]]
           [! env x b w [= [port "cons?" [cons [clo env x b] nil] w] [pair [ok [atom [lbool false]]] w]]]
           [! env b w [= [port "cons?" [cons [frz env b] nil] w] [pair [ok [atom [lbool false]]] w]]]
           [! m w [= [port "=" [cons [exn m] [cons [atom lnil] nil]] w] [pair [ok [atom [lbool false]]] w]]]
           [! n w [= [port "=" [cons [opaque n] [cons [atom lnil] nil]] w] [pair [ok [atom [lbool false]]] w]]]
           [! env x b w [= [port "=" [cons [clo env x b] [cons [atom lnil] nil]] w] [pair [ok [atom [lbool false]]] w]]]
           [! env b w [= [port "=" [cons [frz env b] [cons [atom lnil] nil]] w] [pair [ok [atom [lbool false]]] w]]]
           [! v w [= [port "=" [cons v [cons v nil]] w] [pair [ok [atom [lbool true]]] w]]]]]]))

\\ -------------------- calls with a known answer --------------------
(hol.theorem answer-is
  [! port full apps fns env b s v s2
    [==> [= [ev port full apps fns [answer port full apps fns] b env s] [pair [ok v] s2]]
         [= [answer port full apps fns env b s] [pair [ok v] s2]]]]
  [(hol.intros [port full apps fns env b s v s2 h]) (hol.use-theorem a answer-step [b env s])
   (hol.simp-at a [more]) (hol.simp [])])
(hol.theorem known-first
  [! port full apps fns k env b s f y m
    [==> [= [answer port full apps fns env b s] m]
         [more [then m f] y]
         [more [then [below port full apps fns k env b s] f] y]]]
  [(hol.intros [port full apps fns k env b s f y m h1 h2])
   (hol.use-theorem a answer-below [k env b s]) (hol.simp-at a [])
   (hol.have c [more [then [below port full apps fns k env b s] f] [then m f]] [(hol.chain [then-more more-refl])])
   (hol.chain [more-trans])])

\\ The check that forge puts before a list law, as it is in KLambda:
\\ (defun f (x) (if (cons? x) (f (tl x)) (= x ())))
(define anvil.pf.check-code
  F X -> [ifte [prim "cons?" [exps-cons [local X] no-exps]]
               [call F [exps-cons [prim "tl" [exps-cons [local X] no-exps]] no-exps]]
               [prim "=" [exps-cons [local X] [exps-cons [quote lnil] no-exps]]]])
(hol.theorem nil-lit [! l [= [same-lit numeq l lnil] [= l lnil]]]
  [(hol.intros [l]) (hol.cases-on l) (hol.auto [])])
(hol.theorem check-answer
  (anvil.pf.name-strings
    [! port full apps fns f x
      [==> [list-prims port numeq] [value-prims port]
           [= [fns f] [some [pair [cons x nil] (anvil.pf.check-code f x)]]]
           [! v s [= [answer port full apps fns [with x v empty-env] (anvil.pf.check-code f x) s]
                     [pair [ok [atom [lbool [is-list v]]]] s]]]]])
  [(hol.intros [port full apps fns f x h1 h2 h3]) (hol.simp-at h1 [list-prims]) (hol.simp-at h2 [value-prims])
   (fn hol.induct) (hol.auto []) (hol.apply answer-is) (hol.simp [nil-lit])])

\\ -------------------- calls that the run need not go into --------------------
\\ [Vars Theorem], where the theorem gives the answer of a call of a list function
\\ on proper lists, for any Vars.
(set anvil.pf.*list-calls* [])
\\ Laws proved of the models, in the order they were stated, last first.
(set anvil.pf.*list-laws* [])

\\ |- V = emb L if V is seen to be a proper list, same if it is so already, or fail.
(define anvil.pf.to-emb
  [app [const emb _] _] -> same
  [const N Ty] -> (hol.then-conv (anvil.pf.open-name [const N Ty]) (anvil.pf.to-emb (anvil.pf.opened [const N Ty])))
    where (anvil.pf.named? N)
  [app [const atom _] [const lnil _]] -> (hol.hol-sym (hol.thm emb-nil))
  [app [app [const kcons T] X] R] ->
    (let Th (anvil.pf.to-emb R)
      (if (= Th fail)
          fail
          (let L (hd (hol.args (hol.after Th R)))
            (hol.then-conv (hol.comb same Th [app [const kcons T] X] R)
                           (hol.hol-sym (hol.specialise [X L] (hol.thm emb-cons)))))))
  _ -> fail)

(define anvil.pf.env-to-emb
  [app [app [app [const with T] P] V] Rest] ->
    (let Th (anvil.pf.to-emb V)
      (hol.comb (hol.comb same (if (= Th fail) same Th) [app [const with T] P] V)
                (anvil.pf.env-to-emb Rest) [app [app [const with T] P] V] Rest))
  _ -> same)

\\ |- answer ... = pair (ok v) s for a call with a known answer, or same.
(define anvil.pf.list-answer
  _ -> same  where (empty? (value anvil.pf.*list-calls*))
  [app [app [app F Env] B] S] ->
    (let Th (hol.comb (hol.comb (hol.comb same (anvil.pf.env-to-emb Env) F Env) same [app F Env] B) same [app [app F Env] B] S)
         Tm (hol.after Th [app [app [app F Env] B] S])
         Ans (anvil.pf.list-answer-in (value anvil.pf.*list-calls*) Tm)
      (if (= Ans same) same (hol.then-conv Th (hol.then-conv Ans (anvil.pf.list-tidy (hol.rhs Ans))))))
  _ -> same)

(define anvil.pf.list-answer-in
  [] _ -> same
  [[Vs Th] | Cs] Tm ->
    (let L (hol.lhs Th)
         Sub (if (hol.alpha-eq? (anvil.pf.nth-arg 5 (hol.args L)) (anvil.pf.nth-arg 5 (hol.args Tm)))
                 (hol.match (hol.without-all Vs (hol.fvars (hol.thm-concl Th))) L Tm)
                 fail)
      (if (= Sub fail) (anvil.pf.list-answer-in Cs Tm) (hol.inst-sub Sub Th))))

\\ Simplify the lists in an answer by the laws.
(define anvil.pf.list-tidy
  Tm -> (hol.simp-conv (hol.simpset (append (hol.thms [append-assoc]) (value anvil.pf.*list-laws*))) Tm))

\\ --- In the runs ---
\\ The original's calls are bounded, so their answer is an upper limit only.
(define anvil.pf.match-skip
  Env Fuel X Y ->
    (let Call (if (= (hol.head-name X) then) (hd (hol.args X)) X)
      (if (and (= (hol.head-name Call) below) (= (hol.head-name X) then))
          (let A (hol.args Call)
               Ans (anvil.pf.list-answer
                     (hol.const-app answer (append (anvil.pf.first-args 4 A) (tl (tl (tl (tl (tl A))))))))
            (if (= Ans same)
                none
                (anvil.pf.match-rule known-first (append A [(hd (tl (hol.args X))) Y (hol.rhs Ans)])
                  [(/. P Ans) (anvil.pf.match-more Env Fuel)])))
          none))
    where (not (empty? (value anvil.pf.*list-calls*)))
  _ _ _ _ -> none)

\\ The variable of a test whether it is a proper list, if the run waits for that.
(define anvil.pf.match-list-test
  [app [app [app [const cond _] [app [const is-list _] [var V Ty]]] _] _] -> [var V Ty]
  [app [app [const C _] M] _] -> (anvil.pf.match-list-test M)  where (element? C [then catch])
  _ -> none)

\\ Go on from the start with V a proper list, and then with V not one.
(define anvil.pf.match-split
  Env Fuel V Goal ->
    (anvil.pf.match-rule split-list [[abs (hd (tl V)) (hd (tl (tl V))) Goal] V]
      [(anvil.pf.match-all Env Fuel)
       (/. G (let Not (hd (hol.dest-imp G))
                (hol.r-disch Not
                  (anvil.pf.match-more [(hol.add-thms [(hol.r-assume Not)] (hd Env)) | (tl Env)] Fuel Goal))))]))

\\ -------------------- models --------------------

\\ HOL code for a list of KLambda. Each name gets a v before it.
(define anvil.pf.model-term
  _ [] -> nil
  Ms [cons H T] -> [cons (anvil.pf.model-var H) (anvil.pf.model-term Ms T)]
  Ms [append A B] -> [append (anvil.pf.model-term Ms A) (anvil.pf.model-term Ms B)]
  Ms [F | Args] -> (let M (assoc F Ms)
                     (if (empty? M)
                         (error "no model of ~A" F)
                         [(hd (tl M)) | (map (/. A (anvil.pf.model-term Ms A)) Args)]))
  _ X -> (anvil.pf.model-var X))
(define anvil.pf.model-var
  X -> (concat v X)  where (and (symbol? X) (not (= X (intern "_"))))
  _ -> (error "no model of an element that is not a variable"))

\\ The place of the argument that the clauses take apart, or none.
(define anvil.pf.model-place
  [] _ -> none
  [[[_ | Pats] _] | Cs] _ ->
    (let I (anvil.pf.model-place-in Pats 0)
      (if (= I none) (anvil.pf.model-place Cs 0) I)))
(define anvil.pf.model-place-in
  [] _ -> none
  [P | Ps] I -> (if (or (= P []) (cons? P)) I (anvil.pf.model-place-in Ps (+ I 1))))

(define anvil.pf.model-pattern
  P -> (gensym v)  where (= P (intern "_"))
  [cons H T] -> [cons (anvil.pf.model-pattern H) (anvil.pf.model-pattern T)]
  [] -> nil
  X -> (anvil.pf.model-var X))

\\ Define the model of F by its clauses. It is [F Model Place].
(define anvil.pf.model
  Ms F -> (let Cs (reverse (anvil.clauses-of F))
               M (gensym (concat F .))
               _ (hol.define (concat M .eqs)
                   (map (/. C [= [M | (map (fn anvil.pf.model-pattern) (tl (hd C)))]
                                 (anvil.pf.model-term [[F M] | Ms] (hd (tl C)))]) Cs))
            [F M (anvil.pf.model-place Cs 0)]))

\\ |- for any lists, the code of F gives what its model does.
(define anvil.pf.model-right
  SS [Port Apps Fns] [F M Place] [_ Ps B] ->
    (let Ls (map (/. P [var (concat l- (gensym P)) [list val]]) (map (fn intern) Ps))
         S (hol.tm [: s [prod [string -> [opt val]] 'a]])
         Says (hol.fm [= [answer Port full Apps Fns
                                 (anvil.pf.env Ps (map (/. L (hol.const-app emb [L])) Ls)) (anvil.pf.exp B) S]
                         [pair [ok [emb [M | Ls]]] S]])
         On (if (= Place none) [] [(anvil.pf.nth-arg Place Ls)])
         Goal (hol.foldl (/. T V (hol.mk-forall (hd (tl V)) (hd (tl (tl V))) T)) Says
                [S | (append (hol.without-all On (reverse Ls)) On)])
         Solve (anvil.pf.model-step SS)
         R (if (= Place none) (Solve [[] Goal]) (hol.then-all (hol.induct [[] Goal]) Solve))
         Th ((hd (tl R)) [])
      [[S | Ls] (hol.specialise (append On (append (hol.without-all On Ls) [S])) Th)]))

(define anvil.pf.model-step
  SS [As [app [const ! T] B]] -> (hol.then-all (hol.intro (gensym l) [As [app [const ! T] B]]) (anvil.pf.model-step SS))
  SS [As [app [app [const ==> T] A] B]] ->
    (hol.then-all (hol.intro (gensym h) [As [app [app [const ==> T] A] B]]) (anvil.pf.model-step SS))
  SS [As C] ->
    (let Old (value anvil.pf.*list-calls*)
         _ (set anvil.pf.*list-calls* (append (map (/. A (anvil.pf.model-ih (hol.r-assume (hd (tl A))))) As) Old))
         Run (hol.args (hol.lhs (hol.r-assume C)))
         Sys (anvil.pf.first-args 4 Run)
         Ev (hol.const-app ev (append Sys [(hol.const-app answer Sys) (anvil.pf.nth-arg 5 Run) (anvil.pf.nth-arg 4 Run) (anvil.pf.nth-arg 6 Run)]))
         Th (trap-error (anvil.pf.model-run SS Ev) (/. E (do (set anvil.pf.*list-calls* Old) (error (error-to-string E)))))
         _ (set anvil.pf.*list-calls* Old)
         Want (anvil.pf.list-tidy (hol.rhs (hol.r-assume C)))
         Wanted (hol.after Want (hol.rhs (hol.r-assume C)))
         Got (if (hol.alpha-eq? (hol.rhs Th) Wanted)
                 (if (= Want same) Th (hol.r-trans Th (hol.hol-sym Want)))
                 (error "a list function gives ~A, not ~A" (hol.show (hol.rhs Th)) (hol.show Wanted)))
         Res (hol.args (hol.rhs Got))
         Ans (anvil.pf.use answer-is
               (append Sys [(anvil.pf.nth-arg 4 Run) (anvil.pf.nth-arg 5 Run) (anvil.pf.nth-arg 6 Run)
                            (hd (hol.args (hd Res))) (hd (tl Res))]) [Got])
      [[] (/. Z Ans)]))

(define anvil.pf.model-ih
  Th -> [(anvil.pf.bound-vars (hol.thm-concl Th)) (hol.spec-all Th)])

\\ |- Ev = pair (ok (emb L)) s, with L simplified.
(define anvil.pf.model-run
  SS Ev -> (let Th1 (anvil.pf.run-steps SS Ev)
                Th (hol.then-conv Th1 (anvil.pf.run-full SS (hol.after Th1 Ev)))
                Tm (hol.after Th Ev)
                Lits (anvil.pf.pair-to-emb Tm)
                Tm2 (hol.after Lits Tm)
             (hol.then-conv (hol.then-conv Th Lits) (anvil.pf.list-tidy Tm2))))

(define anvil.pf.pair-to-emb
  [app [app Pair [app Ok V]] S] ->
    (let Th (anvil.pf.to-emb V)
      (if (= Th fail)
          (error "a list function gives a value that is not seen to be a list")
          (hol.comb (hol.comb same (hol.comb same Th Ok V) Pair [app Ok V]) same [app Pair [app Ok V]] S)))
  Tm -> (error "a list function does not come to an end: ~A" (hol.show Tm)))

\\ -------------------- laws --------------------
\\ Prove a law of the models by induction on one of its variables, with the laws
\\ before it. Laws that are not proved this way are left out.
(define anvil.pf.prove-law
  Ms [L R Vars] ->
    (let Names (map (/. V (concat v V)) (reverse Vars))
         Eq [= (anvil.pf.model-term Ms L) (anvil.pf.model-term Ms R)]
      (anvil.pf.prove-law-on Names Names Eq)))

(define anvil.pf.prove-law-on
  [] _ _ -> []
  [V | Vs] Names Eq ->
    (let Fm (hol.fm (anvil.pf.for-each [V | (remove V Names)] Eq))
         _ (set hol.*steps* 0)
         Auto (hol.auto (append [append-assoc] (value anvil.pf.*list-laws*)))
         R (trap-error (hol.then-all (hol.induct [[] Fm]) Auto) (/. E [[E] E]))
      (if (empty? (hd R)) [((hd (tl R)) [])] (anvil.pf.prove-law-on Vs Names Eq))))

(define anvil.pf.for-each
  [] B -> B
  [V | Vs] B -> [! V (anvil.pf.for-each Vs B)])

\\ -------------------- for one job --------------------
\\ The functions among Defs that check for a proper list.
(define anvil.pf.checks
  [] -> []
  [[defun C [V] [if [cons? V] [C [tl V]] [= V []]]] | Ds] -> [C | (anvil.pf.checks Ds)]
  [_ | Ds] -> (anvil.pf.checks Ds))

\\ Work out the calls with known answers in the system, and in the same one under
\\ the names of Subs. Rules has what is known of the system.
(define anvil.pf.list-start
  Rules Given Sys Known Checks Subs ->
    (let Old (value hol.*steps*)
         _ (set anvil.pf.*list-calls* (map (/. C (anvil.pf.check-call Given Sys (anvil.pf.find (str C) Known))) Checks))
         Fs (hol.filter-list (/. F (and (anvil.list-fn? F []) (not (empty? (assoc (str F) Known)))))
              (reverse (anvil.pf.distinct (map (fn hd) (value anvil.*defverified-eqs*)))))
         Append (trap-error [(anvil.pf.model-right Rules Sys [append append 0] (anvil.pf.find "append" Known))] (anvil.pf.list-note append))
         _ (set anvil.pf.*list-calls* (append Append (value anvil.pf.*list-calls*)))
         Ms (anvil.pf.models Rules Sys Known Fs [])
         _ (anvil.pf.laws Ms (reverse (value anvil.*list-facts*)))
      (set anvil.pf.*list-calls*
        (append (value anvil.pf.*list-calls*)
                (map (/. C [(hd C) (hol.r-inst (map (/. Sub [(hd Sub) (hd (tl Sub))]) Subs) (hd (tl C)))])
                     (value anvil.pf.*list-calls*))))))

\\ Keep why something was left out, for when the proof then fails.
(set anvil.pf.*list-notes* [])
(define anvil.pf.list-note
  What -> (/. E (do (set anvil.pf.*list-notes* [(make-string "~A: ~A" What (error-to-string E)) | (value anvil.pf.*list-notes*)]) [])))

(define anvil.pf.distinct
  [] -> []
  [X | Xs] -> (if (element? X Xs) (anvil.pf.distinct Xs) [X | (anvil.pf.distinct Xs)]))

(define anvil.pf.check-call
  [Prims Values] [Port Apps Fns] [C [V] B] ->
    (let Def (hol.r-assume (anvil.pf.defined Fns [C [V] B]))
         Th (anvil.pf.use check-answer [Port [var full bool] Apps Fns (anvil.pf.str-tm C) (anvil.pf.str-tm V)]
              [Prims Values Def])
      (anvil.pf.model-ih Th)))

(define anvil.pf.models
  _ _ _ [] Ms -> Ms
  SS Sys Known [F | Fs] Ms ->
    (let New (trap-error
               (let M (anvil.pf.model Ms F)
                    Call (anvil.pf.model-right SS Sys M (anvil.pf.find (str F) Known))
                    _ (set anvil.pf.*list-calls* [Call | (value anvil.pf.*list-calls*)])
                 [M])
               (anvil.pf.list-note F))
      (anvil.pf.models SS Sys Known Fs (append New Ms))))

(define anvil.pf.laws
  _ [] -> ok
  Ms [Law | Laws] ->
    (let Th (trap-error (anvil.pf.prove-law Ms Law) (/. E []))
         _ (set anvil.pf.*list-laws* (append Th (value anvil.pf.*list-laws*)))
      (anvil.pf.laws Ms Laws)))
