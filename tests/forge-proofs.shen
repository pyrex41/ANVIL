\\ tests/forge-proofs.shen
\\ The proofs that forge runs: right results are proved, and wrong ones are not.
\\ Run with build/prover, after examples/futamura.shen.

(anvil.allow-unfold [band poly steps repeated scaled])

(define band
  [] _ -> 0
  [[over N R] | Rest] X -> (if (> X N) R (band Rest X)))
(define price-band X -> (band [[over 100 3] [over 50 2] [over 10 1]] X))

(define poly
  [] _ -> 0
  [C | Cs] X -> (+ C (* X (poly Cs X))))
(define cubic X -> (poly [7 0 2 1] X))

(define show-byte N -> (write-byte N (value *stoutput*)))
(define steps
  [] Acc -> Acc
  [[add N] | Rest] Acc -> (steps Rest (+ Acc N))
  [[show N] | Rest] Acc -> (do (show-byte N) (steps Rest Acc)))
(define greet X -> (steps [[show 72] [add 1] [show 105] [add 2]] X))
(define greet-to X Y -> (steps [[show 72] [show Y]] X))
(define total X -> (+ X (steps [[add 2] [add 3]] 10)))

(define noisy X -> (do (show-byte 33) (> X 0)))
(define by-cond X -> 1 where (noisy X) X -> 1)

(define repeated
  Is N Acc -> (if (= N 0) Acc (repeated Is (- N 1) (steps Is Acc))))
(define dots X -> (repeated [[show 46] [add 2]] X 0))
(define scaled
  [times K] N -> (if (= N 0) 0 (+ K (scaled [times K] (- N 1)))))
(define sevens X -> (scaled [times 7] X))
(define both X -> (+ (dots X) (sevens X)))

\\ Values that are functions, errors that are caught, globals, unknown functions.
(define inc X -> (+ X 1))
(define by-value X -> (let F (fn inc) (F (band [] X))))
(define by-name X -> (inc (band [] X)))
(define caught X -> (trap-error (steps [[add 1]] X) (/. E (steps [] 0))))
(define counted X -> (do (set count (+ (value count) (band [] X))) (steps [[add 1]] X)))
(define later X -> (freeze (steps [[add 1]] X)))
(define apart X -> (map (/. Y (steps [[add 1]] Y)) X))
(define half X -> (* (band [] X) 0.5))

\\ -------------------- running them --------------------
(define job-for
  F -> (let _ (set anvil.*bundle-targets* [])
            _ (anvil.supercompile-fn F)
            T (hd (value anvil.*bundle-targets*))
         (if (hd (tl T)) (anvil.pf.job T) (error "~A was not changed" F))))

(define expect-proved
  F Loop -> (let Job (job-for F)
                 Out (anvil.pf.prove Job)
                 _ (if (= Loop (not (empty? (hd (tl (tl (tl Job))))))) ok (error "~A: expected ~A for a loop" F Loop))
              (if (= (hd Out) proved)
                  (do (output "PROVED ~A~%" F) Job)
                  (error "~A was not proved: ~A" F (hd (tl Out))))))

\\ Change [Name Before After Loops Defs] in one part, and see it refused.
(define refused
  Label Job Part Old New ->
    (let Wrong (in-part Part Old New Job)
         Out (if (= Wrong Job) (error "~A changes nothing" Label) (anvil.pf.prove Wrong))
      (if (= (hd Out) proved)
          (error "~A was proved" Label)
          (output "REFUSED ~A: ~A~%" Label (hd (tl Out))))))

(define in-part
  0 Old New [X | Xs] -> [(change Old New X) | Xs]
  N Old New [X | Xs] -> [X | (in-part (- N 1) Old New Xs)])
(define change
  any New _ -> New
  Old New Old -> New
  Old New [X | Xs] -> [(change Old New X) | (change Old New Xs)]
  _ _ X -> X)

(define body-of
  [_ _ [defun _ _ B] _ _] -> B)
\\ What the code adds 5 to.
(define sum-arg
  [+ 5 X] -> X
  [_ | Xs] -> (sum-arg-in Xs)
  _ -> none)
(define sum-arg-in
  [] -> none
  [X | Xs] -> (let A (sum-arg X) (if (= A none) (sum-arg-in Xs) A)))
(define param-of
  [_ _ [defun _ [P | _] _] _ _] -> P)
\\ The function that ANVIL added, and its definition.
(define added-to
  [_ _ _ [[_ New _] | _] Defs] -> (anvil.pf.defined-in New Defs))

(set after 2)
(set loops 3)
(set defs 4)

(define not-proved
  F Reason -> (let Out (anvil.pf.prove (job-for F))
                (if (= Out [unproved Reason])
                    (output "NOT PROVED ~A: ~A~%" F Reason)
                    (error "~A gave ~A" F Out))))

(let Band (expect-proved price-band false)
     _ (expect-proved cubic false)
     Greet (expect-proved greet false)
     To (expect-proved greet-to false)
     Total (expect-proved total false)
     Cond (expect-proved by-cond false)
     Dots (expect-proved dots true)
     Sevens (expect-proved sevens true)
     _ (expect-proved by-value false)
     _ (expect-proved by-name false)
     Caught (expect-proved caught false)
     Counted (expect-proved counted false)
     Fast (expect-proved fast-pipeline false)
     Loop (expect-proved run-loop true)
     X (param-of Loop)
     _ (refused wrong-number Band (value after) 50 51)
     _ (refused wrong-result Band (value after) 2 4)
     _ (refused calls-itself Band (value after) (body-of Band) [price-band (param-of Band)])
     _ (refused drops-output Cond (value after) (body-of Cond) 1)
     _ (refused reorders-output Greet (value after) (body-of Greet)
         (change 0 72 (change 72 105 (change 105 0 (body-of Greet)))))
     _ (refused more-output To (value after) (body-of To) [do [show-byte 72] (body-of To)])
     _ (refused wrong-sum Total (value after) 15 16)
     _ (refused no-handler Caught (value after) (body-of Caught) [+ (param-of Caught) 1])
     _ (refused no-global Counted (value after) (body-of Counted) [+ (param-of Counted) 1])
     _ (refused swaps-arguments Fast (value after) [+ 5 (sum-arg (body-of Fast))] [+ (sum-arg (body-of Fast)) 5])
     \\ Loops.
     _ (refused loop-wrong-end Loop (value defs) 2 1)
     _ (refused loop-wrong-step Loop (value defs) 3 4)
     _ (refused loop-wrong-start Loop (value after) 13 12)
     _ (refused loop-wrong-claim Loop (value loops) 3 4)
     _ (refused loop-no-output Dots (value defs) 46 47)
     Def (added-to Sevens)
     _ (refused loop-no-end Sevens (value defs) Def
         [defun (hd (tl Def)) (hd (tl (tl Def))) [(hd (tl Def)) | (hd (tl (tl Def)))]])
     \\ Right, but not within reach of the proof.
     _ (not-proved half "not supported: the number 0.5")
     _ (not-proved later "the two bodies end with different values, or with functions whose code differs")
     _ (not-proved apart "the two bodies run a call on different values")
  ok)

\\ -------------------- the theorems --------------------
\\ They rest on the kernel's rules and its three axioms alone.
(if (and (= (hol.axioms) [eta select infinity])
         (empty? (hol.thm-hyps (hol.thm replace-calls)))
         (empty? (hol.thm-hyps (hol.thm replace-all))))
    (output "AXIOMS ~A~%" (hol.axioms))
    (error "unexpected axioms: ~A" (hol.axioms)))

\\ What the proofs assume of the primitives holds for a small port.
(define for-values
  Name Atom Pair Exn Opaque Clo Frz ->
    (map (/. C [= [Name (hd C)] (hd (tl C))])
      [[[atom l] Atom] [[kcons a b] Pair] [[exn m] Exn] [[opaque n] Opaque]
       [[clo env x b] Clo] [[frz env b] Frz]]))
(hol.define cons-val.eqs (for-values cons-val false true false false false false))
(hol.define head-val.eqs (for-values head-val [atom l] a [exn m] [opaque n] [clo env x b] [frz env b]))
(hol.define tail-val.eqs (for-values tail-val [atom l] b [exn m] [opaque n] [clo env x b] [frz env b]))
(hol.define first-val.eqs [[= [first-val nil] [atom lnil]] [= [first-val [cons v vs]] v]])
(hol.define other-vals.eqs [[= [other-vals nil] nil] [= [other-vals [cons v vs]] vs]])
(hol.define small-port
  (anvil.pf.name-strings [[= [small-port p vs w]
      [pair [ok [if [= p "cons"] [kcons [first-val vs] [first-val [other-vals vs]]]
                [if [= p "hd"] [head-val [first-val vs]]
                [if [= p "tl"] [tail-val [first-val vs]]
                [if [= p "cons?"] [atom [lbool [cons-val [first-val vs]]]]
                    [atom [lbool [= [first-val [other-vals vs]] [first-val vs]]]]]]]]] w]]]))
(hol.define same-string [[= [same-string x y] [= y x]]])
(define both-ways
  [X Y] -> (hol.conj-intro
             (hol.eqf-intro (anvil.pf.differ (anvil.pf.str-tm X) (anvil.pf.str-tm Y)))
             (hol.eqf-intro (anvil.pf.differ (anvil.pf.str-tm Y) (anvil.pf.str-tm X)))))
(hol.save names-differ
  (hol.foldl (/. T P (hol.conj-intro (both-ways P) T)) (both-ways ["0" "5"])
    [["cons" "hd"] ["cons" "tl"] ["cons" "cons?"] ["cons" "="] ["hd" "tl"] ["hd" "cons?"]
     ["hd" "="] ["tl" "cons?"] ["tl" "="] ["cons?" "="]]))
(hol.theorem same-lit-same [! l m [= [same-lit same-string l m] [= [atom m] [atom l]]]]
  [(hol.intros [l m]) (hol.cases-on l) (hol.cases-on m) (hol.auto [same-string])])
(hol.theorem assumptions-hold
  (anvil.pf.name-strings [and [list-prims small-port same-string] [same-string "0" "0"] [~ [same-string "0" "5"]]])
  [(hol.simp [list-prims small-port names-differ same-lit-same same-string])])
(output "ASSUMPTIONS HOLD for a small port~%")
