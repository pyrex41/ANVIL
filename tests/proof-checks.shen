\\ tests/proof-checks.shen
\\ For tests of the proofs that forge runs: make a job, and see it proved or refused.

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
(define param-of
  [_ _ [defun _ [P | _] _] _ _] -> P)
(set after 2)
(set loops 3)
(set defs 4)
