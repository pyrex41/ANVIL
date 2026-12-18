\\ 1st Futamura projection + verified algebraic law via ANVIL.
\\ Run: anvil forge --closed --print-kl examples/futamura.shen -e app-main -o futamura-app fast-pipeline run-loop

(anvil.allow-unfold [run-prog lookup scale-add exec-loop])

(define lookup
  K [[K Val] | _] -> Val
  K [_ | Rest]    -> (lookup K Rest)
  _ []            -> 0)

(defverified scale-add
  0 X -> X
  N X -> (+ N X))

(anvil.fuzz-law scale-zero-fuzz [[x int]] [[scale-add 0 x] = x] 1 100)
(anvil.verify-law scale-zero [all x [[scale-add 0 x] = x]] [])

\\ Straight-line DSL interpreter specialized to a fixed instruction list
(define run-prog
  [] Acc _ -> Acc
  [[add-const N] | Rest] Acc Env -> (run-prog Rest (scale-add N Acc) Env)
  [[add-var Key] | Rest] Acc Env -> (run-prog Rest (+ (lookup Key Env) Acc) Env))

(define fast-pipeline
  X -> (run-prog [[add-const 0] [add-var price] [add-const 5]] 0 [[tax 2] [price X]]))

\\ Looping DSL interpreter specialized into a native tail-recursive loop via MSG + folding
(define exec-loop
  [] Acc _ -> Acc
  [[add K] | Rest] Acc N -> (exec-loop Rest (+ Acc K) N)
  [[repeat Step] | Rest] Acc N ->
    (if (= N 0)
        (exec-loop Rest Acc 0)
        (exec-loop [[repeat Step] | Rest] (+ Acc Step) (- N 1))))

(define run-loop
  N -> (exec-loop [[add 10] [repeat 3] [add 2]] 0 N))

(define app-main
  -> (output "pipeline=~S loop=~S~%" (fast-pipeline 37) (run-loop 4)))
