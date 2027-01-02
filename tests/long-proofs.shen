\\ tests/long-proofs.shen
\\ Programs of hundreds of instructions are specialised whole and proved, and a
\\ change near the end of one is found.
\\ Run with build/prover, after tests/proof-checks.shen.

(define run-adds
  [] Acc -> Acc
  [[add N] | Rest] Acc -> (run-adds Rest (+ Acc N)))

\\ A stack machine. What it does next does not depend on how its tests came out.
(define show-byte N -> (write-byte N (value *stoutput*)))
(define low N -> (if (> N 100) 7 N))
(define run-stack
  [] [A | _] -> A
  [[push N] | R] St -> (run-stack R [N | St])
  [[mul] | R] [A B | St] -> (run-stack R [(low (* A B)) | St])
  [[dup] | R] [A | St] -> (run-stack R [A A | St])
  [[out N] | R] St -> (do (show-byte N) (run-stack R St))
  [[over N] | R] [A | St] -> (run-stack R [(if (> A 90) (- A N) A) | St]))
(anvil.allow-unfold [run-adds run-stack low])

(define repeat
  0 _ -> []
  N Xs -> (append Xs (repeat (- N 1) Xs)))
(define adds N -> (append (repeat (- N 2) [[add 1]]) [[add 1000] [add 2]]))
\\ Eight instructions each time, and then eight that are seen nowhere else.
(define stack-code
  N -> (append (repeat (- N 1) [[over 5] [out 46] [push 3] [mul] [dup] [mul] [push 2] [mul]])
               [[over 55] [out 47] [push 33] [mul] [dup] [mul] [push 22] [mul]]))

\\ Code for a list, and a function that runs a program.
(define listed
  [] -> []
  [X | Xs] -> [cons (listed X) (listed Xs)]
  X -> X)
(define runs
  F Run Code Arg -> (eval [define F (protect X) -> [Run (listed Code) Arg]]))

(define whole
  F Run Job -> (if (element? Run (anvil.pf.symbols (body-of Job) [])) (error "~A still calls ~A" F Run) Job))

(let _ (set anvil.*proof-seconds* 60)
     _ (runs long-adds run-adds (adds 300) (protect X))
     _ (runs long-stack run-stack (stack-code 20) [cons (protect X) []])
     Adds (whole long-adds run-adds (expect-proved long-adds false))
     Stack (whole long-stack run-stack (expect-proved long-stack false))
  (do (refused "a number near the end" Adds (value after) 1000 1001)
      (refused "a number lost near the end" Adds (value after) 1000 0)
      (refused "other output at the end" Stack (value after) 47 46)
      (refused "another number taken off" Stack (value after) 55 5)
      (refused "another factor at the end" Stack (value after) 22 2)))

\\ What follows a test is gone over once, for any result of it. That fails here:
\\ F is never 2 after it was 1. So the proof goes over it for each result.
(define by-hand
  Body Body2 -> (protect [by-hand [defun by-hand [X] Body] [defun by-hand [X] Body2] [] []]))
(let Job (by-hand (protect [let F [if [> X 0] 1 2] [if [= F 1] 3 4]])
                  (protect [let F [if [> X 0] [let One 1 One] 2] [if [= F 1] [if [= F 2] 9 3] 4]]))
     Out (anvil.pf.prove Job)
  (if (and (= (hd Out) proved) (= (value anvil.pf.*waste*) 0))
      (do (output "PROVED by-hand for each result~%")
          (refused "the wrong one of two results" Job (value after) 3 5))
      (error "by-hand: ~A" Out)))

\\ A sum that overflows is left for the program.
(let Job (by-hand [+ 1 [* 4611686018427387904 4]] [+ 1 [* 4611686018427387904 4]])
     Out (anvil.pf.prove Job)
  (if (= (hd Out) proved)
      (output "PROVED the same overflow in both~%")
      (error "overflow: ~A" Out)))
