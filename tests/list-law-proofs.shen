\\ tests/list-law-proofs.shen
\\ Laws about proper lists, used behind a check: the proof covers both branches.
\\ Run with build/prover, after tests/proof-checks.shen, once
\\ (anvil.reset-theory) and (anvil.seed-list-laws) have been run.

(anvil.declare [assoc append])
(defverified rev
  [] -> []
  [X | Xs] -> (append (rev Xs) [X]))
(defverified onto
  [] Ys -> Ys
  [X | Xs] Ys -> [X | (onto Xs Ys)])
(defverified twice
  [] -> []
  [X | Xs] -> [X X | (twice Xs)])
(anvil.verify-law rev-append
  [all xs [all ys [[rev [append xs ys]] = [append [rev ys] [rev xs]]]]] [])
(anvil.verify-law rev-involutive [all xs [[rev [rev xs]] = xs]] [])
(anvil.verify-law onto-nil [all xs [[onto xs []] = xs]] [])
(anvil.verify-law twice-append
  [all xs [all ys [[append [twice xs] [twice ys]] = [twice [append xs ys]]]]] [])

(define frame F -> (let C (rev (rev F)) (if (= C F) (hd C) (error "frame corrupted"))))
(define ends Xs Ys -> [(hd (rev (rev Xs))) | (rev (rev Ys))])
(define copied Xs -> (append Xs []))
(define kept Xs -> (onto Xs []))
(define doubled Xs -> (append (twice Xs) (twice Xs)))
(define told Xs -> (do (show-byte 33) (rev (rev Xs))))
(define once Xs -> (rev Xs))

(define check-of
  [_ _ _ _ Defs] -> (hd (anvil.pf.checks Defs)))

(let Frame (expect-proved frame false)
     _ (expect-proved ends false)
     _ (expect-proved copied false)
     _ (expect-proved kept false)
     _ (expect-proved doubled false)
     _ (expect-proved told false)
     F (param-of Frame)
     Check (check-of Frame)
     Def (anvil.pf.defined-in Check (hd (tl (tl (tl (tl Frame))))))
     Rev (anvil.pf.defined-in rev (hd (tl (tl (tl (tl Frame))))))
     _ (refused law-no-check Frame (value after) (body-of Frame) [hd F])
     _ (refused law-wrong-result Frame (value after) [hd F] [tl F])
     _ (refused law-wrong-fallback Frame (value after) "frame corrupted" "no frame")
     _ (refused law-check-says-yes Frame (value defs) Def [defun Check (hd (tl (tl Def))) true])
     _ (refused law-check-stops-early Frame (value defs) [Check [tl (hd (hd (tl (tl Def))))]] true)
     _ (refused law-wrong-function Frame (value defs) Rev
         [defun rev [x] [if [cons? x] [rev [tl x]] x]])
     \\ A law that is false, as if THORN had proved it.
     Facts (value anvil.*list-facts*)
     _ (set anvil.*list-facts* [[[rev xs] xs [xs]] | Facts])
     _ (if (= unproved (hd (anvil.pf.prove [once [defun once [x] [rev x]] [defun once [x] [if [Check x] x [rev x]]] [] [Def Rev]])))
           (output "REFUSED a false law~%")
           (error "a false law was used"))
     _ (set anvil.*list-facts* Facts)
  ok)

