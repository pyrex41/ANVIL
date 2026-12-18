\\ examples/add-assoc.shen
\\ Reproduces the 3-stage Peano addition associativity proof transcript via plan.induct-nat.
\\ Run: anvil prove examples/add-assoc.shen

(define run-add-assoc
  -> (let Header (make-string
"ASSOCIATIVITY OF ADDITION~%Claim: (a + b) + x = a + (b + x), for every a, b and x.~%Induct on the last argument x. P(n) asserts the equality simultaneously for every a and b.")
          PeanoAxioms [[all x [[+ x 0] = x]]
                       [all x [all y [[+ x [succ y]] = [succ [+ x y]]]]]]
          \\ P(x) := forall a, b. (a + b) + x = a + (b + x)
          Px [all a [all b [[+ [+ a b] x] = [+ a [+ b x]]]]]
       (do (plan.begin Header true 10 PeanoAxioms)
           (plan.induct-nat
             x 0 succ Px
             (make-string "BASE CASE: n = 0.~%(a + b) + 0 = a + b = a + (b + 0).~%Both sides reduce by the defining zero axiom.")
             (make-string "INDUCTIVE STEP. Assume (a + b) + n = a + (b + n) for every a and b.~%For arbitrary a and b:~%  (a + b) + succ(n) = succ((a + b) + n)~%                    = succ(a + (b + n))~%                    = a + succ(b + n)~%                    = a + (b + succ(n)).~%The second equality uses the induction hypothesis; the others use the successor axiom.")
             (make-string "CONCLUSION BY MATHEMATICAL INDUCTION.~%The base case and the universal successor implication have now both been proved.~%Apply the type-checked induction instance to conclude P(x) for every natural number x."))
           (plan.save-transcript "add-associative-proof.txt")
           (output "Wrote add-associative-proof.txt~%"))))

(run-add-assoc)
