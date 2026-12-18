\\ examples/auto-geo169.shen
\\ Automatically discovers e-graph congruence consequences, projective line-uniqueness
\\ case splits, and branch merges, prunes dead branches via backward DAG reachability,
\\ and certifies every surviving lemma through THORN with rewriting disabled.
\\ Run: anvil prove examples/auto-geo169.shen

(define geo169-base-incidences
  -> [[incident p3 a1a2] [incident p3 b1b2]
      [incident p1 a2a3] [incident p1 b2b3]
      [incident p2 a3a1] [incident p2 b3b1]
      [incident a1 a1a2] [incident a2 a1a2]
      [incident a2 a2a3] [incident a3 a2a3]
      [incident a3 a3a1] [incident a1 a3a1]
      [incident b1 b1b2] [incident b2 b1b2]
      [incident b2 b2b3] [incident b3 b2b3]
      [incident b3 b3b1] [incident b1 b3b1]
      [incident s s1] [incident a1 s1] [incident b1 s1]
      [incident s s2] [incident a2 s2] [incident b2 s2]
      [incident s s3] [incident a3 s3] [incident b3 s3]])

(define geo169-goal-triggers
  -> [[[a1 = a2]] [[b2 = b3]] [[b1 = b2]] [[p1 = p2]]
      [[incident a1 b2b3] [incident a2 b3b1] [incident a3 b1b2]]
      [[incident p3 a3a1] [incident p1 a3a1] [incident p2 a3a1]]
      [[incident p3 a1a2] [incident p1 a1a2] [incident p2 a1a2]]
      [[incident p3 a2a3] [incident p1 a2a3] [incident p2 a2a3]]
      [[incident p3 b1b2] [incident p1 b1b2] [incident p2 b1b2]]
      [[incident p3 b2b3] [incident p1 b2b3] [incident p2 b2b3]]
      [[incident p3 b3b1] [incident p1 b3b1] [incident p2 b3b1]]])

(define geo169-thorn-kb
  -> (append
       [[all x [x = x]]
        [all x [all y [[x = y] => [y = x]]]]
        [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]]
        [all x [all y [all z [[[x = y] & [incident y z]] => [incident x z]]]]]
        [all x [all y [all z [[[incident x y] & [y = z]] => [incident x z]]]]]
        [all z [all w [all x [all y
          [[[[[incident z x] & [incident z y]] & [incident w x]] & [incident w y]]
           => [[z = w] v [x = y]]]]]]]
        [all x [[[[incident p3 x] & [incident p1 x]] & [incident p2 x]] => goal]]
        [[[[incident a1 b2b3] & [incident a2 b3b1]] & [incident a3 b1b2]] => goal]
        [[a1 = a2] => goal] [[b2 = b3] => goal] [[b1 = b2] => goal]]
       (geo169-base-incidences)))

(define run-auto-geo169
  -> (do (plan.begin
           "Automated ANVIL E-Graph + Case-Split Planner -> THORN Verifier"
           false 8 (geo169-thorn-kb))
         (anvil.auto-prove-cases
           2
           [[incident a1 b2b3] [a1 = b2] [a1 = p3] [a3a1 = s3]]
           (geo169-base-incidences)
           (geo169-goal-triggers))
         (plan.save-transcript "auto-geo169-proof.txt")
         (output "Wrote auto-geo169-proof.txt~%")))

(run-auto-geo169)
