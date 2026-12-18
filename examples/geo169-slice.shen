\\ examples/geo169-slice.shen
\\ Reproduces the incremental explicit-equality & case-splitting proof pattern
\\ from GEO169 2-proof.txt with general rewriting disabled (thorn.*rewrite?* = false).
\\ Run: anvil prove examples/geo169-slice.shen

(define geo169-slice-axioms
  -> [\\ Explicit equality axioms (general rewriting is disabled)
      [all x [x = x]]
      [all x [all y [[x = y] => [y = x]]]]
      [all x [all y [all z [[[x = y] & [y = z]] => [x = z]]]]]
      [all x [all y [all z [[[x = y] & [incident y z]] => [incident x z]]]]]
      [all x [all y [all z [[[incident x y] & [y = z]] => [incident x z]]]]]

      \\ Projective incidence axioms used in GEO169+2
      [all x [all y [[incident x y] => [point x]]]]
      [all x [all y [[[point x] & [point y]] =>
                     [exists l [[incident x l] & [incident y l]]]]]]
      [all z [all w [all x [all y
        [[[[[incident z x] & [incident z y]] & [incident w x]] & [incident w y]]
         => [[z = w] v [x = y]]]]]]]

      \\ Configuration incidences for triangles (a1,a2,a3) and (b1,b2,b3), center s, axis (p1,p2,p3)
      [incident p3 a1a2] [incident p3 b1b2]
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
      [incident s s3] [incident a3 s3] [incident b3 s3]

      \\ Goal triggers (degeneracy or collinearity of p3, p1, p2)
      [all x [[[[incident p3 x] & [incident p1 x]] & [incident p2 x]] => goal]]
      [[[[incident a1 b2b3] & [incident a2 b3b1]] & [incident a3 b1b2]] => goal]
      [[a1 = a2] => goal] [[b2 = b3] => goal]])

(define run-geo169-slice
  -> (do (plan.begin
           "Use the kernel equality notation with general rewriting disabled; the supplied equality rules remain available."
           false 8 (geo169-slice-axioms))

         (plan.lemma "Verify reflexivity in explicit equality mode."
           [all z [z = z]])

         (plan.lemma "The three target points have the reflexivity or point types needed to join them."
           [[[point p3] & [point p1]] & [point p2]])

         (plan.add-axioms [[point p3] [point p1] [point p2]])

         (plan.lemma "If two target points coincide, a line joining the remaining points proves the goal."
           [[p1 = p2] => goal])

         (plan.lemma "Incidence consequence 4."
           [[a1 = b2] => [incident a1 b1b2]])

         (plan.lemma "Incidence consequence 7."
           [[a1 = b2] => [b2 = a1]])

         (plan.lemma "Incidence consequence 8."
           [[[a1 = b2] & [a1 = b3]] => [b2 = b3]])

         (plan.lemma "Incidence consequence 9."
           [[[a1 = b2] & [a1 = b3]] => goal])

         (plan.lemma "Incidence consequence 10."
           [[a1 = p3] => [p3 = a1]])

         (plan.lemma "Incidence consequence 11."
           [[a1 = p3] => [incident p3 a3a1]])

         (plan.lemma "Incidence consequence 12."
           [[a3a1 = b2b3] => [b2b3 = a3a1]])

         (plan.lemma "Incidence consequence 13."
           [[a3a1 = b2b3] => [incident p1 a3a1]])

         (plan.lemma "Incidence consequence 14."
           [[[a1 = p3] & [a3a1 = b2b3]] => goal])

         (plan.lemma "Incidence consequence 15."
           [[a3a1 = s3] => [s3 = a3a1]])

         (plan.lemma "Incidence consequence 16."
           [[a3a1 = s3] => [incident b3 a3a1]])

         (plan.lemma "Two common points force point coincidence or line coincidence."
           [[[incident a1 b2b3] & [a3a1 = s3]] => [[a1 = b3] v [a3a1 = b2b3]]])

         (plan.lemma "Close both alternatives of this geometric case."
           [[[[[incident a1 b2b3] & [a1 = b2]] & [a1 = p3]] & [a3a1 = s3]] => goal])

         (plan.save-transcript "geo169-slice-proof.txt")
         (output "Wrote geo169-slice-proof.txt~%")))

(run-geo169-slice)
