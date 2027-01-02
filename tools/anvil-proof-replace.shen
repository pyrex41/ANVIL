\\ Replacing a function by one that gives the same answers changes no program.
\\ Load anvil-proof-answer.shen first.

\\ fns and fns2 are the same functions, except that some have another body.
\\ Where d answers for the first body, d2 gives the same answer for the second.
(hol.define alike-calls
  [[= [alike-calls d d2 fns fns2]
      [! f [or [= [fns f] [fns2 f]]
               [? ps b b2 [and [= [fns f] [some [pair ps b]]]
                               [= [fns2 f] [some [pair ps b2]]]
                               [! vs s [==> [= [len ps] [len vs]]
                                            [more [d [zip ps vs] b s] [d2 [zip ps vs] b2 s]]]]]]]]]])
\\ The same for functions applied as values. Giving such a function some of its
\\ arguments makes a value with the rest of its code in it, so only functions
\\ of one parameter can have another body.
(hol.define alike-names
  [[= [alike-names d d2 apps apps2]
      [! f [or [= [apps f] [apps2 f]]
               [? p b b2 [and [= [apps f] [some [pair [cons p nil] b]]]
                              [= [apps2 f] [some [pair [cons p nil] b2]]]
                              [! v s [more [d [with p v empty-env] b s]
                                           [d2 [with p v empty-env] b2 s]]]]]]]]])

(hol.theorem names-cases
  [! f [==> [alike-names d d2 apps apps2]
            [! q [==> [==> [= [apps f] [apps2 f]] q]
                      [! p b b2 [==> [= [apps f] [some [pair [cons p nil] b]]]
                                     [= [apps2 f] [some [pair [cons p nil] b2]]]
                                     [! v s [more [d [with p v empty-env] b s]
                                                  [d2 [with p v empty-env] b2 s]]]
                                     q]]
                      q]]]]
  [(hol.intros [f re q h1 h2]) (hol.simp-at re [alike-names]) (hol.use-theorem r re [f])
   (hol.destruct r [same new])
   [cases [(hol.chain [])]
          [(hol.destruct new [p new]) (hol.destruct new [b new]) (hol.destruct new [b2 new])
           (hol.chain [])]]])
(hol.theorem calls-cases
  [! f [==> [alike-calls d d2 fns fns2]
            [! q [==> [==> [= [fns f] [fns2 f]] q]
                      [! ps b b2 [==> [= [fns f] [some [pair ps b]]]
                                      [= [fns2 f] [some [pair ps b2]]]
                                      [! vs s [==> [= [len ps] [len vs]]
                                                   [more [d [zip ps vs] b s] [d2 [zip ps vs] b2 s]]]]
                                      q]]
                      q]]]]
  [(hol.intros [f re q h1 h2]) (hol.simp-at re [alike-calls]) (hol.use-theorem r re [f])
   (hol.destruct r [same new])
   [cases [(hol.chain [])]
          [(hol.destruct new [ps new]) (hol.destruct new [b new]) (hol.destruct new [b2 new])
           (hol.chain [])]]])

(hol.theorem enter-alike
  [! f vs s [==> [deepens d d2] [alike-calls d d2 fns fns2]
                 [more [enter d [fns f] vs s] [enter d2 [fns2 f] vs s]]]]
  [(hol.intros [f vs s de re]) (hol.forward r (hol.thm calls-cases) [re])
   (hol.use-theorem r r [f]) (hol.apply r)
   [cases [(hol.intros [h]) (hol.simp []) (hol.chain [enter-more])]
          [(hol.intros [ps b b2 h1 h2 h3]) (hol.simp []) (hol.by-cases c [= [len ps] [len vs]])
           [cases [(hol.use-theorem h h3 [vs s]) (hol.drop h3) (hol.simp-at h []) (hol.simp [])]
                  [(hol.simp [])]]]]])
(hol.theorem perform-alike
  [! f v s [==> [deepens d d2] [alike-names d d2 apps apps2]
                [more [perform d [act-on apps f v] s] [perform d2 [act-on apps2 f v] s]]]]
  [(hol.intros [f v s de re]) (hol.cases-on f)
   (let Other [(hol.simp []) (hol.chain [deepens-use more-refl])]
     [cases [(hol.cases-on a1) (hol.simp [])
             (hol.forward r (hol.thm names-cases) [re])
             (hol.use-theorem r r [a1_p]) (hol.apply r)
             [cases [(hol.intros [h]) (hol.simp []) (hol.chain [perform-more])]
                    [(hol.intros [p b b2 h1 h2 h3]) (hol.simp [])]]]
            Other Other Other Other Other])])
(hol.theorem ev-alike
  [==> [deepens d d2] [alike-names d d2 apps apps2] [alike-calls d d2 fns fns2]
    [and [! e env s [more [ev port full apps fns d e env s] [ev port full apps2 fns2 d2 e env s]]]
         [! es env s [more [evs port full apps fns d es env s] [evs port full apps2 fns2 d2 es env s]]]]]
  [(hol.intros [de rn re]) (fn hol.induct) (hol.auto [])
   (hol.chain [then-more catch-more perform-alike open-frozen-more enter-alike branch-more more-refl])])

\\ Two systems are alike if their functions are, given that the calls they make
\\ are. So each body may be compared with the other in the system it goes into.
(hol.theorem one-way
  [! port full apps fns apps2 fns2
    [==> [! k [==> [! env e s [more [below port full apps fns k env e s] [answer port full apps2 fns2 env e s]]]
                   [alike-names [below port full apps fns k] [answer port full apps2 fns2] apps apps2]]]
         [! k [==> [! env e s [more [below port full apps fns k env e s] [answer port full apps2 fns2 env e s]]]
                   [alike-calls [below port full apps fns k] [answer port full apps2 fns2] fns fns2]]]
         [! k env e s [more [below port full apps fns k env e s] [answer port full apps2 fns2 env e s]]]]]
  [(hol.intros [port full apps fns apps2 fns2 hn hc]) (fn hol.induct)
   [cases
     [(hol.simp []) (hol.chain [more-timeout])]
     [(hol.intros [k ih env e s])
      (hol.have d [deepens [below port full apps fns k] [answer port full apps2 fns2]] [(hol.simp [deepens])])
      (hol.use-theorem rn hn [k]) (hol.use-theorem rc hc [k]) (hol.drop hn) (hol.drop hc)
      (hol.have n [alike-names [below port full apps fns k] [answer port full apps2 fns2] apps apps2] [(hol.chain [])])
      (hol.have c [alike-calls [below port full apps fns k] [answer port full apps2 fns2] fns fns2] [(hol.chain [])])
      (hol.drop rn) (hol.drop rc) (hol.drop ih)
      (hol.have w [more [ev port full apps fns [below port full apps fns k] e env s]
                        [ev port full apps2 fns2 [answer port full apps2 fns2] e env s]] [(hol.chain [ev-alike])])
      (hol.simp [eval-ev]) (hol.chain [more-trans answer-step])]]])

(hol.theorem same-names [! d d2 apps [alike-names d d2 apps apps]] [(hol.simp [alike-names])])
(hol.theorem names-there
  [! d d2 apps f p b b2
    [==> [= [apps f] [some [pair [cons p nil] b]]]
         [! v s [more [d [with p v empty-env] b s] [d2 [with p v empty-env] b2 s]]]
         [alike-names d d2 apps [update apps f [pair [cons p nil] b2]]]]]
  [(hol.intros [d d2 apps f p b b2 h m]) (hol.simp [alike-names update]) (hol.intros [g]) (hol.by-cases c [= g f])
   [cases [(fn hol.right) (hol.exists p) (hol.exists b) (hol.exists b2) (hol.simp [])]
          [(fn hol.left) (hol.simp [])]]])
(hol.theorem names-back
  [! d d2 apps f p b b2
    [==> [= [apps f] [some [pair [cons p nil] b]]]
         [! v s [more [d [with p v empty-env] b2 s] [d2 [with p v empty-env] b s]]]
         [alike-names d d2 [update apps f [pair [cons p nil] b2]] apps]]]
  [(hol.intros [d d2 apps f p b b2 h m]) (hol.simp [alike-names update]) (hol.intros [g]) (hol.by-cases c [= g f])
   [cases [(fn hol.right) (hol.exists p) (hol.exists b2) (hol.exists b) (hol.simp [])]
          [(fn hol.left) (hol.simp [])]]])
(hol.theorem calls-there
  [! d d2 fns f ps b b2
    [==> [= [fns f] [some [pair ps b]]]
         [! vs s [==> [= [len ps] [len vs]] [more [d [zip ps vs] b s] [d2 [zip ps vs] b2 s]]]]
         [alike-calls d d2 fns [update fns f [pair ps b2]]]]]
  [(hol.intros [d d2 fns f ps b b2 h m]) (hol.simp [alike-calls update]) (hol.intros [g]) (hol.by-cases c [= g f])
   [cases [(fn hol.right) (hol.exists ps) (hol.exists b) (hol.exists b2) (hol.simp [])]
          [(fn hol.left) (hol.simp [])]]])
(hol.theorem calls-back
  [! d d2 fns f ps b b2
    [==> [= [fns f] [some [pair ps b]]]
         [! vs s [==> [= [len ps] [len vs]] [more [d [zip ps vs] b2 s] [d2 [zip ps vs] b s]]]]
         [alike-calls d d2 [update fns f [pair ps b2]] fns]]]
  [(hol.intros [d d2 fns f ps b b2 h m]) (hol.simp [alike-calls update]) (hol.intros [g]) (hol.by-cases c [= g f])
   [cases [(fn hol.right) (hol.exists ps) (hol.exists b2) (hol.exists b) (hol.simp [])]
          [(fn hol.left) (hol.simp [])]]])

(hol.theorem through
  [! port full apps fns apps2 fns2 k env b b2 s
    [==> [! env e s [more [below port full apps fns k env e s] [answer port full apps2 fns2 env e s]]]
         [! k [more [below port full apps2 fns2 k env b s] [answer port full apps2 fns2 env b2 s]]]
         [more [below port full apps fns k env b s] [answer port full apps2 fns2 env b2 s]]]]
  [(hol.intros [port full apps fns apps2 fns2 k env b b2 s ih h])
   (hol.have a [more [answer port full apps2 fns2 env b s] [answer port full apps2 fns2 env b2 s]]
     [(hol.chain [answer-least])])
   (hol.use-theorem i ih [env b s]) (hol.drop ih) (hol.drop h) (hol.chain [more-trans])])

\\ [given ps r]: for any values of the parameters ps, r holds of their list.
(hol.define given.eqs
  [[= [given nil r] [r nil]]
   [= [given [cons p ps] r] [! v [given ps [lam vs [r [cons v vs]]]]]]])
(hol.theorem given-all
  [! ps r [==> [given ps r] [! vs [==> [= [len ps] [len vs]] [r vs]]]]]
  [(fn hol.induct)
   [cases
     [(hol.simp []) (hol.intros [r h vs]) (hol.cases-on vs) (hol.simp [])]
     [(hol.intros [p ps ih r]) (hol.simp []) (hol.intros [h vs]) (hol.cases-on vs) (hol.simp [])
      (hol.intros [e]) (hol.use-theorem h h [a1])
      (hol.use-theorem i ih [[lam ws [r [cons a1 ws]]]]) (hol.drop ih) (hol.simp-at i []) (hol.use-theorem i i [a2]) (hol.apply i) (hol.simp [])]]])

(define anvil.pf.new
  Ps Table -> [update Table f [pair Ps b2]])

\\ The code b of f is replaced by b2. Each gives the answers of the other, b2 in
\\ the new system and b in the old one. Then any expression, in any state, has
\\ the same answer in both: the same result and state, or no end. Applying the
\\ name of f as a value still runs b in both.
(hol.theorem replace-calls
  [! port full apps fns f ps b b2
    [==> [= [fns f] [some [pair ps b]]]
         [given ps [lam vs [! k s
           [more [below port full apps (anvil.pf.new ps fns) k [zip ps vs] b s]
                 [answer port full apps (anvil.pf.new ps fns) [zip ps vs] b2 s]]]]]
         [given ps [lam vs [! k s
           [more [below port full apps fns k [zip ps vs] b2 s]
                 [answer port full apps fns [zip ps vs] b s]]]]]
         [! env e s [= [answer port full apps (anvil.pf.new ps fns) env e s]
                       [answer port full apps fns env e s]]]]]
  [(hol.intros [port full apps fns f ps b b2 h new old env e s])
   (hol.use-theorem new1 given-all [ps [lam vs [! k s
      [more [below port full apps (anvil.pf.new ps fns) k [zip ps vs] b s] [answer port full apps (anvil.pf.new ps fns) [zip ps vs] b2 s]]]]])
   (hol.use-theorem old1 given-all [ps [lam vs [! k s
      [more [below port full apps fns k [zip ps vs] b2 s] [answer port full apps fns [zip ps vs] b s]]]]])
   (hol.have new2 [! vs k s [==> [= [len ps] [len vs]]
      [more [below port full apps (anvil.pf.new ps fns) k [zip ps vs] b s] [answer port full apps (anvil.pf.new ps fns) [zip ps vs] b2 s]]]]
     [(hol.drop old) (hol.drop old1) (hol.intros [vs k1 s1 e1]) (hol.apply new1) (hol.chain [])])
   (hol.have old2 [! vs k s [==> [= [len ps] [len vs]]
      [more [below port full apps fns k [zip ps vs] b2 s] [answer port full apps fns [zip ps vs] b s]]]]
     [(hol.drop new) (hol.drop new1) (hol.intros [vs k1 s1 e1]) (hol.apply old1) (hol.chain [])])
   (hol.drop new) (hol.drop new1) (hol.drop old) (hol.drop old1)
   (hol.use-theorem w1 one-way [port full apps fns apps (anvil.pf.new ps fns)])
   (hol.use-theorem w2 one-way [port full apps (anvil.pf.new ps fns) apps fns])
   (hol.have a [! k env e s [more [below port full apps fns k env e s]
                                  [answer port full apps (anvil.pf.new ps fns) env e s]]]
     [(hol.apply w1)
      [cases [(hol.chain [same-names])]
             [(hol.intros [k ih]) (hol.use-theorem c calls-there [[below port full apps fns k] [answer port full apps (anvil.pf.new ps fns)] fns f ps b b2]) (hol.apply c) (hol.chain [through])]]])
   (hol.have z [! k env e s [more [below port full apps (anvil.pf.new ps fns) k env e s]
                                  [answer port full apps fns env e s]]]
     [(hol.apply w2)
      [cases [(hol.chain [same-names])]
             [(hol.intros [k ih]) (hol.use-theorem c calls-back [[below port full apps (anvil.pf.new ps fns) k] [answer port full apps fns] fns f ps b b2]) (hol.apply c) (hol.chain [through])]]])
   (hol.drop new2) (hol.drop old2) (hol.drop w1) (hol.drop w2) (hol.apply same-answer) (hol.chain [])])

\\ The same where f has one parameter, and its name applied as a value runs the
\\ new code too.
(hol.theorem replace-all
  [! port full apps fns f p b b2
    [==> [= [apps f] [some [pair [cons p nil] b]]]
         [= [fns f] [some [pair [cons p nil] b]]]
         [! v k s [more [below port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) k [with p v empty-env] b s]
                        [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) [with p v empty-env] b2 s]]]
         [! v k s [more [below port full apps fns k [with p v empty-env] b2 s]
                        [answer port full apps fns [with p v empty-env] b s]]]
         [! env e s [= [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) env e s]
                       [answer port full apps fns env e s]]]]]
  [(hol.intros [port full apps fns f p b b2 ha h new old env e s])
   (hol.use-theorem w1 one-way [port full apps fns (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns)])
   (hol.use-theorem w2 one-way [port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) apps fns])
   (hol.have new1 [! vs k s [==> [= [len [cons p nil]] [len vs]]
         [more [below port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) k [zip [cons p nil] vs] b s]
               [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) [zip [cons p nil] vs] b2 s]]]]
     [(hol.drop old) (hol.intros [vs]) (hol.cases-on vs) (hol.simp []) (hol.cases-on a2) (hol.simp [])])
   (hol.have old1 [! vs k s [==> [= [len [cons p nil]] [len vs]]
         [more [below port full apps fns k [zip [cons p nil] vs] b2 s]
               [answer port full apps fns [zip [cons p nil] vs] b s]]]]
     [(hol.drop new) (hol.intros [vs]) (hol.cases-on vs) (hol.simp []) (hol.cases-on a2) (hol.simp [])])
   (hol.have a [! k env e s [more [below port full apps fns k env e s]
                                  [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) env e s]]]
     [(hol.drop old) (hol.drop old1) (hol.apply w1)
      [cases [(hol.drop new1) (hol.intros [k ih]) (hol.use-theorem c names-there [[below port full apps fns k] [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns)] apps f p b b2]) (hol.apply c) (hol.chain [through])]
             [(hol.drop new) (hol.intros [k ih]) (hol.use-theorem c calls-there [[below port full apps fns k] [answer port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns)] fns f [cons p nil] b b2]) (hol.apply c) (hol.chain [through])]]])
   (hol.have z [! k env e s [more [below port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) k env e s]
                                  [answer port full apps fns env e s]]]
     [(hol.drop new) (hol.drop new1) (hol.apply w2)
      [cases [(hol.drop old1) (hol.intros [k ih]) (hol.use-theorem c names-back [[below port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) k] [answer port full apps fns] apps f p b b2]) (hol.apply c) (hol.chain [through])]
             [(hol.drop old) (hol.intros [k ih]) (hol.use-theorem c calls-back [[below port full (anvil.pf.new [cons p nil] apps) (anvil.pf.new [cons p nil] fns) k] [answer port full apps fns] fns f [cons p nil] b b2]) (hol.apply c) (hol.chain [through])]]])
   (hol.drop new) (hol.drop old) (hol.drop new1) (hol.drop old1) (hol.drop w1) (hol.drop w2)
   (hol.apply same-answer) (hol.chain [])])

\\ Look a function up after f is replaced.
(hol.theorem update-same [! fns f v [= [[update fns f v] f] [some v]]]
  [(hol.simp [update])])
(hol.theorem update-other
  [! fns f v g w [==> [= [= g f] false] [= [fns g] [some w]] [= [[update fns f v] g] [some w]]]]
  [(hol.simp [update])])
