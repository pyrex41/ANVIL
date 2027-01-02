\\ KLambda and how it runs, for proofs that forge's output is right.
\\ The same model as verification/closed in github.com/pyrex41/yggdrasil, except
\\ that the functions reached by calling a name (fns) are kept apart from those
\\ reached by applying a symbol as a value (apps). In a real system both are
\\ the same table.

(hol.init-data)

\\ ------------------------------ KLambda ------------------------------

\\ `and`, `or` and `cond` are written with ifte. call names its function.
\\ thaw is the one application to no argument. match-fail is the kernel's
\\ call of shen.f-error with the name of the function that failed.
(hol.datatype [] [[lit [lnum string] [lstr string] [lbool bool] [lnil] [lsym string]]])

(hol.datatype []
  [[exp [quote lit]
        [local string]
        [prim string exps]
        [call string exps]
        [appl exp exp]
        [thaw exp]
        [ifte exp exp exp]
        [bind string exp exp]
        [lambda string exp]
        [freeze exp]
        [trap exp exp]
        [set string exp]
        [global string]
        [match-fail string]]
   [exps [no-exps] [exps-cons exp exps]]])

\\ opaque stands for anything a port keeps to itself, such as a stream.
(hol.datatype []
  [[val [atom lit]
        [kcons val val]
        [exn string]
        [opaque nat]
        [clo env string exp]
        [frz env exp]]
   [env [empty-env] [with string val env]]])

\\ stuck: the code is missing something it needs. No program can catch it.
\\ out: the run did something the guarantee excludes.
\\ timeout: the bound on nested calls was reached.
(hol.datatype ['a] [[res [ok 'a] [err val] [stuck] [out] [timeout]]])
(hol.datatype [] [[act [run-code env exp] [ret val] [bad]]])

(hol.define lens.eqs
  [[= [lens no-exps] 0]
   [= [lens [exps-cons e es]] [suc [lens es]]]])

(hol.define lookup.eqs
  [[= [lookup x empty-env] none]
   [= [lookup x [with y v env]] [if [= x y] [some v] [lookup x env]]]])

(hol.define dom.eqs
  [[= [dom empty-env] nil]
   [= [dom [with y v env]] [cons y [dom env]]]])

(hol.define curry.eqs
  [[= [curry nil b] b]
   [= [curry [cons p ps] b] [lambda p [curry ps b]]]])

(hol.define zip-first.eqs
  [[= [zip-first p rest nil] empty-env]
   [= [zip-first p rest [cons v vs]] [with p v [rest vs]]]])
(hol.define zip.eqs
  [[= [zip nil vs] empty-env]
   [= [zip [cons p ps] vs] [zip-first p [zip ps] vs]]])

\\ --- How a step goes on ---
\\ A computation is a result and a state. A state is the globals and the
\\ outside world. The world is any type: it holds the input still to be read
\\ and the output written.

(hol.define go.eqs
  [[= [go [ok v] s f] [f v s]]
   [= [go [err e] s f] [pair [err e] s]]
   [= [go stuck s f] [pair stuck s]]
   [= [go out s f] [pair out s]]
   [= [go timeout s f] [pair timeout s]]])
(hol.define then.eqs [[= [then [pair r s] f] [go r s f]]])

(hol.define rescue.eqs
  [[= [rescue [ok v] s f] [pair [ok v] s]]
   [= [rescue [err e] s f] [f e s]]
   [= [rescue stuck s f] [pair stuck s]]
   [= [rescue out s f] [pair out s]]
   [= [rescue timeout s f] [pair timeout s]]])
(hol.define catch.eqs [[= [catch [pair r s] f] [rescue r s f]]])

(hol.define found.eqs
  [[= [found none] stuck]
   [= [found [some v]] [ok v]]])

(hol.define update [[= [update t g v] [lam h [if [= h g] [some v] [t h]]]]])

\\ --- Applying values ---
\\ apps gives the parameters and body of each function there is. Applying a
\\ symbol looks up the function it names, as full Shen does.

(hol.define act-rest.eqs
  [[= [act-rest nil p b v] [run-code [with p v empty-env] b]]
   [= [act-rest [cons q ps] p b v] [ret [clo [with p v empty-env] q [curry ps b]]]]])
(hol.define act-params.eqs
  [[= [act-params nil b v] bad]
   [= [act-params [cons p ps] b v] [act-rest ps p b v]]])
(hol.define act-fn.eqs
  [[= [act-fn none v] bad]
   [= [act-fn [some d] v] [act-params [fst d] [snd d] v]]])
(hol.define act-lit.eqs
  [[= [act-lit [lsym f] apps v] [act-fn [apps f] v]]
   [= [act-lit [lnum n] apps v] bad]
   [= [act-lit [lstr n] apps v] bad]
   [= [act-lit [lbool b] apps v] bad]
   [= [act-lit lnil apps v] bad]])
(hol.define act-on.eqs
  [[= [act-on apps [clo env x b] v] [run-code [with x v env] b]]
   [= [act-on apps [atom l] v] [act-lit l apps v]]
   [= [act-on apps [kcons a b] v] bad]
   [= [act-on apps [exn m] v] bad]
   [= [act-on apps [opaque n] v] bad]
   [= [act-on apps [frz env b] v] bad]])

\\ deeper runs code one call further down.
(hol.define perform.eqs
  [[= [perform deeper [run-code env b] s] [deeper env b s]]
   [= [perform deeper [ret u] s] [pair [ok u] s]]
   [= [perform deeper bad s] [pair [err [exn "apply"]] s]]])

(hol.define enter.eqs
  [[= [enter deeper none vs s] [pair stuck s]]
   [= [enter deeper [some d] vs s]
      [if [= [len [fst d]] [len vs]]
          [deeper [zip [fst d] vs] [snd d] s]
          [pair stuck s]]]])

(hol.define open-frozen.eqs
  [[= [open-frozen deeper [frz env b] s] [deeper env b s]]
   [= [open-frozen deeper [atom l] s] [pair [err [exn "thaw"]] s]]
   [= [open-frozen deeper [kcons a b] s] [pair [err [exn "thaw"]] s]]
   [= [open-frozen deeper [exn m] s] [pair [err [exn "thaw"]] s]]
   [= [open-frozen deeper [opaque n] s] [pair [err [exn "thaw"]] s]]
   [= [open-frozen deeper [clo env x b] s] [pair [err [exn "thaw"]] s]]])

(hol.define branch-lit.eqs
  [[= [branch-lit [lbool b] f g s] [if b [f s] [g s]]]
   [= [branch-lit [lnum n] f g s] [pair [err [exn "if"]] s]]
   [= [branch-lit [lstr n] f g s] [pair [err [exn "if"]] s]]
   [= [branch-lit [lsym n] f g s] [pair [err [exn "if"]] s]]
   [= [branch-lit lnil f g s] [pair [err [exn "if"]] s]]])
(hol.define branch.eqs
  [[= [branch [atom l] f g s] [branch-lit l f g s]]
   [= [branch [kcons a b] f g s] [pair [err [exn "if"]] s]]
   [= [branch [exn m] f g s] [pair [err [exn "if"]] s]]
   [= [branch [opaque n] f g s] [pair [err [exn "if"]] s]]
   [= [branch [clo env x b] f g s] [pair [err [exn "if"]] s]]
   [= [branch [frz env b] f g s] [pair [err [exn "if"]] s]]])

\\ --- Evaluation ---
\\ port gives the primitives. In the full kernel a failed match inside the
\\ kernel prompts the user, which the guarantee excludes.

(hol.define ev.eqs
  [[= [ev port full apps fns deeper [quote l] env s] [pair [ok [atom l]] s]]
   [= [ev port full apps fns deeper [local x] env s] [pair [found [lookup x env]] s]]
   [= [ev port full apps fns deeper [prim p es] env s]
      [then [evs port full apps fns deeper es env s]
        [lam vs s1 [pair [fst [port p vs [snd s1]]]
                         [pair [fst s1] [snd [port p vs [snd s1]]]]]]]]
   [= [ev port full apps fns deeper [call f es] env s]
      [then [evs port full apps fns deeper es env s] [enter deeper [fns f]]]]
   [= [ev port full apps fns deeper [appl a b] env s]
      [then [ev port full apps fns deeper a env s]
        [lam f s1 [then [ev port full apps fns deeper b env s1]
          [lam v [perform deeper [act-on apps f v]]]]]]]
   [= [ev port full apps fns deeper [thaw a] env s]
      [then [ev port full apps fns deeper a env s] [open-frozen deeper]]]
   [= [ev port full apps fns deeper [ifte a b d] env s]
      [then [ev port full apps fns deeper a env s]
        [lam v [branch v [ev port full apps fns deeper b env] [ev port full apps fns deeper d env]]]]]
   [= [ev port full apps fns deeper [bind x a b] env s]
      [then [ev port full apps fns deeper a env s]
        [lam v [ev port full apps fns deeper b [with x v env]]]]]
   [= [ev port full apps fns deeper [lambda x b] env s] [pair [ok [clo env x b]] s]]
   [= [ev port full apps fns deeper [freeze b] env s] [pair [ok [frz env b]] s]]
   [= [ev port full apps fns deeper [trap a h] env s]
      [catch [ev port full apps fns deeper a env s]
        [lam e s1 [then [ev port full apps fns deeper h env s1]
          [lam f [perform deeper [act-on apps f e]]]]]]]
   [= [ev port full apps fns deeper [set g a] env s]
      [then [ev port full apps fns deeper a env s]
        [lam v s1 [pair [ok v] [pair [update [fst s1] g v] [snd s1]]]]]]
   [= [ev port full apps fns deeper [global g] env s] [pair [found [fst s g]] s]]
   [= [ev port full apps fns deeper [match-fail f] env s]
      [pair [if full out [err [exn f]]] s]]
   [= [evs port full apps fns deeper no-exps env s] [pair [ok nil] s]]
   [= [evs port full apps fns deeper [exps-cons e es] env s]
      [then [ev port full apps fns deeper e env s]
        [lam v s1 [then [evs port full apps fns deeper es env s1]
          [lam vs s2 [pair [ok [cons v vs]] s2]]]]]]])

\\ k bounds the nested calls.
(hol.define eval.eqs
  [[= [eval port full apps fns 0]
      [ev port full apps fns [lam env e s [pair timeout s]]]]
   [= [eval port full apps fns [suc k]]
      [ev port full apps fns [lam env e [eval port full apps fns k e env]]]]])

\\ -------------------- the bound does not matter --------------------

\\ more: unless m ran out of calls, m2 did the same.
(hol.define more [[= [more m m2] [==> [~ [= [fst m] timeout]] [= m2 m]]]])
(hol.define deepens
  [[= [deepens deeper deeper2]
      [! env e s [more [deeper env e s] [deeper2 env e s]]]]])

(hol.theorem more-refl [! m [more m m]] [(hol.simp [more])])
(hol.simp-always [(hol.thm more-refl)])
(hol.theorem go-more
  [! r s r2 s2 f f2
    [==> [more [pair r s] [pair r2 s2]] [! v s [more [f v s] [f2 v s]]]
         [more [go r s f] [go r2 s2 f2]]]]
  [(fn hol.induct) (hol.auto [more])])
(hol.theorem then-more
  [! m m2 f f2
    [==> [more m m2] [! v s [more [f v s] [f2 v s]]] [more [then m f] [then m2 f2]]]]
  [(hol.intros [m m2 f f2]) (hol.cases-on m) (hol.cases-on m2) (hol.simp []) (hol.chain [go-more])])
(hol.theorem rescue-more
  [! r s r2 s2 f f2
    [==> [more [pair r s] [pair r2 s2]] [! v s [more [f v s] [f2 v s]]]
         [more [rescue r s f] [rescue r2 s2 f2]]]]
  [(fn hol.induct) (hol.auto [more])])
(hol.theorem catch-more
  [! m m2 f f2
    [==> [more m m2] [! v s [more [f v s] [f2 v s]]] [more [catch m f] [catch m2 f2]]]]
  [(hol.intros [m m2 f f2]) (hol.cases-on m) (hol.cases-on m2) (hol.simp []) (hol.chain [rescue-more])])

(hol.theorem deepens-use
  [! env e s [==> [deepens deeper deeper2] [more [deeper env e s] [deeper2 env e s]]]]
  [(hol.intros [env e s h]) (hol.simp-at h [deepens]) (hol.simp [])])
(hol.theorem perform-more
  [! a s [==> [deepens deeper deeper2] [more [perform deeper a s] [perform deeper2 a s]]]]
  [(fn hol.induct) (hol.auto []) (hol.chain [deepens-use more-refl])])
(hol.theorem open-frozen-more
  [! f s [==> [deepens deeper deeper2] [more [open-frozen deeper f s] [open-frozen deeper2 f s]]]]
  [(fn hol.induct) (hol.auto []) (hol.chain [deepens-use more-refl])])
(hol.theorem enter-more
  [! d vs s [==> [deepens deeper deeper2] [more [enter deeper d vs s] [enter deeper2 d vs s]]]]
  [(fn hol.induct) (hol.auto []) (hol.chain [deepens-use more-refl])])
(hol.theorem branch-more
  [! v f g f2 g2 s
    [==> [more [f s] [f2 s]] [more [g s] [g2 s]] [more [branch v f g s] [branch v f2 g2 s]]]]
  [(fn hol.induct) (hol.auto []) (hol.cases-on a1) (hol.auto [])])

(hol.theorem ev-more
  [==> [deepens deeper deeper2]
    [and [! e env s [more [ev port full apps fns deeper e env s] [ev port full apps fns deeper2 e env s]]]
         [! es env s [more [evs port full apps fns deeper es env s] [evs port full apps fns deeper2 es env s]]]]]
  [(hol.intros [d]) (fn hol.induct) (hol.auto [])
   (hol.chain [then-more catch-more perform-more open-frozen-more enter-more branch-more more-refl])])

(hol.theorem start-deepens [! d [deepens [lam env e [pair timeout]] d]] [(hol.simp [deepens more])])
(hol.theorem add-0 [! a [= [+ a 0] a]] [(fn hol.induct) (hol.auto [])])
(hol.theorem add-suc [! a b [= [+ a [suc b]] [suc [+ a b]]]] [(fn hol.induct) (hol.auto [])])
(hol.theorem add-swap [! a b [= [+ a b] [+ b a]]] [(fn hol.induct) (hol.auto [add-0 add-suc])])
(hol.theorem deeper-eval
  [! k j [deepens [lam env e [eval port full apps fns k e env]] [lam env e [eval port full apps fns [+ k j] e env]]]]
  [(fn hol.induct)
   [cases
     [(hol.intros [j]) (hol.cases-on j) (hol.simp [deepens]) (hol.chain [ev-more start-deepens])]
     [(hol.intros [k ih j]) (hol.simp [deepens]) (hol.intros [env e s]) (hol.chain [ev-more])]]])

\\ A run that ends gives the same answer with every larger bound, so two
\\ bounds that both let it end give the same answer.
(hol.theorem more-calls
  [! k j e env s [==> [~ [= [fst [eval port full apps fns k e env s]] timeout]]
                      [= [eval port full apps fns [+ k j] e env s] [eval port full apps fns k e env s]]]]
  [(hol.intros [k j e env s h]) (hol.note d (hol.thm deeper-eval)) (hol.simp-at d [deepens more])
   (hol.simp [])])
(hol.theorem one-answer
  [! k j e env s [==> [~ [= [fst [eval port full apps fns k e env s]] timeout]]
                      [~ [= [fst [eval port full apps fns j e env s]] timeout]]
                      [= [eval port full apps fns k e env s] [eval port full apps fns j e env s]]]]
  [(hol.intros [k j e env s h1 h2])
   (hol.have a [= [eval port full apps fns [+ k j] e env s] [eval port full apps fns k e env s]] [(hol.chain [more-calls])])
   (hol.have b [= [eval port full apps fns [+ j k] e env s] [eval port full apps fns j e env s]] [(hol.chain [more-calls])])
   (hol.have c [= [+ k j] [+ j k]] [(hol.chain [add-swap])])
   (hol.simp-at a []) (hol.simp [])])
