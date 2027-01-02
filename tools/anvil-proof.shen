\\ Prove that each function forge specialises still gives the same answers.
\\ Load the other anvil-proof-*.shen files first. docs/forge-proofs.md says what
\\ is proved and what is trusted. Of this file, the translation of KLambda
\\ (anvil.pf.kl), the choice of definitions (anvil.pf.defined-in) and the check
\\ of the finished theorem (anvil.pf.finish) are trusted.

\\ -------------------- from KLambda to the model --------------------
\\ The term for KLambda code, as lists with strings. Scope has the variables.

(set anvil.pf.*prims*
  [[+ 2] [- 2] [* 2] [/ 2] [< 2] [> 2] [<= 2] [>= 2] [= 2] [cons 2] [hd 1] [tl 1]
   [cons? 1] [number? 1] [string? 1] [cn 2] [pos 2] [tlstr 1] [str 1]
   [string->n 1] [n->string 1] [simple-error 1] [error-to-string 1]
   [read-byte 1] [write-byte 2]])

(define anvil.pf.kl
  [] _ -> [quote lnil]
  true _ -> [quote [lbool true]]
  false _ -> [quote [lbool false]]
  X _ -> [quote [lnum (anvil.pf.number X)]]  where (number? X)
  X _ -> [quote [lstr X]]  where (string? X)
  X Scope -> (if (element? X Scope) [local (str X)] [quote [lsym (str X)]])  where (symbol? X)
  [F | Args] Scope -> (anvil.pf.kl-form F Args Scope)
    where (and (symbol? F) (not (element? F Scope)))
  [[F | Xs]] Scope -> [thaw (anvil.pf.kl [F | Xs] Scope)]
  [F] Scope -> [thaw (anvil.pf.kl F Scope)]  where (symbol? F)
  [F | Args] Scope -> (anvil.pf.kl-apply (anvil.pf.kl F Scope) Args Scope)
    where (or (symbol? F) (cons? F))
  X _ -> (anvil.pf.unsupported "a constant that is not a number, string, symbol or list"))

(define anvil.pf.unsupported
  What -> (error "not supported: ~A" What))

\\ Different numbers must be written differently.
(define anvil.pf.number
  N -> (let S (str N)
         (if (and (integer? N) (trap-error (= N (hd (read-from-string S))) (/. E false)))
             S
             (anvil.pf.unsupported (cn "the number " S)))))

(define anvil.pf.kl-apply
  F [] _ -> F
  F [X | Xs] Scope -> (anvil.pf.kl-apply [appl F (anvil.pf.kl X Scope)] Xs Scope))

(define anvil.pf.kl-form
  protect [X] _ -> [quote [lsym (str X)]]  where (symbol? X)
  lambda [X B] Scope -> [lambda (str X) (anvil.pf.kl B [X | Scope])]
  let [X V B] Scope -> [bind (str X) (anvil.pf.kl V Scope) (anvil.pf.kl B [X | Scope])]
  if [A B C] Scope -> [ifte (anvil.pf.kl A Scope) (anvil.pf.kl B Scope) (anvil.pf.kl C Scope)]
  and [A B] Scope -> [ifte (anvil.pf.kl A Scope) (anvil.pf.kl-test B Scope) [quote [lbool false]]]
  or [A B] Scope -> [ifte (anvil.pf.kl A Scope) [quote [lbool true]] (anvil.pf.kl-test B Scope)]
  cond Cases Scope -> (anvil.pf.kl-cond Cases Scope)
  freeze [X] Scope -> [freeze (anvil.pf.kl X Scope)]
  trap-error [X H] Scope -> [trap (anvil.pf.kl X Scope) (anvil.pf.kl H Scope)]
  type [X _] Scope -> (anvil.pf.kl X Scope)
  set [X V] Scope -> [set (str X) (anvil.pf.kl V Scope)]  where (anvil.pf.name? X Scope)
  value [X] Scope -> [global (str X)]  where (anvil.pf.name? X Scope)
  shen.f-error [X] Scope -> [match-fail (str X)]  where (anvil.pf.name? X Scope)
  \\ A function as a value: applying it applies its name.
  fn [X] Scope -> [lambda "x" [appl [quote [lsym (str X)]] [local "x"]]]
    where (and (anvil.pf.name? X Scope) (> (arity X) 0))
  F Args Scope -> (anvil.pf.unsupported (make-string "~A inside a function" F))
    where (element? F [defun protect lambda let if and or freeze trap-error type])
  F Args Scope ->
    (let Wants (assoc F (value anvil.pf.*prims*))
         N (if (empty? Wants) (arity F) (hd (tl Wants)))
         Es (anvil.pf.kl-all Args Scope)
      (cases (not (or (= N -1) (= N (length Args))))
             (anvil.pf.unsupported (make-string "~A applied to ~A of its ~A arguments" F (length Args) N))
             (empty? Wants) [call (str F) Es]
             true [prim (str F) Es])))

(define anvil.pf.name?
  X Scope -> (and (symbol? X) (not (element? X Scope))))

\\ The last part of `and` and `or` must be a boolean too.
(define anvil.pf.kl-test
  X Scope -> [ifte (anvil.pf.kl X Scope) [quote [lbool true]] [quote [lbool false]]])

(define anvil.pf.kl-cond
  [] _ -> [prim "simple-error" [exps-cons [quote [lstr "cond"]] no-exps]]
  [[true X] | _] Scope -> (anvil.pf.kl X Scope)
  [[A X] | Cases] Scope -> [ifte (anvil.pf.kl A Scope) (anvil.pf.kl X Scope) (anvil.pf.kl-cond Cases Scope)])

(define anvil.pf.kl-all
  [] _ -> no-exps
  [X | Xs] Scope -> [exps-cons (anvil.pf.kl X Scope) (anvil.pf.kl-all Xs Scope)])

\\ A function as [Name Params Body] with strings, from its defun.
(define anvil.pf.kl-defun
  [defun F Params Body] -> [(str F) (map (fn str) Params) (anvil.pf.kl Body Params)])

\\ -------------------- what forge hands over --------------------
\\ A job is [Name Before After Loops Defs]. It is made as soon as a function has
\\ been specialised, since the functions it calls may be replaced later.
\\ Loops are ANVIL's [Call NewFunction Params] and Defs the functions in reach.

(define anvil.pf.job
  [F _ Before After Added Loops _] ->
    [F Before After Loops (anvil.pf.reach (anvil.pf.callees After (anvil.pf.callees Before []))
                                          [Before | Added] [])])

(define anvil.pf.reach
  [] _ Defs -> Defs
  [F | Fs] Given Defs -> (anvil.pf.reach Fs Given Defs)  where (anvil.pf.has? F Defs)
  [F | Fs] Given Defs ->
    (let Def (anvil.pf.defined-in F Given)
      (if (empty? Def)
          (anvil.pf.reach Fs Given Defs)
          (anvil.pf.reach (anvil.pf.callees Def Fs) Given [Def | Defs]))))

(define anvil.pf.has?
  _ [] -> false
  F [[defun F | _] | _] -> true
  F [_ | Defs] -> (anvil.pf.has? F Defs))

\\ The definition of F, or [] if F is to count as unknown. Given goes first. Of
\\ the kernel's functions only these four are known, as the kernel has them.
(define anvil.pf.defined-in
  F [[defun F | Def] | _] -> [defun F | Def]
  F [_ | Defs] -> (anvil.pf.defined-in F Defs)
  do [] -> (protect [defun do [X Y] Y])
  not [] -> (protect [defun not [X] [if X false true]])
  empty? [] -> (protect [defun empty? [X] [cond [[= [] X] true] [true false]]])
  append [] -> (protect [defun append [X Y] [cond [[= [] X] Y]
                                                  [[cons? X] [cons [hd X] [append [tl X] Y]]]
                                                  [true [simple-error "attempt to append a non-list"]]]])
  F [] -> (if (anvil.user-defun? F) (ps F) []))

(define anvil.pf.callees
  [defun _ _ Body] Fs -> (anvil.pf.symbols Body Fs))
\\ Every symbol that stands first in a list. Too many do no harm.
(define anvil.pf.symbols
  [X | Xs] Fs -> (anvil.pf.symbols-each [X | Xs] (if (symbol? X) (adjoin X Fs) Fs))
  _ Fs -> Fs)
(define anvil.pf.symbols-each
  [X | Xs] Fs -> (anvil.pf.symbols-each Xs (anvil.pf.symbols X Fs))
  _ Fs -> Fs)

\\ -------------------- the proof --------------------
\\ Prove a job: [proved Theorem] or [unproved Reason].
(define anvil.pf.prove
  Job -> (let First (anvil.pf.attempt (freeze (anvil.pf.match-start)) Job)
            (if (and (= (hd First) unproved) (value anvil.pf.*joined*))
                (let Second (anvil.pf.attempt (freeze (anvil.pf.match-again)) Job)
                  (if (= (hd Second) proved) Second First))
                First)))
(define anvil.pf.attempt
  Start Job -> (trap-error (do (thaw Start) [proved (anvil.pf.theorem Job)])
                           (/. E [unproved (error-to-string E)])))

(define anvil.pf.theorem
  [Name Before After Loops Defs] ->
    (let D1 (anvil.pf.kl-defun Before)
         D2 (anvil.pf.kl-defun After)
         Ps (hd (tl D1))
         _ (if (= Ps (hd (tl D2))) ok (error "its parameters changed"))
         One (= (length Ps) 1)
         _ (set anvil.pf.*most-calls* (+ 64 (anvil.code-size [D1 D2])))
         Known [D1 | (anvil.pf.kl-known (anvil.pf.without Name Defs))]
         Port [var port (anvil.pf.run-port-type)]
         Fns [var fns (anvil.pf.table-type)]
         Apps [var apps (anvil.pf.table-type)]
         F (anvil.pf.str-tm (hd D1))
         B (anvil.pf.exp (hd (tl (tl D1))))
         B2 (anvil.pf.exp (hd (tl (tl D2))))
         New (anvil.pf.entry Ps B2)
         Fns2 (hol.const-app update [Fns F New])
         Apps2 (if One (hol.const-app update [Apps F New]) Apps)
         \\ The same functions are reached by applying their names.
         Named (map (/. D (hol.r-assume (anvil.pf.defined Apps D))) (if One Known (tl Known)))
         Given (append Named (map (/. D (hol.r-assume (anvil.pf.defined Fns D))) Known))
         \\ The new system under short names, and why each function is in it.
         NewFns [var new-fns (anvil.pf.table-type)]
         NewApps (if One [var new-apps (anvil.pf.table-type)] Apps)
         In2 (append (anvil.pf.after Fns NewFns F New [D2 | (tl Known)])
                     (if One
                         (anvil.pf.after Apps NewApps F New [D2 | (tl Known)])
                         (map (/. Th [(hol.thm-concl Th) Th]) Named)))
         Prims (hol.r-eq-mp (hol.thm list-prims)
                 (hol.r-assume (hol.fm [list-prims Port [: numeq [string -> [string -> bool]]]])))
         Checks (anvil.pf.checks Defs)
         Values (if (empty? Checks) [] [(hol.r-assume (hol.fm [value-prims Port]))])
         Prims2 [Prims | (map (/. Th (hol.r-eq-mp (hol.thm value-prims) Th)) Values)]
         Args (map (/. P [var (intern (cn "a-" P)) val]) Ps)
         Main [Args [called (anvil.pf.env Ps Args) B] [called (anvil.pf.env Ps Args) B2]]
         Rules (anvil.pf.run-rules (append Prims2 Given))
         Rules2 (anvil.pf.run-rules (append Prims2 (map (/. I (hol.r-assume (hd I))) In2)))
         _ (if (empty? Checks)
               ok
               (anvil.pf.list-start Rules [(hol.r-assume (hol.fm [list-prims Port [: numeq [string -> [string -> bool]]]])) (hd Values)]
                 [Port Apps Fns] Known Checks [[Fns NewFns] | (if One [[Apps NewApps]] [])]))
         Used (anvil.pf.loops Loops (anvil.pf.called-in Known [D2]))
         Pairs [Main | (map (anvil.pf.loop Rules [Port Apps Fns] Known) Used)]
         There (anvil.pf.put-in [[NewFns Fns2] | (if One [[NewApps Apps2]] [])] In2
                 (anvil.pf.by-calls Rules2 [Port NewApps NewFns] first Pairs))
         Back (anvil.pf.by-calls Rules [Port Apps Fns] second (map (fn anvil.pf.turn) Pairs))
         Full [var full bool]
         Here (hol.r-assume (anvil.pf.defined Fns D1))
         Th (if One
                (anvil.pf.use replace-all [Port Full Apps Fns F (anvil.pf.str-tm (hd Ps)) B B2]
                  [(hol.r-assume (anvil.pf.defined Apps D1)) Here There Back])
                (let Rule (hol.beta-thm (hol.specialise [Port Full Apps Fns F (anvil.pf.str-list Ps) B B2] (hol.thm replace-calls)))
                     Rule1 (hol.r-mp Rule Here)
                     Rule2 (hol.r-mp Rule1 (anvil.pf.given Rule1 There))
                  (hol.r-mp Rule2 (anvil.pf.given Rule2 Back))))
         New1 (anvil.pf.entry Ps (anvil.pf.exp-term (hd (tl (tl D2)))))
      (anvil.pf.finish (anvil.pf.spell-out-thm Th) Known
        [answer Port Full (if One (hol.const-app update [Apps F New1]) Apps) (hol.const-app update [Fns F New1])]
        [answer Port Full Apps Fns])))

\\ More nested calls than this need a loop. Code that holds a program makes
\\ calls for each of its instructions.
(set anvil.pf.*most-calls* 64)

\\ The theorem says that every expression has the same answer in both systems.
\\ It may assume only how the list primitives work, that the functions in reach
\\ are defined, and facts about particular numbers. The last are returned too.
(define anvil.pf.finish
  Th Known New Old ->
    (let Goal (hol.fm [! env e s [= (append New [env e s]) (append Old [env e s])]])
         _ (if (hol.alpha-eq? Goal (hol.thm-concl Th)) ok (error "the proof shows something else"))
         _ (if (= (hol.axioms) [eta select infinity]) ok (error "axioms were added: ~A" (hol.axioms)))
         Said (append (map (/. D (anvil.pf.defined-in-full [var fns (anvil.pf.table-type)] D)) Known)
                      (map (/. D (anvil.pf.defined-in-full [var apps (anvil.pf.table-type)] D)) Known))
      [Th (anvil.pf.number-facts (hol.thm-hyps Th) Said)]))

(define anvil.pf.table-type
  -> [fun string [opt [prod [list string] exp]]])

(define anvil.pf.number-facts
  [] _ -> []
  [[app [app [const list-prims _] _] _] | Hs] Said -> (anvil.pf.number-facts Hs Said)
  [[app [const value-prims _] _] | Hs] Said -> (anvil.pf.number-facts Hs Said)
  [H | Hs] Said -> (anvil.pf.number-facts Hs Said)  where (anvil.pf.said? H Said)
  [H | Hs] Said -> [(anvil.pf.number-fact H) | (anvil.pf.number-facts Hs Said)])

(define anvil.pf.said?
  _ [] -> false
  H [X | Xs] -> (or (hol.alpha-eq? H X) (anvil.pf.said? H Xs)))

(define anvil.pf.number-fact
  [app [const ~ _] [app [app [var numeq _] A] B]] ->
    (make-string "~A /= ~A" (anvil.pf.text A) (anvil.pf.text B))
  [app [app [var numeq _] A] B] -> (make-string "~A = ~A" (anvil.pf.text A) (anvil.pf.text B))
  [app [const ! _] [abs w _ [app [app _ [app [app [app [var port _] Op] As] _]] [app [app _ R] _]]]] ->
    (let Xs (anvil.pf.texts As)
      (make-string "~A ~A ~A is ~A" (hd Xs) (anvil.pf.text Op) (hd (tl Xs)) (anvil.pf.texts R)))
  H -> (error "the proof assumes something else: ~A" (hol.show H)))

(define anvil.pf.text
  [const N _] -> (get N anvil.pf.string))

(define anvil.pf.texts
  [app [const lnum _] A] -> (anvil.pf.text A)
  [app [const lbool _] [const B _]] -> B
  [app [app [const cons _] X] Xs] -> [(anvil.pf.texts X) | (anvil.pf.texts Xs)]
  [app _ X] -> (anvil.pf.texts X)
  _ -> [])

\\ A function in reach that the model has no words for counts as unknown.
(define anvil.pf.kl-known
  [] -> []
  [D | Ds] -> (let K (trap-error (anvil.pf.kl-defun D) (/. E none))
                (if (= K none) (anvil.pf.kl-known Ds) [K | (anvil.pf.kl-known Ds)])))

(define anvil.pf.without
  _ [] -> []
  F [[defun F | _] | Ds] -> (anvil.pf.without F Ds)
  F [D | Ds] -> [D | (anvil.pf.without F Ds)])

\\ The premise of Rule, which says with `given` what Th says.
(define anvil.pf.given
  Rule Th ->
    (let Goal (hd (hol.dest-imp (hol.thm-concl Rule)))
         Open (hol.simp-conv (hol.simpset (map (fn hol.thm) [given.eqs zip.eqs zip-first.eqs])) Goal)
      (if (hol.alpha-eq? (hol.rhs Open) (hol.thm-concl Th))
          (hol.r-eq-mp (hol.hol-sym Open) Th)
          (error "the proof shows something else"))))

\\ A function other than F keeps its definition when F is replaced.
(define anvil.pf.still
  Table F New [G Ps E] ->
    (anvil.pf.use update-other [Table F New (anvil.pf.str-tm G) (anvil.pf.entry Ps (anvil.pf.exp E))]
         [(hol.eqf-intro (anvil.pf.differ (anvil.pf.str-tm G) F)) (hol.r-assume (anvil.pf.defined Table [G Ps E]))]))

\\ What New says of each function once it is Table with a new F, and a proof of
\\ that for the Table it stands for.
(define anvil.pf.after
  Table NewTable F New [D2 | Ds] ->
    [[(anvil.pf.defined NewTable D2) (anvil.pf.use update-same [Table F New] [])]
     | (map (/. D [(anvil.pf.defined NewTable D) (anvil.pf.still Table F New D)]) Ds)])

\\ Put the terms of Subs for the variables in Th, and drop the assumptions in
\\ Ins, which then have proofs.
(define anvil.pf.put-in
  Subs Ins Th ->
    (let Ins1 (hol.filter-list (/. I (anvil.pf.said? (hd I) (hol.thm-hyps Th))) Ins)
         Out (hol.foldl (/. T I (hol.r-disch (hd I) T)) Th Ins1)
         All (hol.foldl (/. T Sub (hol.forall-intro (hd Sub) T)) Out Subs)
         Some (hol.specialise (reverse (map (/. Sub (hd (tl Sub))) Subs)) All)
      (hol.foldl (/. T I (hol.r-mp T (hd (tl I)))) Some (reverse Ins1))))

\\ --- Loops ---
\\ [Vars Run Run2] is a run of the original and one of the new code, for any
\\ values of Vars. A run is [called Env Body], the call of a function, or
\\ [code Env Body], code that is run in place. ANVIL says that its new function
\\ gives what Call gives. The proof fails if that is wrong.

\\ Those of the loops whose function the new code can reach.
(define anvil.pf.loops
  [] _ -> []
  [[Call New Ps] | Ls] Reached ->
    [[Call New Ps] | (anvil.pf.loops Ls Reached)]  where (element? (str New) Reached)
  [_ | Ls] Reached -> (anvil.pf.loops Ls Reached))

(define anvil.pf.called-in
  Known Ds -> (anvil.pf.called-from Known (anvil.pf.calls Ds []) []))
(define anvil.pf.called-from
  _ [] Seen -> Seen
  Known [F | Fs] Seen -> (anvil.pf.called-from Known Fs Seen)  where (element? F Seen)
  Known [F | Fs] Seen ->
    (anvil.pf.called-from Known (anvil.pf.calls (assoc F Known) Fs) [F | Seen]))
(define anvil.pf.calls
  [call F Es] Fs -> (anvil.pf.calls Es (adjoin F Fs))  where (string? F)
  [X | Xs] Fs -> (anvil.pf.calls Xs (anvil.pf.calls X Fs))
  _ Fs -> Fs)

(define anvil.pf.loop
  SS [Port Apps Fns] Known [[F | Args] New Vars] ->
    (let D (anvil.pf.find (str F) Known)
         D2 (anvil.pf.find (str New) Known)
         Names (map (fn str) Vars)
         Vs (map (/. V [var (intern (cn "x-" V)) val]) Names)
         Env (anvil.pf.env Names Vs)
         Es (hol.tm [: (anvil.pf.name-strings (anvil.pf.kl-all Args Vars)) exps])
         Run (hol.tm [evs Port full Apps Fns [answer Port full Apps Fns] Es Env s])
         Values (anvil.pf.values (hol.after (anvil.pf.run-full SS Run) Run))
      [Vs (if (= Values none)
              [code Env (anvil.pf.exp (anvil.pf.kl [F | Args] Vars))]
              [called (anvil.pf.env (hd (tl D)) Values) (anvil.pf.exp (hd (tl (tl D))))])
          [called (anvil.pf.env (hd (tl D2)) Vs) (anvil.pf.exp (hd (tl (tl D2))))]]))

(define anvil.pf.find
  F Known -> (let D (assoc F Known) (if (empty? D) (error "~A is not defined" F) D)))

(define anvil.pf.env
  [] [] -> (hol.const-app empty-env [])
  [P | Ps] [V | Vs] -> (hol.const-app with [(anvil.pf.str-tm P) V (anvil.pf.env Ps Vs)]))

(define anvil.pf.values
  [app [app [const pair _] [app [const ok _] Vs]] _] -> (anvil.pf.items Vs)
  _ -> none)
(define anvil.pf.items
  [const nil _] -> []
  [app [app [const cons _] V] Vs] -> [V | (anvil.pf.items Vs)])

(define anvil.pf.turn
  [Vs Run Run2] -> [Vs Run2 Run])

\\ |- ! vars k s. more Run Run2 for the first pair, where Run may make k calls.
\\ It is proved together with the same for the other pairs by induction on k.
\\ Side says which run of a pair is the original.
(define anvil.pf.by-calls
  SS Sys Side Pairs ->
    (let K [var k nat]
         S (hol.tm [: s [prod [string -> [opt val]] 'a]])
         All (/. N (anvil.pf.conj (map (anvil.pf.says Sys S N) Pairs)))
         Ih (anvil.pf.zip (/. P Th [[S | (hd P)] (hol.spec-all Th)]) Pairs
                          (anvil.pf.split (length Pairs) (hol.r-assume (All K))))
         Show (/. N Known (hol.conj-thms (map (/. P (anvil.pf.match-for-all [S | (reverse (hd P))]
                                                     (anvil.pf.pair Sys [SS Known Side] S N P))) Pairs)))
         Zero (Show (hol.tm 0) [])
         Next (Show (hol.tm [suc k]) Ih)
         Th (anvil.pf.match-rule by-calls [[abs k nat (All K)]]
              [(/. G (hol.r-eq-mp (hol.r-refl G) Zero))
               (/. G (hol.r-eq-mp (hol.r-refl G) (hol.forall-intro K (hol.r-disch (All K) Next))))])
         Vs (hd (hd Pairs))
         One (hol.spec-all (hd (anvil.pf.split (length Pairs) (hol.forall-elim K Th))))
      (anvil.pf.match-for-all (append [S K] (reverse Vs)) One)))

\\ The run with calls to the system made by D, which is [below ...] or [answer ...].
(define anvil.pf.run
  _ D S [called Env B] -> (append D [Env B S])
  [Port Apps Fns] D S [code Env B] -> [ev Port full Apps Fns D B Env S])

(define anvil.pf.pair-says
  [Port Apps Fns] S N [_ Run Run2] ->
    (hol.fm [more (anvil.pf.run [Port Apps Fns] [below Port full Apps Fns N] S Run)
                  (anvil.pf.run [Port Apps Fns] [answer Port full Apps Fns] S Run2)]))

(define anvil.pf.says
  Sys S N Pair ->
    (hol.foldl (/. T V (hol.mk-forall (hd (tl V)) (hd (tl (tl V))) T))
      (anvil.pf.pair-says Sys S N Pair) [S | (reverse (hd Pair))]))

\\ |- more Run Run2 with N calls allowed, where N is 0 or [suc k].
(define anvil.pf.pair
  [Port Apps Fns] Env S N [Vs Run Run2] ->
    (let Goal (anvil.pf.pair-says [Port Apps Fns] S N [Vs Run Run2])
         Sys [Port [var full bool] Apps Fns]
         Y (hd (tl (hol.args Goal)))
         Open (/. Solve G (if (= (hd Run2) called)
                              (anvil.pf.match-rule open-answer
                                (append Sys [(hd (hol.args G)) | (append (tl Run2) [S])]) [Solve])
                              (Solve G)))
         Match (Open (anvil.pf.match-more Env (value anvil.pf.*most-calls*)))
      (cases (= (hd Run) code) (Match Goal)
             (empty? (hd (tl Env))) (anvil.pf.match-rule first-call (append Sys (append (tl Run) [S Y])) [])
             true (anvil.pf.match-rule next-call (append Sys [[var k nat] | (append (tl Run) [S Y])]) [Match]))))

(define anvil.pf.conj
  [A] -> A
  [A | As] -> (hol.fm [and A (anvil.pf.conj As)]))
(define anvil.pf.split
  1 Th -> [Th]
  N Th -> [(hol.conj-eliml Th) | (anvil.pf.split (- N 1) (hol.conj-elimr Th))])

\\ --- Terms ---
(define anvil.pf.exp
  E -> (hd (anvil.pf.exp-short E)))

(define anvil.pf.entry
  Ps B -> (hol.const-app pair [(anvil.pf.str-list Ps) B]))

(define anvil.pf.defined
  Table [F Ps E] -> (anvil.pf.defined-as Table F Ps (anvil.pf.exp E)))
(define anvil.pf.defined-as
  Table F Ps B -> (hol.fm [= [Table (anvil.pf.str-tm F)] [some (anvil.pf.entry Ps B)]]))

\\ The same with nothing named but strings, as the finished theorem has it.
(define anvil.pf.defined-in-full
  Table [F Ps E] -> (anvil.pf.defined-as Table F Ps (anvil.pf.exp-term E)))

\\ -------------------- reporting --------------------
(define anvil.prove-target
  [[F | _] []] -> (anvil.manifest.record-proof F unchanged [])
  [[F _ [defun _ Ps _] | _] Job] ->
    (let Out (anvil.pf.prove Job)
      (if (= (hd Out) proved)
          (let Facts (hd (tl (hd (tl Out))))
               Calls (not (= (length Ps) 1))
               _ (output "[ANVIL] Proved ~A: same results and effects as before~A~%" (if Calls (make-string "calls of ~A" F) F)
                   (if (empty? Facts) "" (make-string " (assumes ~A)" (anvil.json-join Facts ", "))))
            (anvil.manifest.record-proof F (if Calls proved-calls proved) Facts))
          (do (output "[ANVIL] Not proved: ~A (~A~A)~%" F (hd (tl Out))
                (if (element? F (value anvil.*law-fns*)) "; it uses a law, and the proof covers only laws about lists, behind a check" ""))
              (anvil.manifest.record-proof F unproved (tl Out))))))

\\ With --require-proofs, stop before anything is saved.
(define anvil.check-proofs
  -> (let Bad (mapcan (/. P (if (= (hd (tl P)) unproved) [(hd P)] [])) (value anvil.*proof-log*))
       (if (and (= (value anvil.*proofs*) require) (not (empty? Bad)))
           (error "[ANVIL] --require-proofs: ~A of the specialised functions not proved: ~A"
                  (length Bad) (anvil.json-join (map (fn str) (reverse Bad)) ", "))
           ok)))
