\\ tools/anvil-verify.shen
\\ Build-time verification, defverified clause extraction, structural induction,
\\ Maude/THORN discharge, and verified closed-binary forging for ANVIL.

(set anvil.*verified-laws* [])
(set anvil.*list-induct-depth* 12)

\\ --- 1. Built-in Pure List Laws (for append / cons reasoning) ---

(define anvil.seed-list-laws
  -> (do (anvil.add-rule [append [] v1] v1 [v1])
         (anvil.add-rule [append v1 []] v1 [v1])
         (anvil.add-rule [append [cons v1 v2] v3] [cons v1 [append v2 v3]] [v1 v2 v3])
         (anvil.add-rule [append [append v1 v2] v3] [append v1 [append v2 v3]] [v1 v2 v3])
         ok))

\\ --- 2. Extract Defining Equations from Pure Total Shen Functions ---

(define anvil.strict-subterm?
  Sub Term -> (and (cons? Term) (anvil.subterm-list? Sub (tl Term))))

(define anvil.subterm-list?
  _ [] -> false
  Sub [X | Xs] -> (or (= Sub X) (anvil.strict-subterm? Sub X) (anvil.subterm-list? Sub Xs)))

(define anvil.calls-decrease?
  _ [] _ -> true
  F [F | CallArgs] Pat ->
    (and (anvil.some-decreasing? CallArgs Pat)
         (anvil.calls-decrease-list? F CallArgs Pat))
  F [_ | Args] Pat -> (anvil.calls-decrease-list? F Args Pat)
  _ _ _ -> true)

(define anvil.calls-decrease-list?
  _ [] _ -> true
  F [X | Xs] Pat -> (and (anvil.calls-decrease? F X Pat) (anvil.calls-decrease-list? F Xs Pat)))

(define anvil.some-decreasing?
  [] _ -> false
  _ [] -> false
  [C | Cs] [P | Ps] -> (or (anvil.strict-subterm? C P) (anvil.some-decreasing? Cs Ps)))

(define anvil.pats-overlap?
  Pat1 Pat2 ->
    (let V1 (anvil.collect-shen-vars Pat1 [])
         V2 (anvil.collect-shen-vars Pat2 [])
         Map2 (map (/. V [V | (gensym (protect p))]) V2)
         Fresh2 (anvil.apply-subst Pat2 Map2)
         AllVars (union V1 (map (fn tl) Map2))
      (not (= (anvil.unify-list Pat1 Fresh2 AllVars []) fail))))

(define anvil.disjoint-from-prev?
  _ [] -> true
  Pat [Prev | Rest] ->
    (and (not (anvil.pats-overlap? Pat Prev))
         (anvil.disjoint-from-prev? Pat Rest)))

(define anvil.parse-clauses
  [] _ -> []
  [Arrow _ Where _ | Rest] RevPat -> (anvil.parse-clauses Rest [])
    where (and (= Arrow (intern "->")) (= Where (intern "where")))
  [Arrow Body | Rest] RevPat -> [[(reverse RevPat) Body] | (anvil.parse-clauses Rest [])]
    where (= Arrow (intern "->"))
  [Token | Rest] RevPat -> (anvil.parse-clauses Rest [Token | RevPat]))

(define anvil.extract-parsed
  _ [] _ -> ok
  F [[Pat Body] | Rest] PrevPats ->
    (let _ (if (and (anvil.disjoint-from-prev? Pat PrevPats)
                    (anvil.calls-decrease? F Body Pat))
               (let Vars (anvil.collect-shen-vars [Pat Body] [])
                 (anvil.admit-rule [F | Pat] Body Vars))
               skip)
      (anvil.extract-parsed F Rest [Pat | PrevPats])))

(define anvil.extract-rules
  F Clauses -> (anvil.extract-parsed F (anvil.parse-clauses Clauses []) []))

(defmacro anvil.defverified-macro
  [defverified F | Clauses] ->
    (let _ (anvil.extract-rules F Clauses)
      [define F | Clauses]))

\\ --- 3. Native `-m egraph` Rule Registration & Equational Saturation ---

(define anvil.to-egraph-pat
  X Vars -> (intern (cn "?" (str X))) where (and (symbol? X) (element? X Vars))
  [H | T] Vars -> [(anvil.to-egraph-pat H Vars) | (anvil.to-egraph-pat T Vars)]
  X _ -> X)

(define anvil.egraph-pat-vars
  X Acc -> (if (and (symbol? X)
                    (> (shen-jit.bytes-length (str X)) 1)
                    (= (shen-jit.u8 (str X) 0) 63))
               (adjoin X Acc)
               Acc)
    where (not (cons? X))
  [H | T] Acc -> (anvil.egraph-pat-vars T (anvil.egraph-pat-vars H Acc))
  _ Acc -> Acc)

(define anvil.egraph-rule-safe?
  PL PR ->
    (and (cons? PL)
         (not (= PL PR))
         (every? (/. V (element? V (anvil.egraph-pat-vars PL [])))
                 (anvil.egraph-pat-vars PR []))))

(define anvil.egraph-rule-present?
  _ _ [] -> false
  PL PR [R | Rest] ->
    (or (and (= PL (egraph.rule-lhs R)) (= PR (egraph.rule-rhs R)))
        (anvil.egraph-rule-present? PL PR Rest)))

(define anvil.add-egraph-dir
  Name PL PR ->
    (if (and (anvil.egraph-rule-safe? PL PR)
             (not (anvil.egraph-rule-present? PL PR (value anvil.*egraph-rules*))))
        (set anvil.*egraph-rules*
             [(egraph.rule Name PL PR) | (value anvil.*egraph-rules*)])
        skip))

\\ Register both safe directions of an equation L = R as native egraph.rule objects.
(define anvil.add-egraph-eq
  Name L R Vars ->
    (let PL (anvil.to-egraph-pat L Vars)
         PR (anvil.to-egraph-pat R Vars)
      (do (anvil.add-egraph-dir (cn Name "->") PL PR)
          (anvil.add-egraph-dir (cn Name "<-") PR PL)
          ok)))

\\ Build structural comm/assoc egraph rules for declared B-theory operators.
(define anvil.structural-egraph-rules
  -> (let CommOps (union (value anvil.*ac-ops*) (value anvil.*comm-ops*))
          AssocOps (union (value anvil.*ac-ops*) (value anvil.*assoc-ops*))
          CommRules (map (/. Op (egraph.rule (cn "comm-" (str Op))
                                  [Op (intern "?x") (intern "?y")]
                                  [Op (intern "?y") (intern "?x")]))
                         CommOps)
          AssocFwd (map (/. Op (egraph.rule (cn "assoc-r-" (str Op))
                                 [Op [Op (intern "?x") (intern "?y")] (intern "?z")]
                                 [Op (intern "?x") [Op (intern "?y") (intern "?z")]]))
                        AssocOps)
          AssocRev (map (/. Op (egraph.rule (cn "assoc-l-" (str Op))
                                 [Op (intern "?x") [Op (intern "?y") (intern "?z")]]
                                 [Op [Op (intern "?x") (intern "?y")] (intern "?z")]))
                        AssocOps)
       (append CommRules (append AssocFwd AssocRev))))

(define anvil.rules-to-egraph
  [] Acc -> Acc
  [[L R Vars] | Rest] Acc ->
    (let PL (anvil.to-egraph-pat L Vars)
         PR (anvil.to-egraph-pat R Vars)
         A1 (if (and (anvil.egraph-rule-safe? PL PR)
                     (not (anvil.egraph-rule-present? PL PR Acc)))
                [(egraph.rule "rw->" PL PR) | Acc]
                Acc)
         A2 (if (and (anvil.egraph-rule-safe? PR PL)
                     (not (anvil.egraph-rule-present? PR PL A1)))
                [(egraph.rule "rw<-" PR PL) | A1]
                A1)
      (anvil.rules-to-egraph Rest A2)))

(define anvil.axioms-to-egraph
  [] Acc -> Acc
  [Ax | Rest] Acc ->
    (let Eq (anvil.strip-all Ax [])
         Next (if (cons? Eq)
                  (let PL (anvil.to-egraph-pat (hd Eq) (hd (tl (tl Eq))))
                       PR (anvil.to-egraph-pat (hd (tl Eq)) (hd (tl (tl Eq))))
                       A1 (if (and (anvil.egraph-rule-safe? PL PR)
                                   (not (anvil.egraph-rule-present? PL PR Acc)))
                              [(egraph.rule "ax->" PL PR) | Acc]
                              Acc)
                       A2 (if (and (anvil.egraph-rule-safe? PR PL)
                                   (not (anvil.egraph-rule-present? PR PL A1)))
                              [(egraph.rule "ax<-" PR PL) | A1]
                              A1)
                    A2)
                  Acc)
      (anvil.axioms-to-egraph Rest Next)))

(define anvil.all-egraph-rules
  Axioms ->
    (anvil.axioms-to-egraph Axioms
      (anvil.rules-to-egraph (value anvil.*rules*)
        (append (value anvil.*egraph-rules*) (anvil.structural-egraph-rules)))))

\\ Attempt equational proof via bounded native egraph equality saturation.
(define anvil.try-egraph-eq
  L R Vars Axioms ->
    (let Rules (anvil.all-egraph-rules Axioms)
      (if (empty? Rules)
          false
          (let SkolemMap (map (/. V [V | (gensym (protect e))]) Vars)
               SL (anvil.apply-subst L SkolemMap)
               SR (anvil.apply-subst R SkolemMap)
               G (egraph.new)
               IdL (egraph.add G SL)
               IdR (egraph.add G SR)
               _ (egraph.saturate! G Rules 6 2000)
            (egraph.equiv? G IdL IdR)))))

\\ --- 4. Structural List Induction + Equational + THORN Discharge ---

(define anvil.peel-all
  [all V Body] Vars -> (anvil.peel-all Body (append Vars [V]))
  Body Vars -> [Vars Body])

(define anvil.try-direct-eq
  L R Vars ->
    (let SkolemMap (map (/. V [V | (gensym (protect c))]) Vars)
         SL (anvil.apply-subst L SkolemMap)
         SR (anvil.apply-subst R SkolemMap)
      (= (anvil.normalize SL []) (anvil.normalize SR []))))

(define anvil.try-list-induct
  V OtherVars L R ->
    (let SkolemMap (map (/. U [U | (gensym (protect c))]) OtherVars)
         BL (anvil.normalize (anvil.apply-subst (subst [] V L) SkolemMap) [])
         BR (anvil.normalize (anvil.apply-subst (subst [] V R) SkolemMap) [])
      (if (not (= BL BR))
          false
          (let H (gensym (protect ch))
               T (gensym (protect ct))
               \\ Keep OtherVars universal in the induction hypothesis!
               IH-L (subst T V L)
               IH-R (subst T V R)
               StepL (anvil.apply-subst (subst [cons H T] V L) SkolemMap)
               StepR (anvil.apply-subst (subst [cons H T] V R) SkolemMap)
               Saved (value anvil.*rules*)
               _ (anvil.admit-rule IH-L IH-R OtherVars)
               NL (anvil.normalize StepL [])
               NR (anvil.normalize StepR [])
               _ (set anvil.*rules* Saved)
            (= NL NR)))))

(define anvil.try-induct-any
  [] _ _ _ -> false
  [V | Rest] AllVars L R ->
    (or (anvil.try-list-induct V (remove V AllVars) L R)
        (anvil.try-induct-any Rest AllVars L R)))

(define anvil.run-thorn
  Axioms Goal ->
    (let _ (set anvil.memo.loaded false)
         _ (set thorn.*depth* (value anvil.*list-induct-depth*))
         _ (if (cons? Axioms) (kb-> Axioms) (kb-> [[[x = x]]]))
      (<-kb Goal)))

(define anvil.prove-goal
  Formula Axioms ->
    (let _ (if (cons? Axioms) (anvil.complete-theory Axioms) skip)
         Peeled (anvil.peel-all Formula [])
         Vars (hd Peeled)
         Matrix (hd (tl Peeled))
      (cases
        (anvil.prove-equational Formula) true

        (and (cons? Matrix) (= (length Matrix) 3) (= (hd (tl Matrix)) =))
        (let L (hd Matrix)
             R (hd (tl (tl Matrix)))
          (cases (anvil.try-direct-eq L R Vars) true
                 (anvil.try-egraph-eq L R Vars Axioms) true
                 (and (cons? Vars) (anvil.try-induct-any Vars Vars L R)) true
                 true (anvil.run-thorn Axioms Formula)))

        true (anvil.run-thorn Axioms Formula))))

(define anvil.subterm?
  Sub Term -> (or (= Sub Term) (and (cons? Term) (anvil.subterm-list? Sub (tl Term)))))

(define anvil.register-proved-eq
  L R Vars ->
    (let NL (anvil.normalize L [])
         NR (anvil.normalize R [])
      (cases (= NL NR) skip
             (anvil.kbo> NL NR Vars) (anvil.admit-rule NL NR Vars)
             \\ Accept user-stated distributive/definitional orientation if safe
             (and (cons? NL) (anvil.var-cond? NL NR Vars) (not (anvil.subterm? NL NR)))
             (anvil.admit-rule NL NR Vars)
             (anvil.kbo> NR NL Vars) (anvil.admit-rule NR NL Vars)
             true skip)))

(define anvil.verify-law
  Name Formula Axioms ->
    (if (anvil.prove-goal Formula Axioms)
        (let _ (set anvil.*verified-laws* [[Name Formula] | (value anvil.*verified-laws*)])
             Eq (anvil.strip-all Formula [])
             _ (if (cons? Eq)
                   (do (anvil.add-egraph-eq (str Name) (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq))))
                       (anvil.register-proved-eq (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq)))))
                   skip)
          (do (output "[ANVIL] Verified ~A~%" Name) true))
        (error "[ANVIL] Verification failed for ~A: ~S" Name Formula)))

\\ --- 4. Maude-Enhanced THORN Mode (for `anvil solve`) ---

(define anvil.maude.kb->
  Ps -> (let _ (anvil.reset-theory)
             _ (anvil.complete-theory Ps)
             Orig (value anvil.maude.orig-kb->)
             Res (Orig Ps)
             _ (set anvil.maude.orig-<-kb (shen-jit.function <-kb))
             _ (eval-kl (protect [defun <-kb [Goal] [anvil.maude.<-kb Goal]]))
          Res))

(define anvil.maude.<-kb
  Goal -> (if (anvil.prove-equational Goal)
              (do (output "true~%") true)
              (let Orig (value anvil.maude.orig-<-kb)
                (Orig Goal))))

(define anvil.maude.enable
  -> (if (value anvil.*maude-mode*)
         ok
         (do (set anvil.*maude-mode* true)
             (set anvil.maude.orig-kb-> (shen-jit.function kb->))
             (set anvil.maude.orig-<-kb (shen-jit.function <-kb))
             (eval-kl (protect [defun kb-> [Ps] [anvil.maude.kb-> Ps]]))
             (eval-kl (protect [defun <-kb [Goal] [anvil.maude.<-kb Goal]]))
             ok)))

\\ --- 5. Build-Verified / Forge Closed Binary Pipeline ---

(define anvil.build-verified-opts
  Source Target Entry Targets Closed PrintKL ->
    (let _ (if (or (= Source Target) (anvil.program.readable? Target))
               (error "expected a new output file distinct from source")
               skip)
         _ (anvil.reset-theory)
         _ (anvil.seed-list-laws)
         _ (set anvil.*verified-laws* [])
         _ (set anvil.*unfoldable* [])
         \\ 1. Load source: executes defverified, anvil.fuzz-law, and anvil.verify-law!
         \\    If ANY fuzz check or proof fails, load aborts and no binary is emitted.
         _ (load Source)
         \\ 2. Supercompile / Futamura-specialize all target functions using proved laws
         _ (map (fn anvil.supercompile-fn) Targets)
         _ (if PrintKL (anvil.print-kl-list Targets) ok)
         \\ 3. Scrub prover tables before closed tree-shaking
         _ (anvil.memo.release)
         _ (set thorn.*predicates* [])
      (if Closed
          (shen-jit.save-closed Target Entry [[] []])
          (shen-jit.save-executable Target Entry))))

(define anvil.build-verified
  Source Target Entry Targets Closed ->
    (anvil.build-verified-opts Source Target Entry Targets Closed false))
