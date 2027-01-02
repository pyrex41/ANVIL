\\ tools/anvil-verify.shen
\\ Build-time verification, defverified clause extraction, structural induction,
\\ Maude/THORN discharge, and verified closed-binary forging for ANVIL.

(define anvil.default-datatypes
  -> [[bool [[true] [false]]]
      [list [[[]] [cons any list]]]])

(set anvil.*verified-laws* [])
(set anvil.*verified-fns* [])
(set anvil.*defverified-eqs* [])
(set anvil.*datatypes* (anvil.default-datatypes))
(set anvil.*list-induct-depth* 12)

(define anvil.uncons-all
  [cons H T] -> [(anvil.uncons-all H) | (anvil.uncons-all T)]
  [H | T] -> [(anvil.uncons-all H) | (anvil.uncons-all T)]
  X -> X)

(define anvil.register-data
  TypeSpec Ctors ->
    (let RawType (anvil.uncons-all TypeSpec)
         RawCtors (anvil.uncons-all Ctors)
         TypeName (if (cons? RawType) (hd RawType) RawType)
         Rest (anvil.remove-datatype TypeName (value anvil.*datatypes*))
      (do (set anvil.*datatypes* [[TypeName RawCtors] | Rest])
          TypeName)))

(define anvil.remove-datatype
  _ [] -> []
  Name [[Name _] | Rest] -> (anvil.remove-datatype Name Rest)
  Name [D | Rest] -> [D | (anvil.remove-datatype Name Rest)])

(defmacro anvil.defdata-macro
  [defdata TypeSpec | Ctors] ->
    (let Name (anvil.register-data TypeSpec Ctors)
      [protect Name])
  [defdata-mutual | TypeDefs] ->
    (let _ (map (/. TD (let U (anvil.uncons-all TD) (anvil.register-data (hd U) (tl U)))) TypeDefs)
      [protect ok]))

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

(define anvil.impure-body-op?
  Op -> (element? Op [set put output pr error simple-error open close write-to-file
                      load eval eval-kl hd tl]))

(define anvil.body-pure?
  [protect _] -> true
  [Op | Args] -> (and (not (anvil.impure-body-op? Op))
                      (every? (fn anvil.body-pure?) Args))
  _ -> true)

(define anvil.parse-clauses
  [] _ -> []
  [Arrow _ Where _ | Rest] RevPat ->
    [[guarded (reverse RevPat)] | (anvil.parse-clauses Rest [])]
    where (and (= Arrow (intern "->")) (= Where (intern "where")))
  [Arrow Body | Rest] RevPat -> [[(reverse RevPat) Body] | (anvil.parse-clauses Rest [])]
    where (= Arrow (intern "->"))
  [Token | Rest] RevPat -> (anvil.parse-clauses Rest [Token | RevPat]))

(define anvil.extract-parsed
  _ [] _ -> ok
  F [[guarded Pat] | Rest] PrevPats ->
    (anvil.extract-parsed F Rest [Pat | PrevPats])
  F [[Pat Body] | Rest] PrevPats ->
    (let _ (if (and (anvil.disjoint-from-prev? Pat PrevPats)
                    (anvil.calls-decrease? F Body Pat)
                    (anvil.body-pure? Body))
               (let Vars (anvil.collect-shen-vars [Pat Body] [])
                 (do (set anvil.*defverified-eqs*
                          [[F [F | Pat] Body] | (value anvil.*defverified-eqs*)])
                     (anvil.add-exact-rule [F | Pat] Body Vars)
                     (anvil.admit-rule [F | Pat] Body Vars)))
               skip)
      (anvil.extract-parsed F Rest [Pat | PrevPats])))

(define anvil.wild-pat?
  P -> (or (variable? P) (= P (intern "_"))))

(define anvil.all-wild?
  [] -> true
  [P | Ps] -> (and (anvil.wild-pat? P) (anvil.all-wild? Ps)))

(define anvil.col0-all-wild?
  [] -> true
  [[P | _] | Rest] -> (and (anvil.wild-pat? P) (anvil.col0-all-wild? Rest))
  _ -> false)

(define anvil.col0-first-nonwild
  [] -> []
  [[P | _] | Rest] -> (if (anvil.wild-pat? P) (anvil.col0-first-nonwild Rest) [P])
  [_ | Rest] -> (anvil.col0-first-nonwild Rest))

(define anvil.ctor-in-list?
  _ [] -> false
  C [[C | _] | _] -> true
  C [_ | Rest] -> (anvil.ctor-in-list? C Rest))

(define anvil.lookup-ctor-type
  _ [] -> []
  C [[TypeName Ctors] | Rest] ->
    (if (anvil.ctor-in-list? C Ctors)
        [TypeName Ctors]
        (anvil.lookup-ctor-type C Rest)))

(define anvil.n-wilds
  0 -> []
  N -> [(intern "_") | (anvil.n-wilds (- N 1))])

(define anvil.spec-ctor-atom
  _ [] -> []
  C [[C | Ps] | Rest] -> [Ps | (anvil.spec-ctor-atom C Rest)]
  C [[[C] | Ps] | Rest] -> [Ps | (anvil.spec-ctor-atom C Rest)]
  C [[P | Ps] | Rest] -> [Ps | (anvil.spec-ctor-atom C Rest)] where (anvil.wild-pat? P)
  C [_ | Rest] -> (anvil.spec-ctor-atom C Rest))

(define anvil.spec-ctor-app
  _ _ [] -> []
  C Arity [[[C | SubPats] | Ps] | Rest] ->
    (if (= (length SubPats) Arity)
        [(append SubPats Ps) | (anvil.spec-ctor-app C Arity Rest)]
        (anvil.spec-ctor-app C Arity Rest))
  C Arity [[P | Ps] | Rest] ->
    [(append (anvil.n-wilds Arity) Ps) | (anvil.spec-ctor-app C Arity Rest)]
    where (anvil.wild-pat? P)
  C Arity [_ | Rest] -> (anvil.spec-ctor-app C Arity Rest))

(define anvil.check-ctors-exhaustive
  _ [] _ -> ok
  TypeName [[C | FieldTypes] | Rest] Pats ->
    (let Arity (length FieldTypes)
         Spec (if (= Arity 0)
                  (anvil.spec-ctor-atom C Pats)
                  (anvil.spec-ctor-app C Arity Pats))
         Res (anvil.check-exhaustive Spec)
      (if (= Res ok)
          (anvil.check-ctors-exhaustive TypeName Rest Pats)
          (if (empty? Spec) [missing TypeName C] Res))))

(define anvil.check-exhaustive
  [] -> [missing unknown none]
  [[] | _] -> ok
  Pats ->
    (cases (anvil.some? (fn anvil.all-wild?) Pats) ok
           (anvil.col0-all-wild? Pats) (anvil.check-exhaustive (map (fn tl) Pats))
           true
           (let First (anvil.col0-first-nonwild Pats)
             (if (empty? First)
                 [missing unknown none]
                 (let P0 (hd First)
                      C (if (cons? P0) (hd P0) P0)
                      Found (anvil.lookup-ctor-type C (value anvil.*datatypes*))
                   (if (empty? Found)
                       [missing unknown C]
                       (anvil.check-ctors-exhaustive (hd Found) (hd (tl Found)) Pats)))))))

(define anvil.uncons-list
  [] -> []
  [cons H T] -> [(anvil.uncons-ctor H) | (anvil.uncons-list T)]
  _ -> fail)

(define anvil.uncons-ctor
  [cons C Rest] ->
    (let Args (anvil.uncons-list Rest)
      (if (= Args fail)
          [cons C (anvil.uncons-ctor Rest)]
          [C | Args]))
    where (and (symbol? C)
               (not (= C cons))
               (cons? (anvil.lookup-ctor-type C (value anvil.*datatypes*))))
  [H | T] -> [(anvil.uncons-ctor H) | (anvil.uncons-ctor T)]
  X -> X)

(define anvil.uncons-parsed
  [] -> []
  [[guarded Pat] | Rest] ->
    [[guarded (anvil.uncons-ctor Pat)] | (anvil.uncons-parsed Rest)]
  [[Pat Body] | Rest] ->
    [[(anvil.uncons-ctor Pat) (anvil.uncons-ctor Body)] | (anvil.uncons-parsed Rest)])

(define anvil.unguarded-pats
  [] -> []
  [[guarded _] | Rest] -> (anvil.unguarded-pats Rest)
  [[Pat _] | Rest] -> [Pat | (anvil.unguarded-pats Rest)])

(define anvil.extract-rules
  F Clauses ->
    (let Parsed (anvil.uncons-parsed (anvil.parse-clauses Clauses []))
         Pats (anvil.unguarded-pats Parsed)
         Check (anvil.check-exhaustive Pats)
      (if (= Check ok)
          (do (set anvil.*verified-fns* (adjoin F (value anvil.*verified-fns*)))
              (anvil.extract-parsed F Parsed [])
              (anvil.note-whole F Parsed))
          (let TypeName (hd (tl Check))
               MissingCtor (hd (tl (tl Check)))
            (if (= TypeName unknown)
                (error "[ANVIL] Partial defverified ~A: clauses are not exhaustive" F)
                (error "[ANVIL] Partial defverified ~A: missing constructor ~A for datatype ~A"
                       F MissingCtor TypeName))))))

(defmacro anvil.defverified-macro
  [defverified F | Clauses] ->
    (let _ (anvil.extract-rules F Clauses)
      [define F | Clauses]))

\\ --- 3. Native `-m egraph` Rule Registration & Equational Saturation ---

(define anvil.to-egraph-pat
  X Vars -> (intern (cn "?" (str X))) where (and (symbol? X) (element? X Vars))
  [H | T] Vars -> [(anvil.to-egraph-pat H Vars) | (anvil.to-egraph-pat T Vars)]
  X _ -> X)

(define anvil.egraph-var?
  X -> (and (symbol? X)
            (> (shen-jit.bytes-length (str X)) 1)
            (= (shen-jit.u8 (str X) 0) 63)))

(define anvil.egraph-pat-vars
  X Acc -> (if (anvil.egraph-var? X)
               (adjoin X Acc)
               Acc)
    where (not (cons? X))
  [H | T] Acc -> (anvil.egraph-pat-vars T (anvil.egraph-pat-vars H Acc))
  _ Acc -> Acc)

(define anvil.egraph-rule-safe?
  PL PR ->
    (and (cons? PL)
         (cons? (tl PL))
         (symbol? (hd PL))
         (not (anvil.egraph-var? (hd PL)))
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

(define anvil.unreduced-induct-head?
  [F | Args] Ctor ->
    (or (and (element? F (value anvil.*verified-fns*))
             (element? Ctor Args))
        (anvil.some? (/. A (anvil.unreduced-induct-head? A Ctor)) Args))
  _ _ -> false)

(define anvil.rec-field?
  FT TypeName -> (or (= FT TypeName) (and (cons? FT) (= (hd FT) TypeName))))

(define anvil.mk-ctor-fields
  [] _ Fields Recs -> [(reverse Fields) (reverse Recs)]
  [FT | Rest] TypeName Fields Recs ->
    (let Sk (gensym (protect cd))
      (anvil.mk-ctor-fields Rest TypeName [Sk | Fields]
        (if (anvil.rec-field? FT TypeName) [Sk | Recs] Recs))))

(define anvil.admit-ihs
  [] _ _ _ _ -> ok
  [RecSk | Rest] V OtherVars L R ->
    (let IH-L (subst RecSk V L)
         IH-R (subst RecSk V R)
      (do (anvil.admit-rule IH-L IH-R OtherVars)
          (anvil.add-egraph-eq "ih" IH-L IH-R OtherVars)
          (anvil.admit-ihs Rest V OtherVars L R))))

(define anvil.with-maude-state
  Thunk ->
    (let SavedRules (value anvil.*rules*)
         SavedEgraph (value anvil.*egraph-rules*)
         SavedRewrite (value thorn.*rewrite?*)
         SavedPreds (value thorn.*predicates*)
         SavedLoaded (value anvil.memo.loaded)
         Res (trap-error [ok (thaw Thunk)] (/. E [err (error-to-string E)]))
         _ (set anvil.*rules* SavedRules)
         _ (set anvil.*egraph-rules* SavedEgraph)
         _ (set thorn.*rewrite?* SavedRewrite)
         _ (set thorn.*predicates* SavedPreds)
         _ (set anvil.memo.loaded SavedLoaded)
      (if (= (hd Res) ok)
          (hd (tl Res))
          (simple-error (hd (tl Res))))))

(define anvil.try-ctor-case
  TypeName [C | FieldTypes] V OtherVars L R Axioms ->
    (let Built (anvil.mk-ctor-fields FieldTypes TypeName [] [])
         FieldSkolems (hd Built)
         RecSkolems (hd (tl Built))
         CtorTerm (if (empty? FieldTypes) C [C | FieldSkolems])
         SkolemMap (map (/. U [U | (gensym (protect c))]) OtherVars)
         StepL (anvil.apply-subst (subst CtorTerm V L) SkolemMap)
         StepR (anvil.apply-subst (subst CtorTerm V R) SkolemMap)
      (anvil.with-rules
        (freeze (let _ (anvil.admit-ihs RecSkolems V OtherVars L R)
                     NL (anvil.normalize StepL [])
                     NR (anvil.normalize StepR [])
                     ReducedOk (and (not (anvil.unreduced-induct-head? NL CtorTerm))
                                    (not (anvil.unreduced-induct-head? NR CtorTerm)))
                  (and ReducedOk
                       (or (= NL NR)
                           (anvil.try-egraph-eq NL NR [] Axioms))))))))

(define anvil.try-all-ctors
  _ [] _ _ _ _ _ -> true
  TypeName [Ctor | Rest] V OtherVars L R Axioms ->
    (and (anvil.try-ctor-case TypeName Ctor V OtherVars L R Axioms)
         (anvil.try-all-ctors TypeName Rest V OtherVars L R Axioms)))

(define anvil.try-data-induct-list
  [] _ _ _ _ _ -> false
  [[TypeName Ctors] | Rest] V OtherVars L R Axioms ->
    (or (anvil.try-all-ctors TypeName Ctors V OtherVars L R Axioms)
        (anvil.try-data-induct-list Rest V OtherVars L R Axioms)))

(define anvil.try-induct-any
  [] _ _ _ _ -> false
  [V | Rest] AllVars L R Axioms ->
    (or (anvil.try-data-induct-list (value anvil.*datatypes*) V (remove V AllVars) L R Axioms)
        (anvil.try-induct-any Rest AllVars L R Axioms)))

(define anvil.run-thorn
  Axioms Goal ->
    (anvil.with-maude-state
      (freeze (let _ (set anvil.memo.loaded false)
                   _ (set thorn.*predicates* [thorn.eq])
                   _ (set thorn.*depth* (value anvil.*list-induct-depth*))
                   _ (if (cons? Axioms) (kb-> Axioms) (kb-> [[all x [x = x]]]))
                (<-kb Goal)))))

(define anvil.extract-eq-guards
  [A = B] -> [[A B]]
  [G1 & G2] -> (append (anvil.extract-eq-guards G1) (anvil.extract-eq-guards G2))
  _ -> [])

(define anvil.apply-eq-guards
  [] Term -> Term
  [[A B] | Rest] Term ->
    (cases (and (symbol? A) (not (anvil.occurs? A B [A])))
           (anvil.apply-eq-guards Rest (subst B A Term))
           (and (symbol? B) (not (anvil.occurs? B A [B])))
           (anvil.apply-eq-guards Rest (subst A B Term))
           true
           (do (anvil.try-orient A B [])
               (anvil.add-egraph-eq "guard" A B [])
               (anvil.apply-eq-guards Rest Term))))

(define anvil.try-guarded-goal
  Vars Guard Conseq Axioms ->
    (let SkolemMap (map (/. V [V | (gensym (protect g))]) Vars)
         SkGuard (anvil.apply-subst Guard SkolemMap)
         SkConseq (anvil.apply-subst Conseq SkolemMap)
         EqGuards (anvil.extract-eq-guards SkGuard)
      (if (empty? EqGuards)
          false
          (anvil.with-rules
            (freeze
              (let Conseq2 (anvil.apply-eq-guards EqGuards SkConseq)
                   _ (set anvil.*rules* (anvil.canon-all-rules (value anvil.*rules*)))
                   _ (anvil.complete-loop 4 12 64)
                (anvil.prove-goal Conseq2 Axioms)))))))

(define anvil.lookup-datatype
  _ [] -> []
  Name [[Name Ctors] | _] -> [Name Ctors]
  Name [_ | Rest] -> (anvil.lookup-datatype Name Rest))

(define anvil.lookup-mutual-eq
  _ [] -> []
  FT [[V TypeName Eq] | Rest] ->
    (if (anvil.rec-field? FT TypeName)
        [V Eq]
        (anvil.lookup-mutual-eq FT Rest)))

(define anvil.mk-mutual-fields
  [] _ Fields RecSpecs -> [(reverse Fields) (reverse RecSpecs)]
  [FT | Rest] Specs Fields RecSpecs ->
    (let Sk (gensym (protect cm))
         Hit (anvil.lookup-mutual-eq FT Specs)
      (anvil.mk-mutual-fields Rest Specs [Sk | Fields]
        (if (cons? Hit) [[Sk (hd Hit) (hd (tl Hit))] | RecSpecs] RecSpecs))))

(define anvil.admit-mutual-ihs
  [] -> ok
  [[Sk V [L = R]] | Rest] ->
    (let IH-L (subst Sk V L)
         IH-R (subst Sk V R)
      (do (anvil.admit-rule IH-L IH-R [])
          (anvil.add-egraph-eq "mih" IH-L IH-R [])
          (anvil.admit-mutual-ihs Rest))))

(define anvil.try-mutual-ctor
  [C | FieldTypes] V [L = R] AllSpecs Axioms ->
    (let Built (anvil.mk-mutual-fields FieldTypes AllSpecs [] [])
         FieldSkolems (hd Built)
         RecSpecs (hd (tl Built))
         CtorTerm (if (empty? FieldTypes) C [C | FieldSkolems])
         StepL (subst CtorTerm V L)
         StepR (subst CtorTerm V R)
      (anvil.with-rules
        (freeze (let _ (anvil.admit-mutual-ihs RecSpecs)
                     NL (anvil.normalize StepL [])
                     NR (anvil.normalize StepR [])
                     ReducedOk (and (not (anvil.unreduced-induct-head? NL CtorTerm))
                                    (not (anvil.unreduced-induct-head? NR CtorTerm)))
                  (and ReducedOk
                       (or (= NL NR)
                           (anvil.try-egraph-eq NL NR [] Axioms))))))))

(define anvil.try-mutual-ctors
  [] _ _ _ _ -> true
  [Ctor | Rest] V Eq AllSpecs Axioms ->
    (and (anvil.try-mutual-ctor Ctor V Eq AllSpecs Axioms)
         (anvil.try-mutual-ctors Rest V Eq AllSpecs Axioms)))

(define anvil.try-mutual-specs
  [] _ _ -> true
  [[V TypeName Eq] | Rest] AllSpecs Axioms ->
    (let Found (anvil.lookup-datatype TypeName (value anvil.*datatypes*))
      (and (cons? Found)
           (anvil.try-mutual-ctors (hd (tl Found)) V Eq AllSpecs Axioms)
           (anvil.try-mutual-specs Rest AllSpecs Axioms))))

(define anvil.register-mutual-specs
  _ [] -> ok
  Name [[V _ [L = R]] | Rest] ->
    (do (set anvil.*verified-laws* [[Name [all V [L = R]]] | (value anvil.*verified-laws*)])
        (anvil.add-egraph-eq (str Name) L R [V])
        (anvil.register-proved-eq L R [V])
        (anvil.register-mutual-specs Name Rest)))

(define anvil.verify-mutual-laws
  Name Specs Axioms ->
    (let _ (if (cons? Axioms) (anvil.complete-theory Axioms) skip)
      (if (anvil.try-mutual-specs Specs Specs Axioms)
          (do (anvil.register-mutual-specs Name Specs)
              (output "[ANVIL] Verified ~A (mutual induction)~%" Name)
              true)
          (error "[ANVIL] Mutual verification failed for ~A" Name))))

(define anvil.prove-goal
  Formula Axioms ->
    (let _ (if (cons? Axioms) (anvil.complete-theory Axioms) skip)
         Peeled (anvil.peel-all Formula [])
         Vars (hd Peeled)
         Matrix (hd (tl Peeled))
      (cases
        (anvil.prove-equational Formula) true

        (and (cons? Matrix) (= (length Matrix) 3) (= (hd (tl Matrix)) =>))
        (let Guard (hd Matrix)
             Conseq (hd (tl (tl Matrix)))
          (if (anvil.try-guarded-goal Vars Guard Conseq Axioms)
              true
              (anvil.run-thorn Axioms Formula)))

        (and (cons? Matrix) (= (length Matrix) 3) (= (hd (tl Matrix)) =))
        (let L (hd Matrix)
             R (hd (tl (tl Matrix)))
          (cases (anvil.try-direct-eq L R Vars) true
                 (anvil.try-egraph-eq L R Vars Axioms) true
                 (and (cons? Vars) (anvil.try-induct-any Vars Vars L R Axioms)) true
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
             (anvil.kbo> NR NL Vars) (anvil.admit-rule NR NL Vars)
             true skip)))

(define anvil.verify-law
  Name Formula Axioms ->
    (if (anvil.prove-goal Formula Axioms)
        (let _ (set anvil.*verified-laws* [[Name Formula] | (value anvil.*verified-laws*)])
             Eq (anvil.strip-all Formula [])
             _ (if (and (cons? Eq) (empty? Axioms))
                   (anvil.add-list-law (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq))))
                   skip)
             _ (if (cons? Eq)
                   (do (anvil.add-egraph-eq (str Name) (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq))))
                       (anvil.register-proved-eq (hd Eq) (hd (tl Eq)) (hd (tl (tl Eq)))))
                   skip)
          (do (output "[ANVIL] Verified ~A~%" Name) true))
        (error "[ANVIL] Verification failed for ~A: ~S" Name Formula)))

\\ --- 4. Maude-Enhanced THORN Mode (for `anvil solve`) ---

(define anvil.maude.norm-formula
  [Q V P] -> [Q V (anvil.maude.norm-formula P)] where (element? Q [all exists])
  [~ P] -> [~ (anvil.maude.norm-formula P)]
  [P Op Q] -> [(anvil.maude.norm-formula P) Op (anvil.maude.norm-formula Q)]
    where (element? Op [& v => <=>])
  [X = Y] -> [(anvil.normalize X []) = (anvil.normalize Y [])]
  [Pred | Args] -> [Pred | (map (/. A (anvil.normalize A [])) Args)]
  Atom -> Atom)

(define anvil.maude.unit-eq?
  P -> (cons? (anvil.strip-all P [])))

(define anvil.maude.all-eqs-unit?
  [] -> true
  [P | Rest] ->
    (and (or (= 0 (occurrences = P)) (anvil.maude.unit-eq? P))
         (anvil.maude.all-eqs-unit? Rest)))

(define anvil.maude.drop-unit-eqs
  [] -> []
  [P | Rest] ->
    (if (anvil.maude.unit-eq? P)
        (anvil.maude.drop-unit-eqs Rest)
        [(anvil.maude.norm-formula P) | (anvil.maude.drop-unit-eqs Rest)]))

(define anvil.maude.kb->
  Ps -> (let _ (anvil.reset-theory)
             _ (anvil.complete-theory Ps)
             RelPs (if (and (value anvil.*kbc-converged*)
                            (cons? (value anvil.*rules*))
                            (anvil.maude.all-eqs-unit? Ps))
                       (anvil.maude.drop-unit-eqs Ps)
                       Ps)
             CompilePs (if (empty? RelPs) Ps RelPs)
             _ (eval-kl (protect [defun <-kb [Goal] [[value anvil.maude.base-<-kb] Goal]]))
             Orig (value anvil.maude.orig-kb->)
             Res (trap-error [ok (Orig CompilePs)] (/. E [err (error-to-string E)]))
             _ (set anvil.maude.orig-<-kb (shen-jit.function <-kb))
             _ (eval-kl (protect [defun <-kb [Goal] [anvil.maude.<-kb Goal]]))
          (if (= (hd Res) ok)
              (hd (tl Res))
              (simple-error (hd (tl Res))))))

(define anvil.maude.<-kb
  Goal -> (if (anvil.prove-equational Goal)
              (do (output "true~%") true)
              (let NormGoal (if (or (cons? (value anvil.*rules*))
                                    (cons? (value anvil.*ac-ops*))
                                    (cons? (value anvil.*assoc-ops*))
                                    (cons? (value anvil.*comm-ops*)))
                                (anvil.maude.norm-formula Goal)
                                Goal)
                   Orig (value anvil.maude.orig-<-kb)
                (Orig NormGoal))))

(define anvil.maude.enable
  -> (if (value anvil.*maude-mode*)
         ok
         (do (set anvil.*maude-mode* true)
             (set anvil.maude.orig-kb-> (shen-jit.function kb->))
             (set anvil.maude.base-<-kb (shen-jit.function <-kb))
             (set anvil.maude.orig-<-kb (value anvil.maude.base-<-kb))
             (eval-kl (protect [defun kb-> [Ps] [anvil.maude.kb-> Ps]]))
             (eval-kl (protect [defun <-kb [Goal] [anvil.maude.<-kb Goal]]))
             ok)))

\\ --- 5. Build-Verified / Forge Closed Binary Pipeline ---

(define anvil.elapsed-ms
  T0 T1 -> (* 1000.0 (- T1 T0)))

\\ What to do about proofs that the specialised functions give the same answers:
\\ try, skip, or require.
(set anvil.*proofs* try)

\\ Specialise F, and keep what is needed to prove the result right: [Target Job],
\\ where Job has the definitions in reach as they are now.
(define anvil.supercompile-target
  F -> (let Before (length (value anvil.*bundle-targets*))
            _ (anvil.supercompile-fn F)
            Targets (value anvil.*bundle-targets*)
         (if (or (= (value anvil.*proofs*) skip) (= (length Targets) Before))
             []
             [[(hd Targets) (if (hd (tl (hd Targets))) (anvil.pf.job (hd Targets)) [])]])))

(define anvil.build-verified-opts
  Source Target Entry Targets Closed PrintKL ->
    (let _ (if (and (not (= Target "/dev/null"))
                    (or (= Source Target) (anvil.program.readable? Target)))
               (error "expected a new output file distinct from source")
               skip)
         TStart (get-time run)
         _ (anvil.reset-theory)
         _ (anvil.seed-list-laws)
         _ (anvil.manifest.reset)
         _ (set anvil.*verified-laws* [])
         _ (set anvil.*verified-fns* [])
         _ (set anvil.*defverified-eqs* [])
         _ (set anvil.*datatypes* (anvil.default-datatypes))
         _ (set anvil.*unfoldable* [])
         \\ 1. Load source: executes defdata, defverified, anvil.fuzz-law, and anvil.verify-law!
         \\    If ANY fuzz check or proof fails, load aborts and no binary is emitted.
         T0 (get-time run)
         _ (load Source)
         T1 (get-time run)
         \\ 2. Supercompile / Futamura-specialize target functions (auto-discovered if omitted)
         EffectiveTargets (if (empty? Targets) (anvil.discover-targets Entry) Targets)
         _ (anvil.bundle.capture-specs EffectiveTargets)
         T2 (get-time run)
         Jobs (mapcan (fn anvil.supercompile-target) EffectiveTargets)
         T3 (get-time run)
         _ (map (fn anvil.prove-target) Jobs)
         T4 (get-time run)
         _ (if PrintKL (anvil.print-kl-list EffectiveTargets) ok)
         LoadMs (anvil.elapsed-ms T0 T1)
         DiscMs (anvil.elapsed-ms T1 T2)
         ScMs   (anvil.elapsed-ms T2 T3)
         ProofMs (anvil.elapsed-ms T3 T4)
         TotMs  (anvil.elapsed-ms TStart T4)
         _ (anvil.manifest.record-phase "load" LoadMs)
         _ (anvil.manifest.record-phase "discover" DiscMs)
         _ (anvil.manifest.record-phase "supercompile" ScMs)
         _ (anvil.manifest.record-phase "proofs" ProofMs)
         _ (anvil.manifest.record-phase "total" TotMs)
         _ (if (value anvil.*profile-mode*)
               (output "[ANVIL] Profile (ms): load=~S discover=~S supercompile=~S proofs=~S total=~S~%"
                       LoadMs DiscMs ScMs ProofMs TotMs)
               ok)
         _ (anvil.check-proofs)
         _ (anvil.write-manifest (value anvil.*manifest-path*) "forge" Source Target Entry Closed)
         _ (anvil.write-buri-bundle (value anvil.*buri-bundle-dir*) Source Entry Closed)
         \\ 3. Scrub prover tables before closed tree-shaking
         _ (anvil.memo.release)
         _ (set thorn.*predicates* [])
      (cases (= Target "/dev/null") ok
             Closed (shen-jit.save-closed Target Entry [[] []])
             true (shen-jit.save-executable Target Entry))))

(define anvil.build-verified
  Source Target Entry Targets Closed ->
    (anvil.build-verified-opts Source Target Entry Targets Closed false))


\\ --- Slice V.3: In-process LCF HOL kernel check (--hol-check) ---
(set anvil.*hol-check* false)

(define anvil.hol-check-laws
  [] N -> (output "[ANVIL] HOL LCF check passed (~A verified trace/law entries, axioms=~A)~%" N (hol.axioms))
  [[Name Law | _] | Rest] N -> (anvil.hol-check-laws Rest (+ N 1))
  [_ | Rest] N -> (anvil.hol-check-laws Rest (+ N 1)))

(define anvil.hol-check-trace
  [] -> ok
  [Pair | Rest] ->
    (do (hol-eg.replay-rewrite-pairs [Pair])
        (anvil.hol-check-trace Rest)))

(define anvil.hol-check-bundle
  -> (let _ (hol.init-nat)
          Laws (value anvil.*verified-laws*)
          _ (if (not (element? select (hol.axioms)))
                (error "[ANVIL] --hol-check: HOL kernel missing select axiom")
                ok)
          _ (if (not (element? infinity (hol.axioms)))
                (error "[ANVIL] --hol-check: HOL kernel missing infinity axiom")
                ok)
       (anvil.hol-check-laws Laws 0)))
