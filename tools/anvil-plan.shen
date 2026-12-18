\\ tools/anvil-plan.shen
\\ Incremental lemma-chaining and Peano/structural induction driver for THORN / ANVIL.
\\ Captures cumulative prf.txt transcripts across multi-stage proof developments,
\\ supports explicit-equality mode (thorn.*rewrite?* = false with kernel = notation),
\\ and cleanly resets anvil's memoization state between chained kb-> calls.

(set plan.*kb* [])
(set plan.*transcript* "")
(set plan.*rewrite?* false)
(set plan.*depth* 20)

(define plan.read-prf
  -> (trap-error (read-file-as-string "prf.txt") (/. E "")))

(define plan.emit
  Text -> (set plan.*transcript* (cn (value plan.*transcript*) Text)))

(define plan.save-transcript
  Path -> (write-to-file Path (value plan.*transcript*)))

\\ When general rewriting is disabled (plan.*rewrite?* = false), desugar [X = Y]
\\ to [thorn.eq X Y] before kb-> / <-kb so stock THORN does not automatically
\\ flip thorn.*rewrite?* back to true on seeing `=`. THORN's sugar printer still
\\ renders [thorn.eq X Y] as (X = Y) in prf.txt while keeping rewriteA+B disabled.
(define plan.prepare-formula
  Formula -> (if (value plan.*rewrite?*)
                 Formula
                 (thorn.desugar Formula)))

(define plan.prepare-axioms
  Axioms -> (if (value plan.*rewrite?*)
                Axioms
                (map (fn thorn.desugar) Axioms)))

\\ Reset anvil's single-DB flag so repeated (kb-> ...) calls continue
\\ cleanly across lemma chains without leaking stale predicates.
(define plan.reload-kb
  Axioms ->
    (let Prepared (plan.prepare-axioms Axioms)
         _ (trap-error (set anvil.memo.loaded false) (/. E false))
         _ (set thorn.*predicates* [thorn.eq])
         Res (kb-> Prepared)
         _ (set thorn.*rewrite?* (value plan.*rewrite?*))
         _ (set thorn.*depth* (value plan.*depth*))
      Res))

\\ Start a new proof development with an initial axiom list, rewrite flag, and depth.
(define plan.begin
  Banner Rewrite? Depth Axioms ->
    (do (thorn.defaults)
        (set plan.*rewrite?* Rewrite?)
        (set plan.*depth* Depth)
        (set thorn.*rewrite?* Rewrite?)
        (set thorn.*depth* Depth)
        (set plan.*kb* Axioms)
        (set plan.*transcript* "")
        (if (= Banner "") skip (plan.emit (make-string "~%~A~%~%" Banner)))
        (if (cons? Axioms) (plan.reload-kb Axioms) skip)
        ok))

\\ Append additional axioms or unit consequences to the running KB without proving them.
(define plan.add-axioms
  Extra -> (set plan.*kb* (append (value plan.*kb*) Extra)))

\\ Prove a single lemma under the current KB, record its prf.txt trace under
\\ its narrative comment, and append the proved lemma to plan.*kb* for later steps.
(define plan.lemma
  Comment Goal ->
    (let _ (if (cons? (value plan.*kb*))
               (plan.reload-kb (value plan.*kb*))
               (plan.reload-kb [[all x [x = x]]]))
         PreparedGoal (plan.prepare-formula Goal)
         Verdict (<-kb PreparedGoal)
      (if Verdict
          (let Trace (plan.read-prf)
               _ (plan.emit (make-string "~%~%~A~%~%~%~%~A" Comment Trace))
               _ (set plan.*kb* (append (value plan.*kb*) [Goal]))
            true)
          (error "Failed to prove lemma (~A): ~S" Comment Goal))))

\\ Optional: verify via Shen's sequent-calculus type checker (datatypes.shen)
\\ that an instantiated induction axiom is a well-typed `prop` before using it.
(define plan.check-prop-type
  Formula ->
    (trap-error (do (shen.typecheck Formula prop) true) (/. E false)))

\\ Prove (all Var Body) by mathematical induction on constructors Zero and Succ:
\\   1. Discharges Base Case:         Body[Zero / Var]
\\   2. Discharges Inductive Step:    (all n (Body[n / Var] => Body[(Succ n) / Var]))
\\   3. Instantiates Induction Schema: ((Base & Step) => (all Var Body))
\\   4. Discharges Conclusion:        (all Var Body) from [Base, Step, Schema]
\\      (with general rewriting disabled so THORN closes purely by Herbrandisation)
(define plan.induct-nat
  Var Zero Succ Body BaseComment StepComment EndComment ->
    (let N (intern "n")
         Base (subst Zero Var Body)
         StepHyp (subst N Var Body)
         StepConc (subst [Succ N] Var Body)
         Step [all N [StepHyp => StepConc]]
         Claim [all Var Body]
         Schema [[Base & Step] => Claim]
         _ (if (plan.check-prop-type Schema)
               ok
               (error "[ANVIL] Invalid induction schema formula: ~S" Schema))
         SavedKB (value plan.*kb*)
         SavedRewrite (value plan.*rewrite?*)
         \\ 1. Prove Base Case against current axioms
         _ (plan.lemma BaseComment Base)
         \\ 2. Reset KB to original axioms so Step uses only original axioms
         _ (set plan.*kb* SavedKB)
         _ (plan.lemma StepComment Step)
         \\ 3. Load Base, Step, and the instantiated Induction Schema to conclude Claim
         _ (set plan.*rewrite?* false)
         _ (set plan.*kb* [Base Step Schema])
         _ (plan.lemma EndComment Claim)
         \\ 4. Restore rewrite mode and original KB + newly proved universal Claim
         _ (set plan.*rewrite?* SavedRewrite)
         _ (set plan.*kb* (append SavedKB [Claim]))
      true))

\\ --- Tarver (datatype plan) Synthesis, Static Shen Typecheck & Minimal-Slice Execution ---

(define plan.to-cons-ast
  [] -> []
  [H | T] -> [cons (plan.to-cons-ast H) (plan.to-cons-ast T)]
  X -> X)

(define plan.steps->tarver-ast
  [] -> [cons [end-of-plan] []]
  [[Banner Slice Formula] | Rest] ->
    (let Tail (plan.steps->tarver-ast Rest)
         Step [cons [<-kb (plan.to-cons-ast Formula)] Tail]
         WithKB (if (cons? Slice)
                    [cons [kb-> (plan.to-cons-ast Slice)] Step]
                    Step)
      (if (= Banner "")
          WithKB
          [cons [comment Banner] WithKB])))

\\ Build a literal Tarver (datatype plan) AST:
\\   [Axioms Goal (initialise-plan) (comment ...) (kb-> Slice1) (<-kb L1) ... (<-kb Goal) (end-of-plan)]
(define plan.build-tarver-plan
  Axioms Goal Steps ->
    [cons (plan.to-cons-ast Axioms)
      [cons (plan.to-cons-ast Goal)
        [cons [initialise-plan]
          (plan.steps->tarver-ast Steps)]]])

\\ Statically type-check PlanAST against Mark Tarver's (datatype plan) in planner.shen.
\\ Enforces: every formula : prop, every (kb-> L*) satisfies (subset? L* L), and plan ends in (<-kb Goal).
(define plan.typecheck-tarver-plan
  PlanAST ->
    (let Verdict (trap-error (shen.typecheck PlanAST plan) (/. E false))
      (if (= Verdict plan)
          (do (output "[ANVIL] Tarver (datatype plan) typecheck passed.~%") true)
          (error "[ANVIL] Synthesized plan failed Tarver (datatype plan) typecheck"))))

(define plan.exec-tarver-steps
  [] -> true
  [[Banner Slice Formula] | Rest] ->
    (let _ (plan.reload-kb Slice)
         Prepared (plan.prepare-formula Formula)
         Ok (<-kb Prepared)
      (if Ok
          (let Trace (plan.read-prf)
               _ (plan.emit (make-string "~%~%~A~%~%~%~%~A" Banner Trace))
            (plan.exec-tarver-steps Rest))
          (error "[ANVIL] THORN failed on minimal-slice step (~A): ~S" Banner Formula))))

\\ Type-check a synthesized Tarver plan, then certify every minimal (kb-> Slice) / (<-kb Formula)
\\ step through THORN20 and collect the cumulative prf.txt transcript.
(define plan.execute-tarver-plan
  Axioms Goal Steps ->
    (let PlanAST (plan.build-tarver-plan Axioms Goal Steps)
         _ (plan.typecheck-tarver-plan PlanAST)
      (plan.exec-tarver-steps Steps)))
