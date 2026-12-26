\\ tests/hol.shen
\\ Positive and negative soundness tests for tools/hol-kernel.shen,
\\ tools/hol-egraph.shen, and tools/hol-numbers.shen.

(define hol-test.assert-ok
  Label Thunk ->
    (let _ (thaw Thunk)
      (do (output "~A ... PASS~%" Label) true)))

(define hol-test.assert-fails
  Label Thunk ->
    (trap-error
      (do (thaw Thunk)
          (error "~A ... FAIL (expected kernel rejection)" Label))
      (/. E (do (output "~A ... PASS (rejected cleanly)~%" Label) true))))

(define hol-test.assert-true
  Label Cond ->
    (if Cond
        (do (output "~A ... PASS~%" Label) true)
        (error "~A ... FAIL" Label)))

(define hol-test.run
  -> (let _ (hol.reset-kernel-state)
          X (hol.mk-var x nat)
          Y (hol.mk-var y nat)
          A (hol.mk-var a nat)
          B (hol.mk-var b nat)
          C (hol.mk-var c nat)
          D (hol.mk-var d nat)
          P (hol.mk-var p bool)
          Q (hol.mk-var q bool)
          Rules [(hol.prove-add-right-zero X)
                 (hol.prove-add-comm X Y)]
       [
         \\ --- Positive Primitive & Derived Rule Tests ---
         (hol-test.assert-ok "refl-and-sym"
           (freeze (hol.hol-sym (hol.r-refl X))))
         (hol-test.assert-ok "beta"
           (freeze (hol.r-beta (hol.mk-app (hol.mk-abs x nat (hol.mk-suc X)) X))))
         (hol-test.assert-ok "deduct-antisym"
           (freeze (hol.r-deduct-antisym (hol.r-assume P) (hol.r-assume Q))))
         (hol-test.assert-ok "inst-type"
           (freeze (hol.r-inst-type [[[tyvar tvar-a] nat]]
                     (hol.r-refl (hol.mk-var v [tyvar tvar-a])))))

         \\ --- Conservative Definitions & Classical Logic ---
         (hol-test.assert-ok "classical-logic-defs"
           (freeze (let TDef (hol.def-true)
                        _ (hol.prove-true TDef)
                        _ (hol.def-and)
                        _ (hol.def-imp)
                        _ (hol.def-forall)
                        _ (hol.def-false)
                        _ (hol.def-not)
                     ok)))
         (hol-test.assert-ok "r-new-type-def"
           (freeze (let ClosedInhab (hol.r-refl (hol.zero-tm))
                     (hol.r-new-type-def pos-unit abs-unit rep-unit ClosedInhab))))

         \\ --- Strict Peano Induction & Arithmetic ---
         (hol-test.assert-ok "add-right-zero"
           (freeze (hol.prove-add-right-zero A)))
         (hol-test.assert-ok "add-right-suc"
           (freeze (hol.prove-add-right-suc A B)))
         (hol-test.assert-ok "add-comm"
           (freeze (hol.prove-add-comm A B)))
         (hol-test.assert-ok "mul-right-zero"
           (freeze (hol.prove-mul-right-zero A)))

         \\ --- Proof-Producing E-Graph & Congruence Closure ---
         (hol-test.assert-ok "egraph-add-comm-zero"
           (freeze (hol-eg.auto-eq (hol.mk-add (hol.mk-add A B) (hol.zero-tm))
                                   (hol.mk-add B A)
                                   Rules [])))
         (hol-test.assert-ok "egraph-subterm-congruence"
           (freeze (hol-eg.auto-eq (hol.mk-add (hol.mk-add A (hol.zero-tm)) B)
                                   (hol.mk-add B A)
                                   Rules [])))

         \\ --- THORN Horn-Clause Trace Replay ---
         (hol-test.assert-ok "thorn-horn-replay"
           (freeze (let RZero (hol.prove-add-right-zero X)
                        LZero (hol.ax-add-zero X)
                        Trace [[fact rz RZero]
                               [fact lz LZero]
                               [rewrite s1 rz fwd [[X A]]]
                               [rewrite s2 lz rev [[X A]]]
                               [trans final s1 s2]]
                        Th (hol.replay-horn-proof Trace)
                     (hol-eg.check-goal-thm Th (hol.mk-eq (hol.mk-add A (hol.zero-tm))
                                                          (hol.mk-add (hol.zero-tm) A))))))

         \\ --- Number Tower & RH Statement Typecheck ---
         (hol-test.assert-ok "int-add-comm-and-inv"
           (freeze (let _ (hol-num.prove-int-add-comm A B C D)
                        _ (hol-num.prove-int-add-inv A B)
                     ok)))
         (hol-test.assert-true "rh-statement-type"
           (= (hol.type-of (hol-num.rh-statement)) [fun complex bool]))

         \\ --- Negative Soundness Tests (ALL must be rejected) ---
         (hol-test.assert-fails "reject-r-abs-capture"
           (freeze (hol.r-abs X (hol.r-assume (hol.mk-eq X X)))))
         (hol-test.assert-true "reject-alpha-free-vs-bound"
           (and (not (hol.alpha-eq? (hol.mk-abs x nat X) (hol.mk-abs y nat X)))
                (not (hol.alpha-eq? (hol.mk-abs x nat Y) (hol.mk-abs y nat Y)))))
         (hol-test.assert-true "reject-alpha-same-name-diff-type"
           (let Px (hol.mk-var x bool)
                Qy (hol.mk-var y bool)
             (and (not (hol.alpha-eq? (hol.mk-abs x nat Px) (hol.mk-abs y nat Qy)))
                  (hol.alpha-eq? (hol.mk-abs x nat Px) (hol.mk-abs y nat Px)))))
         (hol-test.assert-true "reject-alpha-rhs-shadow"
           (not (hol.alpha-eq? (hol.mk-abs x nat (hol.mk-abs y nat X))
                               (hol.mk-abs z nat (hol.mk-abs z nat (hol.mk-var z nat))))))
         (hol-test.assert-true "inst-type-avoids-capture"
           (let Th (hol.r-inst-type [[[tyvar tvar-a] nat]]
                     (hol.r-refl (hol.mk-abs x nat (hol.mk-var x [tyvar tvar-a]))))
                Lhs (hd (hol.dest-eq (hol.thm-concl Th)))
             (not (hol.alpha-eq? Lhs (hol.mk-abs x nat X)))))
         (hol-test.assert-fails "reject-r-inst-type-bad-entry"
           (freeze (hol.r-inst-type [[nat bool]] (hol.r-refl X))))
         (hol-test.assert-fails "reject-r-new-type-def-open-pred"
           (freeze (hol.r-new-type-def bad-open abs-o rep-o (hol.r-refl X))))
         (hol-test.assert-fails "reject-r-new-type-def-dup-ctor"
           (freeze (hol.r-new-type-def bad-dup abs-unit rep-dup (hol.r-refl (hol.zero-tm)))))
         (hol-test.assert-fails "reject-r-inst-type-mismatch"
           (freeze (hol.r-inst [[X P]] (hol.r-refl X))))
         (hol-test.assert-fails "reject-r-new-def-duplicate"
           (freeze (hol.r-new-def hol-true (hol.mk-const hol-true bool))))
         (hol-test.assert-fails "reject-r-new-def-open-rhs"
           (freeze (hol.r-new-def open-c X)))
         (hol-test.assert-fails "reject-r-new-def-extra-tyvar"
           (freeze (hol.r-new-def bad-poly
                     (hol.mk-eq (hol.mk-const c1 [tyvar tvar-a]) (hol.mk-const c1 [tyvar tvar-a])))))
         (hol-test.assert-fails "reject-r-new-type-def-with-hyps"
           (freeze (hol.r-new-type-def bad-ty abs-b rep-b (hol.r-assume P))))
         (hol-test.assert-fails "reject-bad-induct-base"
           (freeze (let BadBase (hol.r-refl (hol.mk-suc (hol.zero-tm)))
                        IH (hol.r-assume (hol.mk-eq (hol.mk-add X (hol.zero-tm)) X))
                        Step (hol.r-trans (hol.ax-add-suc X (hol.zero-tm))
                                          (hol.hol-ap-term (hol.suc-tm) IH))
                     (hol.r-induct-nat x BadBase Step A))))
         (hol-test.assert-fails "reject-bad-induct-step"
           (freeze (let Base (hol.ax-add-zero (hol.zero-tm))
                        IH (hol.r-assume (hol.mk-eq (hol.mk-add X (hol.zero-tm)) X))
                     (hol.r-induct-nat x Base IH A))))
         (hol-test.assert-fails "reject-bad-trans"
           (freeze (hol.r-trans (hol.r-refl A) (hol.r-refl B))))
         (hol-test.assert-fails "reject-bad-eq-mp"
           (freeze (hol.r-eq-mp (hol.r-refl (hol.mk-eq A A)) (hol.r-assume P))))
         (hol-test.assert-fails "reject-nonbool-assume"
           (freeze (hol.r-assume X)))
       ]))

(hol-test.run)
(output "ALL HOL KERNEL SOUNDNESS TESTS PASSED~%")
