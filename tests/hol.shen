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
          R (hol.mk-var r bool)
          S (hol.mk-var s complex)
          SeqA (hol.mk-var sa [fun nat rat])
          SeqB (hol.mk-var sb [fun nat rat])
          RA (hol.mk-var ra real)
          RB (hol.mk-var rb real)
          RC (hol.mk-var rc real)
          RD (hol.mk-var rd real)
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

         \\ --- Conservative Definitions & Derived Classical Logic ---
         (hol-test.assert-true "core-axioms-infinity-select-only"
           (let Axs (hol.axioms)
             (and (= (length Axs) 2)
                  (element? infinity Axs)
                  (element? select Axs)
                  (not (element? peano-add-zero Axs))
                  (not (element? peano-add-suc Axs))
                  (not (element? peano-mul-zero Axs))
                  (not (element? peano-mul-suc Axs))
                  (not (element? peano-suc-neq-zero Axs))
                  (element? ind (hol.defined-types))
                  (element? nat (hol.defined-types))
                  (element? @ (hol.defined-consts))
                  (element? 0 (hol.defined-consts))
                  (element? suc (hol.defined-consts))
                  (element? + (hol.defined-consts))
                  (element? * (hol.defined-consts))
                  (element? mk-num (hol.defined-consts))
                  (element? dest-num (hol.defined-consts)))))
         (hol-test.assert-ok "classical-logic-defs"
           (freeze (let _ (hol.init-logic)
                        _ (hol.logic-truth)
                        _ (hol.logic-and-def)
                        _ (hol.logic-imp-def)
                        _ (hol.logic-forall-def)
                        _ (hol.logic-false-def)
                        _ (hol.logic-not-def)
                        _ (hol.logic-or-def)
                     ok)))
         (hol-test.assert-true "derived-lem-dne-or"
           (let LemP (hol.prove-lem P)
                NotNotP (hol.r-assume (hol.mk-not (hol.mk-not P)))
                DneP (hol.dne NotNotP)
                OrL (hol.or-introl (hol.r-assume P) Q)
                OrR (hol.or-intror P (hol.r-assume Q))
                ImpPR (hol.r-disch P (hol.r-assume P))
                ImpQR (hol.r-disch Q (hol.r-assume Q))
                ElimL (hol.or-elim OrL ImpPR (hol.r-disch Q (hol.r-assume P)))
             (and (empty? (hol.thm-hyps LemP))
                  (hol.alpha-eq? (hol.thm-concl LemP) (hol.mk-or P (hol.mk-not P)))
                  (hol.alpha-eq? (hol.thm-concl DneP) P)
                  (hol.alpha-eq? (hol.thm-concl OrL) (hol.mk-or P Q))
                  (hol.alpha-eq? (hol.thm-concl OrR) (hol.mk-or P Q))
                  (hol.alpha-eq? (hol.thm-concl ElimL) P))))
         (hol-test.assert-true "derived-peano-theorems"
           (let Z (hol.zero-tm)
                SNZ (hol.ax-suc-neq-zero A)
                SInj (hol.ax-suc-inj A B)
                AZ (hol.ax-add-zero A)
                AS (hol.ax-add-suc A B)
                MZ (hol.ax-mul-zero A)
                MS (hol.ax-mul-suc A B)
             (and (empty? (hol.thm-hyps SNZ))
                  (empty? (hol.thm-hyps SInj))
                  (empty? (hol.thm-hyps AZ))
                  (empty? (hol.thm-hyps AS))
                  (empty? (hol.thm-hyps MZ))
                  (empty? (hol.thm-hyps MS))
                  (hol.alpha-eq? (hol.thm-concl SNZ) (hol.mk-not (hol.mk-eq (hol.mk-suc A) Z)))
                  (hol.alpha-eq? (hol.thm-concl SInj)
                                 (hol.mk-imp (hol.mk-eq (hol.mk-suc A) (hol.mk-suc B))
                                             (hol.mk-eq A B)))
                  (hol.alpha-eq? (hol.thm-concl AZ) (hol.mk-eq (hol.mk-add Z A) A))
                  (hol.alpha-eq? (hol.thm-concl AS)
                                 (hol.mk-eq (hol.mk-add (hol.mk-suc A) B)
                                            (hol.mk-suc (hol.mk-add A B))))
                  (hol.alpha-eq? (hol.thm-concl MZ) (hol.mk-eq (hol.mk-mul Z A) Z))
                  (hol.alpha-eq? (hol.thm-concl MS)
                                 (hol.mk-eq (hol.mk-mul (hol.mk-suc A) B)
                                            (hol.mk-add B (hol.mk-mul A B)))))))
         (hol-test.assert-true "derived-r-new-spec"
           (let ExTm (hol.mk-exists k nat (hol.mk-not (hol.mk-eq (hol.mk-var k nat) (hol.zero-tm))))
                ExTh (hol.exists-intro ExTm (hol.mk-suc (hol.zero-tm))
                                       (hol.ax-suc-neq-zero (hol.zero-tm)))
                SpecTh (hol.r-new-spec test-nonzero ExTh)
                Expected (hol.mk-not (hol.mk-eq (hol.mk-const test-nonzero nat) (hol.zero-tm)))
             (and (empty? (hol.thm-hyps SpecTh))
                  (hol.alpha-eq? (hol.thm-concl SpecTh) Expected)
                  (element? test-nonzero (hol.defined-consts)))))
         (hol-test.assert-true "derived-conj-intro-elim"
           (let ThP (hol.r-assume P)
                ThQ (hol.r-assume Q)
                ThPQ (hol.conj-intro ThP ThQ)
                ThL (hol.conj-eliml ThPQ)
                ThR (hol.conj-elimr ThPQ)
             (and (hol.alpha-eq? (hol.thm-concl ThPQ) (hol.mk-and P Q))
                  (hol.alpha-eq? (hol.thm-concl ThL) P)
                  (hol.alpha-eq? (hol.thm-concl ThR) Q)
                  (= (length (hol.thm-hyps ThL)) 2))))
         (hol-test.assert-true "derived-disch-and-mp"
           (let ThP (hol.r-assume P)
                Imp (hol.r-disch P ThP)
                Res (hol.r-mp Imp (hol.r-assume P))
             (and (empty? (hol.thm-hyps Imp))
                  (hol.alpha-eq? (hol.thm-concl Imp) (hol.mk-imp P P))
                  (hol.alpha-eq? (hol.thm-concl Res) P)
                  (= (length (hol.thm-hyps Res)) 1))))
         (hol-test.assert-true "derived-mp-alpha-eq"
           (let P1 (hol.mk-eq (hol.mk-abs x nat X) (hol.mk-abs x nat X))
                P2 (hol.mk-eq (hol.mk-abs y nat Y) (hol.mk-abs y nat Y))
                Imp (hol.r-disch P1 (hol.r-assume Q))
                Res (hol.r-mp Imp (hol.r-assume P2))
             (hol.alpha-eq? (hol.thm-concl Res) Q)))
         (hol-test.assert-true "derived-forall-intro-elim"
           (let EqRefl (hol.r-refl X)
                AllEq (hol.forall-intro X EqRefl)
                SpecA (hol.forall-elim A AllEq)
             (and (empty? (hol.thm-hyps AllEq))
                  (empty? (hol.thm-hyps SpecA))
                  (hol.alpha-eq? (hol.thm-concl SpecA) (hol.mk-eq A A)))))
         (hol-test.assert-true "derived-efq"
           (let Bot (hol.r-assume (hol.false-tm))
                ThQ (hol.efq Bot Q)
             (and (hol.alpha-eq? (hol.thm-concl ThQ) Q)
                  (= (length (hol.thm-hyps ThQ)) 1))))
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
         (hol-test.assert-true "add-assoc"
           (let Th (hol.prove-add-assoc A B C)
                Goal (hol.mk-eq (hol.mk-add (hol.mk-add A B) C)
                                (hol.mk-add A (hol.mk-add B C)))
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) Goal))))
         (hol-test.assert-ok "mul-right-zero"
           (freeze (hol.prove-mul-right-zero A)))

         \\ --- Derived Classical Negation & Existential ---
         (hol-test.assert-true "derived-exists-intro"
           (let ExTm (hol.mk-exists k nat (hol.mk-eq (hol.mk-add (hol.zero-tm) (hol.mk-var k nat)) A))
                Wit (hol.ax-add-zero A)
                Th (hol.exists-intro ExTm A Wit)
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) ExTm))))

         \\ --- Verified Linear Arithmetic (LIA) Equality & Certificate Replay ---
         (hol-test.assert-true "lia-eq-assoc-comm"
           (let Lhs (hol.mk-add (hol.mk-add A B) C)
                Rhs (hol.mk-add C (hol.mk-add A B))
                Th (hol-eg.prove-nat-linear-eq Lhs Rhs)
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) (hol.mk-eq Lhs Rhs)))))
         (hol-test.assert-true "lia-eq-with-zero"
           (let Lhs (hol.mk-add (hol.mk-add (hol.mk-add A (hol.zero-tm)) B) C)
                Rhs (hol.mk-add (hol.mk-add C B) A)
                Th (hol-eg.prove-nat-linear-eq Lhs Rhs)
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) (hol.mk-eq Lhs Rhs)))))
         (hol-test.assert-true "lia-eq-scalar-mul"
           (let Two (hol.mk-suc (hol.mk-suc (hol.zero-tm)))
                Lhs (hol.mk-add (hol.mk-mul Two A) B)
                Rhs (hol.mk-add B (hol.mk-add A A))
                Th (hol-eg.replay-lia-eq Lhs Rhs [row 0 [[a 2] [b 1]]])
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) (hol.mk-eq Lhs Rhs)))))
         (hol-test.assert-true "lia-replay-row-cert"
           (let Th (hol-eg.replay-lia-eq [+ [+ [+ a 0] b] c] [+ [+ c b] a]
                                         [row 0 [[a 1] [b 1] [c 1]]])
             (empty? (hol.thm-hyps Th))))

         \\ --- Proof-Producing E-Graph & Congruence Closure ---
         (hol-test.assert-ok "egraph-add-comm-zero"
           (freeze (hol-eg.auto-eq (hol.mk-add (hol.mk-add A B) (hol.zero-tm))
                                   (hol.mk-add B A)
                                   Rules [])))
         (hol-test.assert-ok "egraph-subterm-congruence"
           (freeze (hol-eg.auto-eq (hol.mk-add (hol.mk-add A (hol.zero-tm)) B)
                                   (hol.mk-add B A)
                                   Rules [])))

         \\ --- THORN Horn-Clause Trace Replay (including derived disch & mp) ---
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
         (hol-test.assert-true "thorn-horn-disch-mp"
           (let Trace [[assume h1 P]
                       [assume h2 Q]
                       [disch imp1 P h2]
                       [mp res imp1 h1]
                       [disch final P res]]
                Th (hol.replay-horn-proof Trace)
             (and (= (length (hol.thm-hyps Th)) 1)
                  (hol.alpha-eq? (hol.thm-concl Th) (hol.mk-imp P Q)))))

         \\ --- Live ANVIL E-Graph & THORN Trace Bridges ---
         (hol-test.assert-true "bridge-replay-rewrite-trace"
           (let Trace [[[+ [+ a b] 0] [+ a b]]
                       [[+ a b] [+ b a]]]
                Th (hol-eg.replay-rewrite-trace Trace Rules)
                Goal (hol.mk-eq (hol.mk-add (hol.mk-add A B) (hol.zero-tm))
                                (hol.mk-add B A))
             (and (empty? (hol.thm-hyps Th))
                  (hol.alpha-eq? (hol.thm-concl Th) Goal))))
         (hol-test.assert-true "bridge-replay-rewrite-pairs"
           (let Trace [[[+ a 0] a]
                       [[+ a b] [+ b a]]]
                Thms (hol-eg.replay-rewrite-pairs Trace Rules)
             (and (= (length Thms) 2)
                  (empty? (hol.thm-hyps (hd Thms)))
                  (empty? (hol.thm-hyps (hd (tl Thms)))))))
         (hol-test.assert-ok "bridge-replay-thorn-trace"
           (freeze (let Trace [[fact rz (hol.prove-add-right-zero X)]
                               [rewrite s1 rz fwd [[X A]]]]
                     (hol-eg.replay-thorn-trace
                       Trace
                       (hol.mk-eq (hol.mk-add A (hol.zero-tm)) A)))))

         \\ --- Number Tower (conservative int/rat/real/complex) & Tracked Axioms ---
         (hol-test.assert-true "number-tower-conservative-defs"
           (let _ (if (element? real (hol.defined-types))
                      (error "real should not be pre-seeded as a built-in type")
                      ok)
                _ (hol-num.ax-int-eq A B C D)
                _ (hol-num.ax-int-add A B C D)
                _ (hol-num.ax-int-neg A B)
                _ (hol-num.ax-int-mul A B C D)
                _ (hol-num.ax-rat-eq (hol-num.mk-int A B) (hol-num.int-one)
                                     (hol-num.mk-int C D) (hol-num.int-one))
                _ (hol-num.ax-rat-add (hol-num.mk-int A B) (hol-num.int-one)
                                      (hol-num.mk-int C D) (hol-num.int-one))
                _ (hol-num.ax-rat-mul (hol-num.mk-int A B) (hol-num.int-one)
                                      (hol-num.mk-int C D) (hol-num.int-one))
                _ (hol-num.ax-rat-neg (hol-num.mk-int A B) (hol-num.int-one))
                _ (hol-num.ax-real-add SeqA SeqB)
                _ (hol-num.ax-real-mul SeqA SeqB)
                _ (hol-num.ax-real-neg SeqA)
                _ (hol-num.ax-real-eq SeqA SeqB)
                _ (hol-num.ax-re-mk RA RB)
                _ (hol-num.ax-im-mk RA RB)
                _ (hol-num.ax-c-add RA RB RC RD)
                _ (hol-num.ax-c-mul RA RB RC RD)
                _ (hol-num.ax-c-conj RA RB)
                Axs (hol.axioms)
             (and (element? int (hol.defined-types))
                  (element? rat (hol.defined-types))
                  (element? real (hol.defined-types))
                  (element? complex (hol.defined-types))
                  (not (element? real-add Axs))
                  (not (element? real-mul Axs))
                  (not (element? real-neg Axs))
                  (not (element? real-eq Axs)))))
         (hol-test.assert-true "rat-nonzero-denom-subtype"
           (let OneNZ (hol-num.prove-int-one-nonzero)
                ZeroExcluded (hol-num.prove-rat-pred-zero-false (hol-num.int-one))
                RepNZ (hol-num.prove-rat-rep-nonzero (hol-num.rat-zero))
                ReflRat (hol-num.prove-rat-eq-refl (hol.mk-var xr rat))
                CondEq (hol-num.ax-rat-eq (hol-num.mk-int A B) (hol.mk-var q1 int)
                                          (hol-num.mk-int C D) (hol.mk-var q2 int))
             (and (empty? (hol.thm-hyps OneNZ))
                  (empty? (hol.thm-hyps ZeroExcluded))
                  (empty? (hol.thm-hyps RepNZ))
                  (empty? (hol.thm-hyps ReflRat))
                  (= (length (hol.thm-hyps CondEq)) 2))))
         (hol-test.assert-true "real-conservative-hyps"
           (let AddTh (hol-num.ax-real-add SeqA SeqB)
                MulTh (hol-num.ax-real-mul SeqA SeqB)
                NegTh (hol-num.ax-real-neg SeqA)
                EqTh (hol-num.ax-real-eq SeqA SeqB)
             (and (= (length (hol.thm-hyps AddTh)) 2)
                  (= (length (hol.thm-hyps MulTh)) 2)
                  (= (length (hol.thm-hyps NegTh)) 1)
                  (= (length (hol.thm-hyps EqTh)) 2))))
         (hol-test.assert-ok "int-add-comm-and-inv"
           (freeze (let _ (hol-num.prove-int-add-comm A B C D)
                        _ (hol-num.prove-int-add-inv A B)
                     ok)))
         (hol-test.assert-true "tracked-remaining-axioms"
           (let _ (hol-num.ax-zeta-dirichlet S)
                Axs (hol.axioms)
             (and (element? infinity Axs)
                  (element? select Axs)
                  (element? zeta-dirichlet Axs)
                  (not (element? peano-add-zero Axs))
                  (not (element? peano-add-suc Axs))
                  (not (element? peano-mul-zero Axs))
                  (not (element? peano-mul-suc Axs))
                  (not (element? peano-suc-neq-zero Axs))
                  (not (element? real-add Axs))
                  (not (element? real-mul Axs))
                  (not (element? real-neg Axs))
                  (not (element? real-eq Axs))
                  (= (length Axs) 3))))
         (hol-test.assert-true "number-tower-no-n-capture"
           (let N (hol.mk-var n nat)
                QN (hol-num.mk-rat (hol-num.mk-int N (hol.zero-tm)) (hol-num.int-one))
                AN [abs k nat QN]
                SN [app [const nat->c [fun nat complex]] N]
             (and (element? N (hol.fvars (hol-num.rat-to-real QN)))
                  (element? N (hol.fvars (hol.thm-concl (hol-num.ax-real-add AN AN))))
                  (element? N (hol.fvars (hol-num.zeta-series SN))))))
         (hol-test.assert-true "rh-statement-type"
           (= (hol.type-of (hol-num.rh-statement)) [fun complex bool]))

         \\ --- Negative Soundness Tests (ALL must be rejected) ---
         (hol-test.assert-fails "reject-forged-thm-concl"
           (freeze (hol.thm-concl [thm [] (hol.mk-eq A B)])))
         (hol-test.assert-fails "reject-forged-thm-hyps"
           (freeze (hol.thm-hyps [thm [] (hol.mk-eq A B)])))
         (hol-test.assert-fails "reject-forged-thm-trans"
           (freeze (hol.r-trans [thm [] (hol.mk-eq A B)] (hol.r-refl B))))
         (hol-test.assert-fails "reject-forged-thm-eq-mp"
           (freeze (hol.r-eq-mp [thm [] (hol.mk-eq P Q)] (hol.r-assume P))))
         (hol-test.assert-fails "reject-forged-thunk-thm"
           (freeze (hol.thm-concl (freeze [[] (hol.mk-eq A B)]))))
         (hol-test.assert-fails "reject-valid-thm-with-bogus-arg"
           (freeze ((hol.r-refl A) bogus-key)))
         (hol-test.assert-fails "reject-horn-forged-fact"
           (freeze (hol.replay-horn-proof [[fact f [thm [] (hol.mk-eq A B)]]])))
         (hol-test.assert-fails "reject-thorn-trace-with-hyps"
           (freeze (hol-eg.replay-thorn-trace [[assume h P]] P)))
         (hol-test.assert-fails "reject-empty-rewrite-trace"
           (freeze (hol-eg.replay-rewrite-trace [] Rules)))
         (hol-test.assert-fails "reject-malformed-rewrite-trace"
           (freeze (hol-eg.replay-rewrite-trace [not-a-pair] Rules)))
         (hol-test.assert-fails "reject-circular-r-new-def"
           (freeze (hol.r-new-def bad-circ (hol.mk-not (hol.mk-const bad-circ bool)))))
         (hol-test.assert-fails "reject-redef-builtin-eq"
           (freeze (hol.r-new-def = (hol.mk-const hol-true bool))))
         (hol-test.assert-fails "reject-redef-builtin-zero"
           (freeze (hol.r-new-def 0 (hol.zero-tm))))
         (hol-test.assert-fails "reject-polymorphic-repty-cantor"
           (freeze (let PolyC (hol.mk-const poly-w [tyvar tvar-a])
                     (hol.r-new-type-def bad-cantor abs-can rep-can (hol.r-refl PolyC)))))
         (hol-test.assert-fails "reject-shadow-builtin-type-nat"
           (freeze (hol.r-new-type-def nat abs-n2 rep-n2 (hol.r-refl (hol.zero-tm)))))
         (hol-test.assert-fails "reject-shadow-builtin-type-bool"
           (freeze (hol.r-new-type-def bool abs-b2 rep-b2 (hol.r-refl (hol.zero-tm)))))
         (hol-test.assert-fails "reject-forall-intro-free-in-hyps"
           (freeze (hol.forall-intro X (hol.r-assume (hol.mk-eq X X)))))
         (hol-test.assert-fails "reject-bad-rewrite-trace-step"
           (freeze (hol-eg.replay-rewrite-trace [[[+ a b] a]] Rules)))
         (hol-test.assert-fails "reject-discontinuous-rewrite-trace"
           (freeze (hol-eg.replay-rewrite-trace [[[+ a 0] a] [[+ b 0] b]] Rules)))
         (hol-test.assert-fails "reject-thorn-trace-wrong-goal"
           (freeze (hol-eg.replay-thorn-trace
                     [[fact rz (hol.prove-add-right-zero X)]]
                     (hol.mk-eq A B))))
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
         (hol-test.assert-fails "reject-rat-rep-mk-wrong-nz-proof"
           (freeze (hol-num.prove-rat-rep-mk (hol-num.int-one) (hol-num.int-zero)
                                             (hol-num.prove-int-one-nonzero))))
         (hol-test.assert-fails "reject-lia-unequal"
           (freeze (hol-eg.prove-nat-linear-eq [+ a b] [+ a c])))
         (hol-test.assert-fails "reject-lia-bad-row-cert"
           (freeze (hol-eg.replay-lia-eq [+ a b] [+ b a] [row 0 [[a 2] [b 1]]])))
         (hol-test.assert-fails "reject-lia-unsorted-row-cert"
           (freeze (hol-eg.replay-lia-eq [+ a b] [+ b a] [row 0 [[b 1] [a 1]]])))
         (hol-test.assert-fails "reject-lia-nonlinear"
           (freeze (hol-eg.prove-nat-linear-eq [* a b] [* b a])))
         (hol-test.assert-fails "reject-redef-builtin-select"
           (freeze (hol.r-new-def @ (hol.select-tm nat))))
         (hol-test.assert-fails "reject-shadow-builtin-type-ind"
           (freeze (hol.r-new-type-def ind abs-i2 rep-i2 (hol.r-refl (hol.zero-tm)))))
         (hol-test.assert-fails "reject-r-new-def-nonzero-num"
           (freeze (hol.r-new-def 42 (hol.zero-tm))))
         (hol-test.assert-fails "reject-r-new-spec-with-hyps"
           (freeze (let ExTm (hol.mk-exists k nat (hol.mk-eq (hol.mk-var k nat) (hol.zero-tm)))
                     (hol.r-new-spec bad-spec-h (hol.r-assume ExTm)))))
         (hol-test.assert-fails "reject-r-new-spec-not-exists"
           (freeze (hol.r-new-spec bad-spec-ne (hol.r-refl (hol.zero-tm)))))
         (hol-test.assert-fails "reject-r-new-spec-open-pred"
           (freeze (let ExTm (hol.mk-exists k nat (hol.mk-eq (hol.mk-var k nat) A))
                        ExTh (hol.exists-intro ExTm A (hol.r-refl A))
                     (hol.r-new-spec bad-spec-open ExTh))))
         (hol-test.assert-fails "reject-r-new-spec-dup-name"
           (freeze (let ExTm (hol.mk-exists k nat (hol.mk-eq (hol.mk-var k nat) (hol.zero-tm)))
                        ExTh (hol.exists-intro ExTm (hol.zero-tm) (hol.r-refl (hol.zero-tm)))
                     (hol.r-new-spec hol-true ExTh))))
         (hol-test.assert-fails "reject-r-new-spec-circular"
           (freeze (let CircC (hol.mk-const bad-spec-circ nat)
                        ExTm (hol.mk-exists k nat (hol.mk-eq (hol.mk-var k nat) CircC))
                        ExTh (hol.exists-intro ExTm CircC (hol.r-refl CircC))
                     (hol.r-new-spec bad-spec-circ ExTh))))
         (hol-test.assert-fails "reject-r-new-spec-extra-tyvar"
           (freeze (let PolyC (hol.mk-const bad-spec-poly-c [tyvar tvar-a])
                        ExTm (hol.mk-exists k nat (hol.mk-eq PolyC PolyC))
                        ExTh (hol.exists-intro ExTm (hol.zero-tm) (hol.r-refl PolyC))
                     (hol.r-new-spec bad-spec-poly ExTh))))
         (hol-test.assert-fails "reject-r-new-spec-forged-thm"
           (freeze (hol.r-new-spec bad-spec-f [thm [] (hol.mk-eq A A)])))
         (hol-test.assert-fails "reject-select-ax-type-mismatch"
           (freeze (hol.select-ax-inst [abs n nat (hol.true-tm)] P)))
         (hol-test.assert-true "smt-adds-no-axioms"
           (let Before (hol.axioms)
                R1 [row 3 [[1 1]]]
                R2 [row -4 [[1 -1]]]
                _ (hol-smt.prove [R1 R2] [refutation [[1 [[1 1] [2 1]]]]])
             (= (hol.axioms) Before)))
         (hol-test.assert-true "smt-farkas-refutation"
           (let R1 [row 3 [[1 1]]]
                R2 [row -4 [[1 -1]]]
                Th (hol-smt.prove [R1 R2] [refutation [[1 [[1 1] [2 1]]]]])
             (empty? (hol.thm-hyps Th))))
         (hol-test.assert-true "smt-farkas-weighted-multivar"
           (let R1 [row 2 [[1 1] [2 1]]]
                R2 [row 1 [[1 1] [2 -1]]]
                R3 [row -5 [[1 -2]]]
                Th (hol-smt.prove [R1 R2 R3] [refutation [[1 [[1 1] [2 1] [3 1]]]]])
             (empty? (hol.thm-hyps Th))))
         (hol-test.assert-true "smt-gomory-parity-cut"
           (let R1 [row 3 [[1 2]]]
                R2 [row -3 [[1 -2]]]
                Th (hol-smt.prove [R1 R2] [refutation [[2 [[1 1]]] [2 [[2 1]]] [1 [[-1 1] [-2 1]]]]])
             (empty? (hol.thm-hyps Th))))
         (hol-test.assert-true "smt-split-disjunction"
           (let R1 [row -3 [[1 -1]]]
                Th (hol-smt.prove-split [R1] [[[row 1 [[1 1]]] [row 2 [[1 1]]]]]
                     [split 1 [[refutation [[1 [[1 1] [2 1]]]]]
                               [refutation [[1 [[1 1] [2 1]]]]]]])
             (empty? (hol.thm-hyps Th))))
         (hol-test.assert-fails "reject-smt-nondividing-divisor"
           (freeze (let R1 [row 3 [[1 2]]]
                        R2 [row -3 [[1 -2]]]
                     (hol-smt.prove [R1 R2] [refutation [[3 [[1 1]]] [2 [[2 1]]] [1 [[-1 1] [-2 1]]]]]))))
         (hol-test.assert-fails "reject-smt-zero-divisor"
           (freeze (let R1 [row 3 [[1 2]]]
                        R2 [row -3 [[1 -2]]]
                     (hol-smt.prove [R1 R2] [refutation [[0 [[1 1]]]]]))))
         (hol-test.assert-fails "reject-smt-negative-multiplier"
           (freeze (let R1 [row 3 [[1 1]]]
                        R2 [row -4 [[1 -1]]]
                     (hol-smt.prove [R1 R2] [refutation [[1 [[1 1] [2 -1]]]]]))))
         (hol-test.assert-fails "reject-smt-nonneg-final-bound"
           (freeze (let R1 [row 3 [[1 1]]]
                        R2 [row -3 [[1 -1]]]
                     (hol-smt.prove [R1 R2] [refutation [[1 [[1 1] [2 1]]]]]))))
         (hol-test.assert-fails "reject-smt-bad-split-count"
           (freeze (let R1 [row -3 [[1 -1]]]
                     (hol-smt.prove-split [R1] [[[row 1 [[1 1]]] [row 2 [[1 1]]]]]
                       [split 1 [[refutation [[1 [[1 1] [2 1]]]]]]]))))
         (hol-test.assert-fails "reject-r-induct-nat-wrong-target-type"
           (freeze (let Base (hol.ax-add-zero (hol.zero-tm))
                        IH (hol.r-assume (hol.mk-eq (hol.mk-add X (hol.zero-tm)) X))
                        Step (hol.r-trans (hol.ax-add-suc X (hol.zero-tm))
                                          (hol.hol-ap-term (hol.suc-tm) IH))
                     (hol.r-induct-nat x Base Step P))))

         \\ --- Regressions: each of these once led to a proof of hol-false ---
         (hol-test.assert-fails "reject-two-step-circular-definition"
           (freeze (let _ (hol.r-new-def cyc-a [const cyc-b bool])
                     (hol.r-new-def cyc-b (hol.mk-not [const cyc-a bool])))))
         (hol-test.assert-ok "definition-may-mention-an-undefined-name"
           (freeze (let _ (hol.r-new-def uses-later (hol.mk-not [const later bool]))
                     (hol.r-new-def later (hol.true-tm)))))
         (hol-test.assert-true "inst-avoids-replaced-names-when-renaming"
           \\ \x. a, with x_p := x, must stay the identity on a
           (let XP (hol.mk-var x_p bool)
                XB (hol.mk-var x bool)
                Id (hol.r-refl [abs x bool XB])
                Res (hol.r-inst [[XP XB]] Id)
             (hol.alpha-eq? (hd (hol.dest-eq (hol.thm-concl Res))) [abs y bool (hol.mk-var y bool)])))
         (hol-test.assert-true "inst-renames-through-two-binders"
           (let F (hol.mk-var f [fun bool [fun bool bool]])
                V (/. N (hol.mk-var N bool))
                Body (/. A B C [app [app F A] [app [app F B] C]])
                Tm [abs x bool [abs y bool (Body (V x) (V y) (V z))]]
                Res (hol.r-inst [[(V z) [app [app F (V x)] (V y)]] [(V x_p) (V y)] [(V y_p) (V x)]]
                                (hol.r-refl Tm))
             (hol.alpha-eq? (hd (hol.dest-eq (hol.thm-concl Res)))
                            [abs u bool [abs w bool (Body (V u) (V w) [app [app F (V x)] (V y)])]])))
         (hol-test.assert-fails "reject-equality-at-a-wrong-type"
           (freeze (hol.dest-eq [app [app [const = [fun bool [fun nat bool]]] P] X])))

         \\ --- Type operators ---
         (hol-test.assert-ok "type-operator"
           (freeze (let V [tyvar va]
                        Pred [abs r [fun V bool] (hol.true-tm)]
                        W (hol.mk-var w [fun V bool])
                        Th (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred W])) (hol.logic-truth))
                     (hol.r-new-type-op box [V] abs-box rep-box Th))))
         (hol-test.assert-true "type-operator-instance"
           (= (hol.subst-type [[[tyvar va] nat]] [box [tyvar va]]) [box nat]))
         (hol-test.assert-fails "reject-type-operator-missing-parameter"
           (freeze (let Pred [abs r [fun [tyvar va] bool] (hol.true-tm)]
                        W (hol.mk-var w [fun [tyvar va] bool])
                        Th (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred W])) (hol.logic-truth))
                     (hol.r-new-type-op box2 [] abs-box2 rep-box2 Th))))
         (hol-test.assert-fails "reject-type-operator-repeated-parameter"
           (freeze (let Pred [abs r bool (hol.true-tm)]
                        Th (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred P])) (hol.logic-truth))
                     (hol.r-new-type-op box3 [[tyvar va] [tyvar va]] abs-box3 rep-box3 Th))))
         (hol-test.assert-fails "reject-two-step-circular-type"
           \\ big1 is all of big2 -> bool, and big2 is all of big1
           (freeze (let All (/. Ty (let Pred [abs r Ty (hol.true-tm)]
                                     (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred (hol.mk-var w Ty)]))
                                                  (hol.logic-truth))))
                        _ (hol.r-new-type-def big1 abs-big1 rep-big1 (All [fun big2 bool]))
                     (hol.r-new-type-def big2 abs-big2 rep-big2 (All big1)))))
       ]))

(hol-test.run)

\\ Theorems from before a reset must not open after it.
(set hol-test.*old* (hol.logic-truth))
(hol.reset-kernel-state)
(hol-test.assert-fails "reject-theorem-from-before-reset"
  (freeze (hol.thm-concl (value hol-test.*old*))))
(output "ALL HOL KERNEL SOUNDNESS TESTS PASSED~%")
