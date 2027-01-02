\\ tools/hol-theory.shen
\\ The facts the simplifier always uses, and if, pairs, sequences and recursion
\\ over nat. Everything is proved; the axioms are HOL Light's three.

(set hol.*theory-epoch* -1)

(define hol.init-theory
  -> (if (= (value hol.*theory-epoch*) (hol.kernel-epoch))
         ok
         (do (hol.init-logic)
             (hol.init-nat)
             (set hol.*basic* [[] [] 3])
             (hol.declare-builtins)
             (hol.prove-bool-facts)
             (hol.prove-nat-facts)
             (hol.define-if)
             (hol.define-pairs)
             (hol.define-sequences)
             (hol.define-nat-rec)
             (hol.define-trees)
             (hol.define-simple-recursors)
             (set hol.*theory-epoch* (hol.kernel-epoch))
             ok)))

(define hol.declare-builtins
  -> (let B2 (hol.ty [bool -> bool -> bool])
          N2 (hol.ty [nat -> nat -> nat])
          A (hol.ty 'a)
       (do (hol.declare = (hol.ty ['a -> 'a -> bool]))
           (hol.declare hol-true bool)
           (hol.declare hol-false bool)
           (hol.declare conj B2)
           (hol.declare disj B2)
           (hol.declare ==> B2)
           (hol.declare ~ (hol.ty [bool -> bool]))
           (hol.declare ! (hol.ty [['a -> bool] -> bool]))
           (hol.declare @ (hol.ty [['a -> bool] -> 'a]))
           (hol.declare 0 nat)
           (hol.declare suc (hol.ty [nat -> nat]))
           (hol.declare + N2)
           (hol.declare * N2)
           ok)))

\\ |- L = R, from a function taking R to L and one taking L to R.
(define hol.prove-iff
  L R ToL ToR -> (let L1 (hol.fm L)
                      R1 (hol.fm R)
                   (hol.iff (ToL (hol.r-assume R1)) (ToR (hol.r-assume L1)))))

(define hol.prove-bool-facts
  -> (let P [var p bool]
          Q [var q bool]
          R [var r bool]
          T (hol.logic-truth)
          AsP (hol.r-assume P)
          AsF (hol.r-assume (hol.false-tm))
          X [var x (hol.ty 'a)]
          NotNot (hol.prove-iff [~ [~ p]] [: p bool]
                   (/. H (hol.not-intro (hol.r-disch (hol.mk-not P)
                                          (hol.not-elim (hol.r-assume (hol.mk-not P)) H))))
                   (fn hol.dne))
          ImpCong (let PQR (hol.fm [==> p [= [: q bool] r]])
                       Eq (hol.r-mp (hol.r-assume PQR) AsP)
                       Fwd (hol.r-disch P (hol.r-eq-mp Eq (hol.r-mp (hol.r-assume (hol.fm [==> p q])) AsP)))
                       Bwd (hol.r-disch P (hol.r-eq-mp (hol.hol-sym Eq)
                                            (hol.r-mp (hol.r-assume (hol.fm [==> p r])) AsP)))
                    (hol.r-disch PQR (hol.iff Bwd Fwd)))
       (do (hol.save not-not NotNot)
           (hol.save imp-cong ImpCong)
           (hol.simp-always
             [NotNot
              (hol.hol-eqt-intro (hol.r-refl X))
              (hol.prove-iff [and true p] [: p bool] (/. H (hol.conj-intro T H)) (fn hol.conj-elimr))
              (hol.prove-iff [and p true] [: p bool] (/. H (hol.conj-intro H T)) (fn hol.conj-eliml))
              (hol.prove-iff [and false p] false (/. H (hol.efq H (hol.fm [and false p]))) (fn hol.conj-eliml))
              (hol.prove-iff [and p false] false (/. H (hol.efq H (hol.fm [and p false]))) (fn hol.conj-elimr))
              (hol.prove-iff [and p p] [: p bool] (/. H (hol.conj-intro H H)) (fn hol.conj-eliml))
              (hol.hol-eqt-intro (hol.or-introl T P))
              (hol.hol-eqt-intro (hol.or-intror P T))
              (hol.prove-iff [or false p] [: p bool] (/. H (hol.or-intror (hol.false-tm) H))
                (/. H (hol.or-elim H (hol.r-disch (hol.false-tm) (hol.efq AsF P)) (hol.r-disch P AsP))))
              (hol.prove-iff [or p false] [: p bool] (/. H (hol.or-introl H (hol.false-tm)))
                (/. H (hol.or-elim H (hol.r-disch P AsP) (hol.r-disch (hol.false-tm) (hol.efq AsF P)))))
              (hol.prove-iff [or p p] [: p bool] (/. H (hol.or-introl H P))
                (/. H (hol.or-elim H (hol.r-disch P AsP) (hol.r-disch P AsP))))
              (hol.prove-iff [==> true p] [: p bool] (/. H (hol.r-disch (hol.true-tm) H)) (/. H (hol.r-mp H T)))
              (hol.hol-eqt-intro (hol.r-disch (hol.false-tm) (hol.efq AsF P)))
              (hol.hol-eqt-intro (hol.r-disch P T))
              (hol.hol-eqt-intro (hol.r-disch P AsP))
              (hol.prove-iff [==> p false] [~ p] (/. H (hol.r-disch P (hol.not-elim H AsP))) (fn hol.not-intro))
              (hol.prove-iff [~ true] false (/. H (hol.efq H (hol.fm [~ true]))) (/. H (hol.not-elim H T)))
              (hol.hol-eqt-intro (hol.not-intro (hol.r-disch (hol.false-tm) AsF)))
              (hol.prove-iff [= p true] [: p bool] (fn hol.hol-eqt-intro) (fn hol.hol-eqt-elim))
              (hol.prove-iff [= true p] [: p bool] (/. H (hol.hol-sym (hol.hol-eqt-intro H)))
                                                   (/. H (hol.hol-eqt-elim (hol.hol-sym H))))
              (hol.prove-iff [= p false] [~ p] (fn hol.eqf-intro)
                (/. H (hol.not-intro (hol.r-disch P (hol.r-eq-mp H AsP)))))
              (hol.prove-iff [= false p] [~ p] (/. H (hol.hol-sym (hol.eqf-intro H)))
                (/. H (hol.not-intro (hol.r-disch P (hol.r-eq-mp (hol.hol-sym H) AsP)))))
              (hol.iff (hol.forall-intro X AsP)
                       (hol.forall-elim X (hol.r-assume (hol.mk-forall x (hol.ty 'a) P))))
              (hol.select-eq false)
              (hol.select-eq true)])
           (hol.simp-always
             [(hol.prove [= [~ [or p q]] [and [~ p] [~ q]]] (hol.cases-script))
              (hol.prove [= [~ [and p q]] [==> p [~ q]]] (hol.cases-script))
              (hol.prove [= [~ [==> p q]] [and p [~ q]]] (hol.cases-script))])
           (hol.save forall-one-point (hol.forall-one-point false))
           (hol.save forall-one-point-sym (hol.forall-one-point true))
           (hol.exists-facts)
           (hol.simp-always
             [(hol.prove [= [==> [and p q] r] [==> p [==> q r]]] (hol.cases-script))]))))

\\ |- (!z. z = a ==> p z) = p a, or with a = z if Flip
(define hol.forall-one-point
  Flip ->
    (let Ty (hol.ty 'a)
         A [var a Ty]
         Z [var z Ty]
         P [var p [fun Ty bool]]
         PA [app P A]
         PZ [app P Z]
         Eq (if Flip (hol.mk-eq A Z) (hol.mk-eq Z A))
         ZA (if Flip (hol.hol-sym (hol.r-assume Eq)) (hol.r-assume Eq))
         All (hol.r-assume (hol.mk-forall z Ty (hol.mk-imp Eq PZ)))
      (hol.iff (hol.forall-intro Z (hol.r-disch Eq
                 (hol.r-eq-mp (hol.hol-ap-term P (hol.hol-sym ZA)) (hol.r-assume PA))))
               (hol.r-mp (hol.forall-elim A All) (hol.r-refl A)))))

\\ exists-const      |- (?z. p) = p
\\ exists-one-point  |- (!z. p z ==> z = a) ==> (?z. p z) = p a
(define hol.exists-facts
  -> (let Ty (hol.ty 'a)
          A [var a Ty]
          Z [var z Ty]
          P [var p [fun Ty bool]]
          Q [var p bool]
          ExQ (hol.mk-exists z Ty Q)
          Ex (hol.mk-exists z Ty [app P Z])
          Only (hol.mk-forall z Ty (hol.mk-imp [app P Z] (hol.mk-eq Z A)))
          Chosen (hol.beta-thm (hol.exists-select-pred (hol.r-assume Ex)))
          Sel (hd (tl (tl (hol.thm-concl Chosen))))
          SelA (hol.r-mp (hol.forall-elim Sel (hol.r-assume Only)) Chosen)
       (do (hol.save exists-const
             (hol.iff (hol.exists-intro ExQ Z (hol.r-assume Q))
                      (hol.beta-thm (hol.exists-select-pred (hol.r-assume ExQ)))))
           (hol.save exists-one-point
             (hol.r-disch Only
               (hol.iff (hol.exists-intro Ex A (hol.r-assume [app P A]))
                        (hol.r-eq-mp (hol.hol-ap-term P SelA) Chosen)))))))

\\ Decide a formula about p and q by trying their values.
(define hol.cases-script
  -> [(hol.by-cases hp p) (hol.by-cases hq q) (hol.simp [])])

\\ |- (@z. z = x) = x, or with z = x reversed.
(define hol.select-eq
  Flip -> (let Z [var z (hol.ty 'a)]
               X [var x (hol.ty 'a)]
               Pred [abs z (hol.ty 'a) (if Flip (hol.mk-eq X Z) (hol.mk-eq Z X))]
               Sel [app (hol.select-tm (hol.ty 'a)) Pred]
               Holds (hol.r-eq-mp (hol.hol-sym (hol.hol-beta-conv [app Pred X])) (hol.r-refl X))
               Th (hol.r-eq-mp (hol.hol-beta-conv [app Pred Sel])
                               (hol.r-mp (hol.select-ax-inst Pred X) Holds))
            (if Flip (hol.hol-sym Th) Th)))

(define hol.prove-nat-facts
  -> (let M [var m nat]
          N [var n nat]
          SucInj (hol.prove-iff [= [suc m] [suc n]] [= [: m nat] n]
                   (/. H (hol.hol-ap-term (hol.suc-tm) H))
                   (/. H (hol.r-mp (hol.ax-suc-inj M N) H)))
       (do (hol.save nat.induct (hol.nat-induct-thm))
           (hol.register-type nat [nat] [] [[0 []] [suc [nat]]])
           (hol.simp-always [SucInj (hol.ax-suc-neq-zero N)
                             (hol.ax-add-zero N) (hol.ax-add-suc M N)
                             (hol.ax-mul-zero N) (hol.ax-mul-suc M N)])
           (hol.theorem nat.cases [! n [or [= n 0] [? m [= n [suc m]]]]]
             [(fn hol.induct) [cases [(hol.simp [])]
                                  [(hol.intros [n h]) (hol.simp []) (hol.exists n) (hol.simp [])]]]))))

\\ --- if ---

(define hol.define-if
  -> (let Def (hol.def cond (hol.tm [lam c x y [@ z [and [==> c [= z x]] [==> [~ c] [= z y]]]]]))
       (do (hol.simp-always [(hol.prove [= [cond true x y] x] [(hol.rewrite [Def])])
                             (hol.prove [= [cond false x y] y] [(hol.rewrite [Def])])])
           (hol.simp-always [(hol.prove [= [cond c x x] x]
                               [(hol.by-cases h c) (hol.simp [])])]))))

\\ --- New types ---

\\ The type of the values satisfying Pred, with a witness and a script that
\\ shows it satisfies it. The answer is |- (Pred r) = (Rep (Abs r) = r), and
\\ the simplifier learns Abs (Rep a) = a.
(define hol.new-type
  Name Params Abs Rep Pred Witness Script ->
    (let Claim [app Pred Witness]
         Beta (hol.hol-beta-conv Claim)
         Holds (hol.r-eq-mp (hol.hol-sym Beta) (hol.prove-fm (hol.rhs Beta) Script))
         Ths (hol.r-new-type-op Name (map (/. P (hol.ty P)) Params) Abs Rep Holds)
         AbsRep (hd Ths)
         RepAbs (hd (tl Ths))
         RepTy (hol.type-of Witness)
         NewTy (hol.type-of (hol.rhs AbsRep))
         _ (hol.declare Abs [fun RepTy NewTy])
         _ (hol.declare Rep [fun NewTy RepTy])
         _ (hol.simp-always [AbsRep])
      (hol.r-trans (hol.hol-sym (hol.hol-beta-conv (hol.lhs RepAbs))) RepAbs)))

\\ |- Pred (Rep p), from |- (Pred r) = (Rep (Abs r) = r)
(define hol.rep-holds
  RepAbs -> (let R (hd (tl (hol.dest-eq (hol.rhs RepAbs))))
                 Rep (hol.head (hd (hol.args (hol.rhs RepAbs))))
                 P [var p (hd (tl (hol.type-of Rep)))]
                 At (hol.r-inst [[R [app Rep P]]] RepAbs)
              (hol.r-eq-mp (hol.hol-sym At)
                           (hol.hol-eqt-elim (hol.conv-thm (hol.simp-conv (value hol.*basic*) (hol.rhs At))
                                                           (hol.rhs At))))))

\\ |- (Rep a = Rep b) = (a = b), for a type whose Abs (Rep a) = a is known
(define hol.rep-inj
  RepAbs -> (let AbsRep (hol.rhs RepAbs)
                 Rep (hol.head (hd (hol.args AbsRep)))
                 Abs (hol.head (hd (hol.args (hd (hol.args AbsRep)))))
                 Ty (hd (tl (hol.type-of Rep)))
                 A [var a Ty]
                 B [var b Ty]
                 Fwd (hol.simp-thm [] (hol.hol-ap-term Abs (hol.r-assume (hol.mk-eq [app Rep A] [app Rep B]))))
              (hol.iff (hol.hol-ap-term Rep (hol.r-assume (hol.mk-eq A B))) Fwd)))

\\ --- Pairs ---

(define hol.define-pairs
  -> (let RepAbs (hol.new-type prod ['a 'b] abs-prod rep-prod
                   (hol.tm [lam [r ['a -> 'b -> bool]]
                             [? x y [= r [lam a b [and [= a x] [= b y]]]]]])
                   (hol.tm [lam [a 'a] [b 'b] [and [= a x] [= b y]]])
                   [(hol.exists x) (hol.exists y) (hol.simp [])])
          Pair (hol.def pair (hol.tm [lam x y [abs-prod [lam a b [and [= a x] [= b y]]]]]))
          Rep (hol.prove [= [rep-prod [pair x y]] [lam a b [and [= a x] [= b y]]]]
                [(hol.rewrite [Pair (hol.hol-sym RepAbs)]) (hol.exists x) (hol.exists y) (hol.simp [])])
       (do (hol.theorem pair-inj [= [= [pair x y] [pair u v]] [and [= x u] [= y v]]]
             [(hol.by-cases h [= [pair x y] [pair u v]])
              [cases
                [(hol.have k [= [rep-prod [pair x y] x y] [rep-prod [pair u v] x y]]
                             [(hol.simp [])])
                 (hol.drop h) (hol.simp-at k [Rep]) (hol.simp [])]
                [(hol.simp []) (hol.intros [hx hy]) (hol.simp-at h []) (hol.simp [])]]])
           (hol.simp-always [(hol.thm pair-inj)])
           (let Fst (hol.def fst (hol.tm [lam p [@ x [? y [= p [pair x y]]]]]))
                Snd (hol.def snd (hol.tm [lam p [@ y [? x [= p [pair x y]]]]]))
             (hol.simp-always [(hol.prove [= [fst [pair x y]] x] [(hol.rewrite [Fst])])
                               (hol.prove [= [snd [pair x y]] y] [(hol.rewrite [Snd])])]))
           (hol.theorem prod.cases [! p [? x y [= p [pair x y]]]]
             [(hol.intros [p])
              (hol.note k (hol.rep-holds RepAbs))
              (hol.destruct k [x k1]) (hol.destruct k1 [y k2])
              (hol.exists x) (hol.exists y)
              (hol.use k2 (/. H (hol.note e (hol.simp-thm [] (hol.hol-ap-term (hol.tm abs-prod) H)))))
              (hol.drop k2) (hol.rewrite [Pair]) (hol.simp [])])
           (hol.register-type prod [prod] ['a 'b] [[pair (map (fn hol.ty) ['a 'b])]])
           (hol.theorem prod.induct [! q [==> [! x y [q [pair x y]]] [! p [q p]]]]
             [(hol.intros [q h p]) (hol.note c (hol.forall-elim [var p (hol.ty [prod 'a 'b])] (hol.thm prod.cases)))
              (hol.destruct c [x c1]) (hol.destruct c1 [y c2]) (hol.simp [])]))))

\\ --- Sequences: scons x s is x, s 0, s 1, ... ---

(define hol.define-sequences
  -> (let Pred (hol.def pred (hol.tm [lam n [@ m [= n [suc m]]]]))
          PredSuc (hol.prove [= [pred [suc n]] n] [(hol.rewrite [Pred])])
          _ (hol.simp-always [PredSuc])
          Scons (hol.def scons (hol.tm [lam x s n [if [= n 0] x [s [pred n]]]]))
          At0 (hol.prove [= [scons x s 0] x] [(hol.rewrite [Scons])])
          AtSuc (hol.prove [= [scons x s [suc n]] [s n]] [(hol.rewrite [Scons])])
          _ (hol.simp-always [At0 AtSuc])
          Arb (hol.def arb (hol.tm [@ [x 'a] true]))
       (do (hol.theorem scons-inj [= [= [scons x s] [scons y t]] [and [= x y] [= s t]]]
             [(hol.by-cases h [= [scons x s] [scons y t]])
              [cases
                [(hol.apply-both h0 h [0])
                 (hol.have h1 [= s t]
                   [(hol.ext n)
                    (hol.apply-both hn h [[suc n]])
                    (hol.drop h) (hol.simp-at hn []) (hol.simp [])])
                 (hol.drop h) (hol.simp-at h0 []) (hol.simp [])]
                [(hol.simp []) (hol.intros [hx hy]) (hol.simp-at h []) (hol.simp [])]]])
           (hol.simp-always [(hol.thm scons-inj)]))))
