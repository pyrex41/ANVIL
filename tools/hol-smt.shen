\\ Zero-trust LCF proof replayer for shen-jit's lib/smt-proof.shen certificates.
\\
\\ Replays:
\\   (refutation ((D ((Line1 K1) (Line2 K2) ...)) ...))
\\   (split ChoiceIdx (Proof1 Proof2 ...))
\\ into Morris-sealed hol.thm objects over conservative hol-num integers (int),
\\ grounded solely in HOL Light's [select infinity] axioms.
\\
\\ Every row (row B ((X0 C0) ...)) denotes the exact HOL linear integer inequality:
\\   ?k:nat. (PosSum + k) + B_neg = B_pos + NegSum
\\ where PosSum / NegSum separate positive and negative terms of sum(C_i * x_i)
\\ using x_i = mk-int (fst (rep-int x_i)) (snd (rep-int x_i)).
\\ (Equivalently: sum(C_i * x_i) + mk-int(k, 0) = lit(B) in hol-num.int.)

\\ --- Pure-LCF Natural Number Helpers ---

(define hol-smt.mk-nat-lit
  0 -> (hol.zero-tm)
  N -> (hol.mk-suc (hol-smt.mk-nat-lit (- N 1))) where (and (integer? N) (> N 0))
  N -> (error "hol-smt.mk-nat-lit: expected non-negative integer, got ~A" N))

(define hol-smt.nat-lit-val
  [const 0 nat] -> 0
  [app [const suc [fun nat nat]] T] ->
    (let V (hol-smt.nat-lit-val T)
      (if (< V 0) -1 (+ V 1)))
  _ -> -1)

(define hol-smt.nat-lit?
  T -> (>= (hol-smt.nat-lit-val T) 0))

\\ Prove: |- a = b ==> (a + c = b + c)  and  |- a = b ==> (c + a = c + b)
(define hol-smt.ap-add
  Th1 Th2 -> (hol.hol-ap-term-2 (hol.add-tm) Th1 Th2))

(define hol-smt.ap-mul
  Th1 Th2 -> (hol.hol-ap-term-2 (hol.mul-tm) Th1 Th2))

\\ Prove: |- a + c = b + c ==> a = b  (induction on c)
(define hol-smt.prove-nat-add-cancel-r
  A B C ->
    (let VName (hol.fresh-name canc (append (hol.fvars A) (hol.fvars B)))
         K (hol.mk-var VName nat)
         Eq0 (hol.mk-eq (hol.mk-add A (hol.zero-tm)) (hol.mk-add B (hol.zero-tm)))
         EqGoal (hol.mk-eq A B)
         BaseHyp (hol.r-assume Eq0)
         BaseRes (hol.r-trans (hol.hol-sym (hol.prove-add-right-zero A))
                              (hol.r-trans BaseHyp (hol.prove-add-right-zero B)))
         Base (hol.r-disch Eq0 BaseRes)
         EqK (hol.mk-eq (hol.mk-add A K) (hol.mk-add B K))
         EqSK (hol.mk-eq (hol.mk-add A (hol.mk-suc K)) (hol.mk-add B (hol.mk-suc K)))
         IH (hol.r-assume (hol.mk-imp EqK EqGoal))
         StepHyp (hol.r-assume EqSK)
         SucEq (hol.r-trans (hol.hol-sym (hol.prove-add-right-suc A K))
                            (hol.r-trans StepHyp (hol.prove-add-right-suc B K)))
         Inj (hol.forall-elim (hol.mk-add B K)
                (hol.forall-elim (hol.mk-add A K) (hol.nat-suc-inj-thm)))
         UnSuc (hol.r-mp Inj SucEq)
         Step (hol.r-disch EqSK (hol.r-mp IH UnSuc))
      (hol.r-induct-nat VName Base Step C)))

\\ Prove: |- a + SUC m = 0 ==> false
(define hol-smt.prove-nat-add-suc-neq-zero
  A M ->
    (let Eq (hol.mk-eq (hol.mk-add A (hol.mk-suc M)) (hol.zero-tm))
         H (hol.r-assume Eq)
         S1 (hol.r-trans (hol.hol-sym (hol.prove-add-right-suc A M)) H)
         Neq (hol.forall-elim (hol.mk-add A M) (hol.nat-suc-neq-zero-thm))
      (hol.r-disch Eq (hol.not-elim Neq S1))))

\\ Prove: |- m * (SUC n) = m * n + m
(define hol-smt.prove-nat-mul-suc-r
  M N ->
    (let VName (hol.fresh-name msr (append (hol.fvars M) (hol.fvars N)))
         K (hol.mk-var VName nat)
         Z (hol.zero-tm)
         Base (hol.r-trans (hol.ax-mul-zero (hol.mk-suc N))
                           (hol.r-trans (hol.hol-sym (hol.ax-add-zero Z))
                                        (hol-smt.ap-add
                                          (hol.hol-sym (hol.ax-mul-zero N))
                                          (hol.r-refl Z))))
         IH (hol.r-assume (hol.mk-eq (hol.mk-mul K (hol.mk-suc N))
                                     (hol.mk-add (hol.mk-mul K N) K)))
         L1 (hol.ax-mul-suc K (hol.mk-suc N))
         L2 (hol-smt.ap-add (hol.r-refl (hol.mk-suc N)) IH)
         R1 (hol-smt.ap-add (hol.ax-mul-suc K N) (hol.r-refl (hol.mk-suc K)))
         \\ Show (SUC N) + ((K*N) + K) = (N + K*N) + (SUC K)
         A1 (hol.ax-add-suc N (hol.mk-add (hol.mk-mul K N) K))
         A2 (hol.hol-ap-term (hol.suc-tm)
              (hol.hol-sym (hol.prove-add-assoc N (hol.mk-mul K N) K)))
         A3 (hol.hol-sym (hol.prove-add-right-suc (hol.mk-add N (hol.mk-mul K N)) K))
         \\ Wait: R1 gives (N + K*N) + SUC K; A3 gives SUC ((N + K*N) + K) = (N + K*N) + SUC K.
         Mid (hol.r-trans (hol.r-trans L1 L2) (hol.r-trans A1 (hol.r-trans A2 A3)))
         Step (hol.r-trans Mid (hol.hol-sym R1))
      (hol.r-induct-nat VName Base Step M)))

\\ Wait: prove (a + b) + (c + d) = (a + c) + (b + d) cleanly
(define hol-smt.prove-nat-add-swap4
  A B C D ->
    (let P1 (hol.prove-add-assoc A B (hol.mk-add C D))
         P2 (hol-smt.ap-add (hol.r-refl A)
              (hol.r-trans (hol.hol-sym (hol.prove-add-assoc B C D))
                           (hol.r-trans (hol-smt.ap-add (hol.prove-add-comm B C) (hol.r-refl D))
                                        (hol.prove-add-assoc C B D))))
         P3 (hol.hol-sym (hol.prove-add-assoc A C (hol.mk-add B D)))
      (hol.r-trans P1 (hol.r-trans P2 P3))))

\\ Prove: |- m * (a + b) = m * a + m * b  (induction on m)
(define hol-smt.prove-nat-mul-dist-l
  M A B ->
    (let VName (hol.fresh-name mdl (append (hol.fvars M) (append (hol.fvars A) (hol.fvars B))))
         K (hol.mk-var VName nat)
         Z (hol.zero-tm)
         Base (hol.r-trans (hol.ax-mul-zero (hol.mk-add A B))
                           (hol.r-trans (hol.hol-sym (hol.ax-add-zero Z))
                                        (hol-smt.ap-add
                                          (hol.hol-sym (hol.ax-mul-zero A))
                                          (hol.hol-sym (hol.ax-mul-zero B)))))
         IH (hol.r-assume (hol.mk-eq (hol.mk-mul K (hol.mk-add A B))
                                     (hol.mk-add (hol.mk-mul K A) (hol.mk-mul K B))))
         L1 (hol.ax-mul-suc K (hol.mk-add A B))
         L2 (hol-smt.ap-add (hol.r-refl (hol.mk-add A B)) IH)
         Swap (hol-smt.prove-nat-add-swap4 A B (hol.mk-mul K A) (hol.mk-mul K B))
         R1 (hol-smt.ap-add (hol.ax-mul-suc K A) (hol.ax-mul-suc K B))
         Step (hol.r-trans (hol.r-trans L1 L2) (hol.r-trans Swap (hol.hol-sym R1)))
      (hol.r-induct-nat VName Base Step M)))

\\ Prove: |- (a + b) * c = a * c + b * c
(define hol-smt.prove-nat-mul-comm
  M N ->
    (let VName (hol.fresh-name mcm (append (hol.fvars M) (hol.fvars N)))
         K (hol.mk-var VName nat)
         Base (hol.r-trans (hol.ax-mul-zero N) (hol.hol-sym (hol.prove-mul-right-zero N)))
         IH (hol.r-assume (hol.mk-eq (hol.mk-mul K N) (hol.mk-mul N K)))
         L1 (hol.ax-mul-suc K N)
         L2 (hol-smt.ap-add (hol.r-refl N) IH)
         L3 (hol.prove-add-comm N (hol.mk-mul N K))
         R1 (hol-smt.prove-nat-mul-suc-r N K)
         Step (hol.r-trans (hol.r-trans L1 (hol.r-trans L2 L3)) (hol.hol-sym R1))
      (hol.r-induct-nat VName Base Step M)))

(define hol-smt.prove-nat-mul-dist-r
  A B C ->
    (let C1 (hol-smt.prove-nat-mul-comm (hol.mk-add A B) C)
         D1 (hol-smt.prove-nat-mul-dist-l C A B)
         C2 (hol-smt.ap-add (hol-smt.prove-nat-mul-comm C A)
                            (hol-smt.prove-nat-mul-comm C B))
      (hol.r-trans C1 (hol.r-trans D1 C2))))

\\ Prove: |- (a * b) * c = a * (b * c)  (induction on a)
(define hol-smt.prove-nat-mul-assoc
  A B C ->
    (let VName (hol.fresh-name mas (append (hol.fvars A) (append (hol.fvars B) (hol.fvars C))))
         K (hol.mk-var VName nat)
         Base (hol.r-trans (hol-smt.ap-mul (hol.ax-mul-zero B) (hol.r-refl C))
                           (hol.r-trans (hol.ax-mul-zero C)
                                        (hol.hol-sym (hol.ax-mul-zero (hol.mk-mul B C)))))
         IH (hol.r-assume (hol.mk-eq (hol.mk-mul (hol.mk-mul K B) C)
                                     (hol.mk-mul K (hol.mk-mul B C))))
         L1 (hol-smt.ap-mul (hol.ax-mul-suc K B) (hol.r-refl C))
         L2 (hol-smt.prove-nat-mul-dist-r B (hol.mk-mul K B) C)
         L3 (hol-smt.ap-add (hol.r-refl (hol.mk-mul B C)) IH)
         R1 (hol.ax-mul-suc K (hol.mk-mul B C))
         Step (hol.r-trans (hol.r-trans L1 (hol.r-trans L2 L3)) (hol.hol-sym R1))
      (hol.r-induct-nat VName Base Step A)))

\\ --- Fast Pure-LCF Nat Monomial Normalizer ---
\\
\\ Represents any linear nat expression as:
\\   (Const . Terms)   where Const >= 0 is a Shen integer,
\\   Terms is a list of (AtomTm Coeff) with Coeff > 0 sorted by term-key,
\\   and proves |- Expr = (Const + sum (Coeff_i * Atom_i)).
\\ Handles arbitrary literal coefficients c * x without unary expansion!

(define hol-smt.term-key
  [var N _] -> (cn "v:" (str N))
  [const N _] -> (cn "c:" (str N))
  [app F X] -> (cn "(" (cn (hol-smt.term-key F) (cn " " (cn (hol-smt.term-key X) ")"))))
  [abs N Ty B] -> (cn "(abs " (cn (str N) (cn " " (cn (hol-smt.term-key B) ")")))))

(define hol-smt.str-lt?
  A B -> (hol-eg.str-lt-chars A B))

(define hol-smt.mk-nat-linear-rhs
  0 [] -> (hol.zero-tm)
  0 [[A C]] -> (hol.mk-mul (hol-smt.mk-nat-lit C) A)
  0 [[A C] | Rest] -> (hol.mk-add (hol.mk-mul (hol-smt.mk-nat-lit C) A)
                                  (hol-smt.mk-nat-linear-rhs 0 Rest))
  K [] -> (hol-smt.mk-nat-lit K)
  K Terms -> (hol.mk-add (hol-smt.mk-nat-lit K) (hol-smt.mk-nat-linear-rhs 0 Terms)))

\\ Prove: |- m + n = (m+n) for concrete nat literals m, n
(define hol-smt.prove-nat-lit-add
  0 N -> (hol.ax-add-zero (hol-smt.mk-nat-lit N))
  M N ->
    (let M1 (- M 1)
         TM1 (hol-smt.mk-nat-lit M1)
         TN (hol-smt.mk-nat-lit N)
         Rec (hol-smt.prove-nat-lit-add M1 N)
      (hol.r-trans (hol.ax-add-suc TM1 TN)
                   (hol.hol-ap-term (hol.suc-tm) Rec))))

\\ Prove: |- m * n = (m*n) for concrete nat literals m, n
(define hol-smt.prove-nat-lit-mul
  0 N -> (hol.ax-mul-zero (hol-smt.mk-nat-lit N))
  M N ->
    (let M1 (- M 1)
         TM1 (hol-smt.mk-nat-lit M1)
         TN (hol-smt.mk-nat-lit N)
         Rec (hol-smt.prove-nat-lit-mul M1 N)
         S1 (hol.ax-mul-suc TM1 TN)
         S2 (hol-smt.ap-add (hol.r-refl TN) Rec)
         S3 (hol-smt.prove-nat-lit-add N (* M1 N))
      (hol.r-trans (hol.r-trans S1 S2) S3)))

\\ Prove: |- sum(Terms1) + sum(Terms2) = sum(merge(Terms1, Terms2))
(define hol-smt.merge-terms
  [] Ts -> [Ts (hol.ax-add-zero (hol-smt.mk-nat-linear-rhs 0 Ts))]
  Ts [] -> [Ts (hol.prove-add-right-zero (hol-smt.mk-nat-linear-rhs 0 Ts))]
  [[A1 C1] | R1] [[A2 C2] | R2] ->
    (let K1 (hol-smt.term-key A1)
         K2 (hol-smt.term-key A2)
         T1 (hol.mk-mul (hol-smt.mk-nat-lit C1) A1)
         T2 (hol.mk-mul (hol-smt.mk-nat-lit C2) A2)
         Tail1 (hol-smt.mk-nat-linear-rhs 0 R1)
         Tail2 (hol-smt.mk-nat-linear-rhs 0 R2)
      (if (hol.alpha-eq? A1 A2)
          (let Sub (hol-smt.merge-terms R1 R2)
               SubTs (hd Sub)
               SubTh (hd (tl Sub))
               SumC (+ C1 C2)
               HeadTh (hol.r-trans (hol.hol-sym (hol-smt.prove-nat-mul-dist-r
                                                  (hol-smt.mk-nat-lit C1)
                                                  (hol-smt.mk-nat-lit C2) A1))
                                   (hol-smt.ap-mul (hol-smt.prove-nat-lit-add C1 C2)
                                                   (hol.r-refl A1)))
               Comb (if (and (empty? R1) (empty? R2))
                        HeadTh
                        (if (empty? R1)
                            (let Swap (hol.hol-sym (hol.prove-add-assoc T1 T2 Tail2))
                              (hol.r-trans Swap (hol-smt.ap-add HeadTh (hol.r-refl Tail2))))
                            (if (empty? R2)
                                (let P1 (hol.prove-add-assoc T1 Tail1 T2)
                                     P2 (hol-smt.ap-add (hol.r-refl T1) (hol.prove-add-comm Tail1 T2))
                                     P3 (hol.hol-sym (hol.prove-add-assoc T1 T2 Tail1))
                                  (hol.r-trans (hol.r-trans P1 (hol.r-trans P2 P3))
                                               (hol-smt.ap-add HeadTh (hol.r-refl Tail1))))
                                (let Sw (hol-smt.prove-nat-add-swap4 T1 Tail1 T2 Tail2)
                                  (hol.r-trans Sw (hol-smt.ap-add HeadTh SubTh))))))
            [[[A1 SumC] | SubTs] Comb])
          (if (hol-smt.str-lt? K1 K2)
              (let Sub (hol-smt.merge-terms R1 [[A2 C2] | R2])
                   SubTs (hd Sub)
                   SubTh (hd (tl Sub))
                   Comb (if (empty? R1)
                            (hol.r-refl (hol.mk-add T1 (hol-smt.mk-nat-linear-rhs 0 [[A2 C2] | R2])))
                            (let Full (hol.prove-add-assoc T1 Tail1 (hol-smt.mk-nat-linear-rhs 0 [[A2 C2] | R2]))
                              (hol.r-trans Full (hol-smt.ap-add (hol.r-refl T1) SubTh))))
                [[[A1 C1] | SubTs] Comb])
              (let Sub (hol-smt.merge-terms [[A1 C1] | R1] R2)
                   SubTs (hd Sub)
                   SubTh (hd (tl Sub))
                   Rhs1 (hol-smt.mk-nat-linear-rhs 0 [[A1 C1] | R1])
                   Comb (if (empty? R2)
                            (hol.prove-add-comm Rhs1 T2)
                            (let P1 (hol.prove-add-comm Rhs1 (hol.mk-add T2 Tail2))
                                 P2 (hol.prove-add-assoc T2 Tail2 Rhs1)
                                 P3 (hol-smt.ap-add (hol.r-refl T2)
                                      (hol.r-trans (hol.prove-add-comm Tail2 Rhs1) SubTh))
                              (hol.r-trans P1 (hol.r-trans P2 P3))))
                [[[A2 C2] | SubTs] Comb])))))

\\ Scale a normalized term list by concrete literal K >= 0
(define hol-smt.scale-norm-terms
  0 [] -> [[] (hol.r-refl (hol.zero-tm))]
  0 Ts -> [[] (hol.ax-mul-zero (hol-smt.mk-nat-linear-rhs 0 Ts))]
  K [] -> [[] (hol.prove-mul-right-zero (hol-smt.mk-nat-lit K))]
  K [[A C]] ->
    (let TK (hol-smt.mk-nat-lit K)
         TC (hol-smt.mk-nat-lit C)
         Assoc (hol.hol-sym (hol-smt.prove-nat-mul-assoc TK TC A))
         MulC (hol-smt.ap-mul (hol-smt.prove-nat-lit-mul K C) (hol.r-refl A))
      [[[A (* K C)]] (hol.r-trans Assoc MulC)])
  K [[A C] | Rest] ->
    (let TK (hol-smt.mk-nat-lit K)
         H (hol-smt.scale-norm-terms K [[A C]])
         T (hol-smt.scale-norm-terms K Rest)
         Dist (hol-smt.prove-nat-mul-dist-l TK
                (hol.mk-mul (hol-smt.mk-nat-lit C) A)
                (hol-smt.mk-nat-linear-rhs 0 Rest))
         Comb (hol-smt.ap-add (hd (tl H)) (hd (tl T)))
      [(append (hd H) (hd T)) (hol.r-trans Dist Comb)]))

\\ Combine (K1, T1) + (K2, T2) -> [K1+K2, merge(T1, T2), Th]
(define hol-smt.add-norm
  [K1 T1 Th1] [K2 T2 Th2] ->
    (let S1 (hol-smt.ap-add Th1 Th2)
         R1 (hol-smt.mk-nat-linear-rhs K1 T1)
         R2 (hol-smt.mk-nat-linear-rhs K2 T2)
         LK1 (hol-smt.mk-nat-lit K1)
         LK2 (hol-smt.mk-nat-lit K2)
         LT1 (hol-smt.mk-nat-linear-rhs 0 T1)
         LT2 (hol-smt.mk-nat-linear-rhs 0 T2)
         M (hol-smt.merge-terms T1 T2)
         MTs (hd M)
         MTh (hd (tl M))
         KSum (+ K1 K2)
         KTh (hol-smt.prove-nat-lit-add K1 K2)
         \\ Dispatch the 4 cases of K1=0 / K2=0 cleanly
         Mid (if (and (= K1 0) (empty? T1))
                 (hol.ax-add-zero R2)
                 (if (and (= K2 0) (empty? T2))
                     (hol.prove-add-right-zero R1)
                     (if (and (= K1 0) (= K2 0))
                         MTh
                         (if (and (empty? T1) (empty? T2))
                             KTh
                             (if (and (= K1 0) (empty? T2))
                                 (hol.prove-add-comm LT1 LK2)
                                 (if (and (= K2 0) (empty? T1))
                                     (hol.r-refl (hol.mk-add LK1 LT2))
                                     (if (= K1 0)
                                         (let P1 (hol.prove-add-comm LT1 (hol.mk-add LK2 LT2))
                                              P2 (hol.prove-add-assoc LK2 LT2 LT1)
                                              P3 (hol-smt.ap-add (hol.r-refl LK2)
                                                   (hol.r-trans (hol.prove-add-comm LT2 LT1) MTh))
                                           (hol.r-trans P1 (hol.r-trans P2 P3)))
                                         (if (= K2 0)
                                             (let P1 (hol.prove-add-assoc LK1 LT1 LT2)
                                                  P2 (hol-smt.ap-add (hol.r-refl LK1) MTh)
                                               (hol.r-trans P1 P2))
                                             (if (empty? T1)
                                                 (let P1 (hol.hol-sym (hol.prove-add-assoc LK1 LK2 LT2))
                                                      P2 (hol-smt.ap-add KTh (hol.r-refl LT2))
                                                   (hol.r-trans P1 P2))
                                                 (if (empty? T2)
                                                     (let P1 (hol.prove-add-assoc LK1 LT1 LK2)
                                                          P2 (hol-smt.ap-add (hol.r-refl LK1) (hol.prove-add-comm LT1 LK2))
                                                          P3 (hol.hol-sym (hol.prove-add-assoc LK1 LK2 LT1))
                                                          P4 (hol-smt.ap-add KTh (hol.r-refl LT1))
                                                       (hol.r-trans (hol.r-trans P1 (hol.r-trans P2 P3)) P4))
                                                     (let Sw (hol-smt.prove-nat-add-swap4 LK1 LT1 LK2 LT2)
                                                       (hol.r-trans Sw (hol-smt.ap-add KTh MTh)))))))))))))
      [KSum MTs (hol.r-trans S1 Mid)]))

\\ Normalize any linear nat expression -> [Const Terms Th]
(define hol-smt.nat-norm
  [const 0 nat] -> [0 [] (hol.r-refl (hol.zero-tm))]
  [app [const suc [fun nat nat]] T] ->
    (let V (hol-smt.nat-lit-val [app [const suc [fun nat nat]] T])
      (if (>= V 0)
          [V [] (hol.r-refl [app [const suc [fun nat nat]] T])]
          (let N (hol-smt.nat-norm T)
               K (hd N)
               Ts (hd (tl N))
               Th (hd (tl (tl N)))
               S1 (hol.hol-ap-term (hol.suc-tm) Th)
               S2 (if (empty? Ts)
                      (hol.r-refl (hol.mk-suc (hol-smt.mk-nat-lit K)))
                      (if (= K 0)
                          (let T0 (hol-smt.mk-nat-linear-rhs 0 Ts)
                            (hol.r-trans (hol.hol-ap-term (hol.suc-tm) (hol.hol-sym (hol.ax-add-zero T0)))
                                         (hol.hol-sym (hol.ax-add-suc (hol.zero-tm) T0))))
                          (hol.hol-sym (hol.ax-add-suc (hol-smt.mk-nat-lit K)
                                                       (hol-smt.mk-nat-linear-rhs 0 Ts)))))
            [(+ K 1) Ts (hol.r-trans S1 S2)])))
  [app [app [const + [fun nat [fun nat nat]]] A] B] ->
    (hol-smt.add-norm (hol-smt.nat-norm A) (hol-smt.nat-norm B))
  [app [app [const * [fun nat [fun nat nat]]] A] B] ->
    (let VA (hol-smt.nat-lit-val A)
      (if (>= VA 0)
          (let NB (hol-smt.nat-norm B)
               KB (hd NB)
               TsB (hd (tl NB))
               ThB (hd (tl (tl NB)))
               S1 (hol-smt.ap-mul (hol.r-refl A) ThB)
               ProdK (* VA KB)
               Dist (if (= KB 0)
                        (hol-smt.scale-norm-terms VA TsB)
                        (if (empty? TsB)
                            [[] (hol-smt.prove-nat-lit-mul VA KB)]
                            (let D0 (hol-smt.prove-nat-mul-dist-l A
                                      (hol-smt.mk-nat-lit KB)
                                      (hol-smt.mk-nat-linear-rhs 0 TsB))
                                 DK (hol-smt.prove-nat-lit-mul VA KB)
                                 DT (hol-smt.scale-norm-terms VA TsB)
                                 Step (hol.r-trans D0 (hol-smt.ap-add DK (hd (tl DT))))
                              [(hd DT)
                               (if (= VA 0)
                                   (hol.r-trans Step (hol.ax-add-zero (hol.zero-tm)))
                                   Step)])))
            [ProdK (hd Dist) (hol.r-trans S1 (hd (tl Dist)))])
          \\ Check if B is a literal, else treat A*B as opaque atom
          (let VB (hol-smt.nat-lit-val B)
            (if (>= VB 0)
                (let Comm (hol-smt.prove-nat-mul-comm A B)
                     Norm (hol-smt.nat-norm (hol.mk-mul B A))
                  [(hd Norm) (hd (tl Norm)) (hol.r-trans Comm (hd (tl (tl Norm))))])
                (let Tm [app [app [const * [fun nat [fun nat nat]]] A] B]
                     One (hol.mk-suc (hol.zero-tm))
                     Eq (hol.hol-sym (hol.r-trans (hol.ax-mul-suc (hol.zero-tm) Tm)
                                                  (hol.r-trans (hol-smt.ap-add (hol.r-refl Tm) (hol.ax-mul-zero Tm))
                                                               (hol.prove-add-right-zero Tm))))
                  [0 [[Tm 1]] Eq])))))
  Atom ->
    (let One (hol.mk-suc (hol.zero-tm))
         Eq (hol.hol-sym (hol.r-trans (hol.ax-mul-suc (hol.zero-tm) Atom)
                                      (hol.r-trans (hol-smt.ap-add (hol.r-refl Atom) (hol.ax-mul-zero Atom))
                                                   (hol.prove-add-right-zero Atom))))
      [0 [[Atom 1]] Eq]))

\\ Prove: |- Lhs = Rhs for any linearly equal nat expressions!
(define hol-smt.norm-terms-eq?
  [] [] -> true
  [[A1 C1] | R1] [[A2 C2] | R2] ->
    (and (= C1 C2) (hol.alpha-eq? A1 A2) (hol-smt.norm-terms-eq? R1 R2))
  _ _ -> false)

(define hol-smt.nat-eq-linear
  Lhs Rhs ->
    (let NL (hol-smt.nat-norm Lhs)
         NR (hol-smt.nat-norm Rhs)
      (if (and (= (hd NL) (hd NR))
               (hol-smt.norm-terms-eq? (hd (tl NL)) (hd (tl NR))))
          (hol.r-trans (hd (tl (tl NL))) (hol.hol-sym (hd (tl (tl NR)))))
          (error "hol-smt.nat-eq-linear: expressions are not linearly equal"))))

\\ --- Nat Trichotomy: |- (?k. a + k = b) \/ (?m. b + SUC m = a) ---

(define hol-smt.prove-nat-le-or-gt
  A B ->
    (let VName (hol.fresh-name tri (append (hol.fvars A) (hol.fvars B)))
         K (hol.mk-var VName nat)
         LE (/. X Y (hol.mk-exists k nat (hol.mk-eq (hol.mk-add X (hol.mk-var k nat)) Y)))
         GT (/. X Y (hol.mk-exists m nat (hol.mk-eq (hol.mk-add Y (hol.mk-suc (hol.mk-var m nat))) X)))
         Disj (/. X Y (hol.mk-or (LE X Y) (GT X Y)))
         BaseEq (hol.ax-add-zero B)
         BaseEx (hol.exists-intro (LE (hol.zero-tm) B) B BaseEq)
         Base (hol.or-introl BaseEx (GT (hol.zero-tm) B))
         IH (hol.r-assume (Disj K B))
         \\ Left branch: (?k. K + k = B) ==> Disj (SUC K) B
         KV (hol.mk-var k-v nat)
         ZCase (let Hz (hol.r-assume (hol.mk-eq (hol.mk-add K (hol.zero-tm)) B))
                    KeB (hol.r-trans (hol.hol-sym (hol.prove-add-right-zero K)) Hz)
                    S0 (hol.r-trans (hol.prove-add-right-suc B (hol.zero-tm))
                                    (hol.hol-ap-term (hol.suc-tm)
                                      (hol.r-trans (hol.prove-add-right-zero B)
                                                   (hol.hol-sym KeB))))
                    ExR (hol.exists-intro (GT (hol.mk-suc K) B) (hol.zero-tm) S0)
                 (hol.r-disch (hol.mk-eq (hol.mk-add K (hol.zero-tm)) B)
                   (hol.or-intror (LE (hol.mk-suc K) B) ExR)))
         MV (hol.mk-var m-v nat)
         SCase (let Hs (hol.r-assume (hol.mk-eq (hol.mk-add K (hol.mk-suc MV)) B))
                    S1 (hol.r-trans (hol.ax-add-suc K MV)
                                    (hol.r-trans (hol.hol-sym (hol.prove-add-right-suc K MV)) Hs))
                    ExL (hol.exists-intro (LE (hol.mk-suc K) B) MV S1)
                 (hol.r-disch (hol.mk-eq (hol.mk-add K (hol.mk-suc MV)) B)
                   (hol.or-introl ExL (GT (hol.mk-suc K) B))))
         \\ Note: induct expects P(MV) => P(SUC MV); here SCase needs no IH!
         CaseHypTm (hol.mk-imp (hol.mk-eq (hol.mk-add K MV) B) (Disj (hol.mk-suc K) B))
         CaseStep (hol.conj-elimr (hol.conj-intro (hol.r-assume CaseHypTm) SCase))
         SplitTh (hol.r-induct-nat m-v ZCase CaseStep KV)
         LeftBr (hol.exists-elim-step (hol.r-assume (LE K B))
                  KV (hol.r-mp SplitTh (hol.r-assume (hol.mk-eq (hol.mk-add K KV) B))))
         \\ Wait: let's pass the exact body hyp for exists-elim-step:
         LeftBody (hol.r-mp SplitTh (hol.r-assume (hol.mk-eq (hol.mk-add K KV) B)))
         LeftBrOk (hol.exists-elim-step (hol.r-assume (LE K B)) k-v LeftBody)
         \\ Right branch: (?m. B + SUC m = K) ==> Disj (SUC K) B
         MR (hol.mk-var m-r nat)
         Hr (hol.r-assume (hol.mk-eq (hol.mk-add B (hol.mk-suc MR)) K))
         Sr (hol.r-trans (hol.prove-add-right-suc B (hol.mk-suc MR))
                         (hol.hol-ap-term (hol.suc-tm) Hr))
         ExRR (hol.exists-intro (GT (hol.mk-suc K) B) (hol.mk-suc MR) Sr)
         RightBrOk (hol.exists-elim-step (hol.r-assume (GT K B)) m-r
                     (hol.or-intror (LE (hol.mk-suc K) B) ExRR))
         Step (hol.or-elim IH (hol.r-disch (LE K B) LeftBrOk) (hol.r-disch (GT K B) RightBrOk))
      (hol.r-induct-nat VName Base Step A)))

\\ --- Conservative int<= & Row Encoding ---

(define hol-smt.int-le-tm -> [const int<= [fun int [fun int bool]]])
(define hol-smt.mk-int-le X Y -> [app [app (hol-smt.int-le-tm) X] Y])

(define hol-smt.ensure-int-le
  -> (let _ (hol-num.ensure-int)
       (if (element? int<= (hol.defined-consts))
           ok
           (let X (hol.mk-var x int)
                Y (hol.mk-var y int)
                K (hol.mk-var k nat)
                Def (hol.r-new-def int<=
                      [abs x int [abs y int
                        (hol.mk-exists k nat
                          (hol-num.mk-int-eq (hol-num.mk-int-add X (hol-num.nat-to-int K)) Y))]])
             (do (hol-num.cache-put int-le-def Def)
                 ok)))))

(define hol-smt.mk-int-lit
  N -> (hol-num.mk-int (hol-smt.mk-nat-lit N) (hol.zero-tm)) where (>= N 0)
  N -> (hol-num.mk-int (hol.zero-tm) (hol-smt.mk-nat-lit (- 0 N))))

(define hol-smt.lit-pos-nat N -> (if (>= N 0) N 0))
(define hol-smt.lit-neg-nat N -> (if (< N 0) (- 0 N) 0))

(define hol-smt.mk-var-int
  Name -> (hol.mk-var (intern (cn "x" (str Name))) int))

(define hol-smt.int-pair-witness
  X ->
    (let _ (hol-num.ensure-int)
         RX [app (hol-num.rep-int-tm) X]
      [(hol-num.mk-pair-fst nat RX)
       (hol-num.mk-pair-snd nat RX)]))

\\ Return [PosNat NegNat] representing sum_i (c_i * x_i) over nat pairs
(define hol-smt.row-sum-to-pair
  [] -> [(hol.zero-tm) (hol.zero-tm)]
  [[X C]] ->
    (let PN (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat C))
         NN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat C))
         Pair (hol-smt.int-pair-witness (hol-smt.mk-var-int X))
         XA (hd Pair)
         XB (hd (tl Pair))
         PPart (if (> C 0) (hol.mk-mul PN XA) (hol.mk-mul NN XB))
         NPart (if (> C 0) (hol.mk-mul PN XB) (hol.mk-mul NN XA))
      [PPart NPart])
  [[X C] | Rest] ->
    (let H (hol-smt.row-sum-to-pair [[X C]])
         T (hol-smt.row-sum-to-pair Rest)
      [(hol.mk-add (hd H) (hd T))
       (hol.mk-add (hd (tl H)) (hd (tl T)))]))

(define hol-smt.line-nat-goal
  [row B Terms] ->
    (let _ (hol-smt.ensure-int-le)
         Pair (hol-smt.row-sum-to-pair Terms)
         PS (hd Pair)
         NS (hd (tl Pair))
         BP (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat B))
         BN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat B))
         K (hol.mk-var k nat)
      (hol.mk-exists k nat
        (hol.mk-eq (hol.mk-add (hol.mk-add PS K) BN)
                   (hol.mk-add BP NS)))))

\\ --- Row Arithmetic (matching lib/smt-proof.shen exactly) ---

(define hol-smt.times
  0 _ -> []
  _ [] -> []
  K [[X C] | Terms] -> [[X (* K C)] | (hol-smt.times K Terms)])

(define hol-smt.add-terms
  [] Terms -> Terms
  Terms [] -> Terms
  [[X C] | As] [[Y D] | Bs] -> [[X C] | (hol-smt.add-terms As [[Y D] | Bs])] where (< X Y)
  [[X C] | As] [[Y D] | Bs] -> [[Y D] | (hol-smt.add-terms [[X C] | As] Bs)] where (< Y X)
  [[X C] | As] [[_ D] | Bs] -> (hol-smt.add-terms As Bs) where (= (+ C D) 0)
  [[X C] | As] [[_ D] | Bs] -> [[X (+ C D)] | (hol-smt.add-terms As Bs)])

(define hol-smt.nat-div
  A B -> (if (< A B) 0 (+ 1 (hol-smt.nat-div (- A B) B))))

(define hol-smt.trunc-div
  A B -> (if (= A 0) 0
             (let Sign (if (< A 0) -1 1)
                  AbsA (if (< A 0) (- 0 A) A)
               (* Sign (hol-smt.nat-div AbsA B)))))

(define hol-smt.rem
  A B -> (- A (* B (hol-smt.trunc-div A B))))

(define hol-smt.floor-div
  N D -> (let Q (hol-smt.trunc-div N D)
              R (- N (* D Q))
           (if (< R 0) (- Q 1) Q)))

(define hol-smt.divides-terms?
  _ [] -> true
  D [[_ C] | Terms] -> (and (= (hol-smt.rem C D) 0) (hol-smt.divides-terms? D Terms)))

(define hol-smt.divide-terms
  _ [] -> []
  D [[X C] | Terms] -> [[X (hol-smt.trunc-div C D)] | (hol-smt.divide-terms D Terms)])

(define hol-smt.numbered
  _ [] -> (error "hol-smt: line reference out of range")
  1 [X | _] -> X
  N [_ | Xs] -> (hol-smt.numbered (- N 1) Xs) where (> N 1)
  N _ -> (error "hol-smt: invalid line index ~A" N))

\\ --- Soundness-Critical LCF Inference Rules for Rows ---

(define hol-smt.assume-row
  Row -> [Row (hol.r-assume (hol-smt.line-nat-goal Row))])

(define hol-smt.scale-line
  K [[row B Terms] Th] ->
    (if (<= K 0)
        (error "hol-smt: multiplier must be positive, got ~A" K)
        (if (= K 1)
            [[row B Terms] Th]
            (let KN (hol-smt.mk-nat-lit K)
                 Pair (hol-smt.row-sum-to-pair Terms)
                 PS (hd Pair)
                 NS (hd (tl Pair))
                 BP (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat B))
                 BN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat B))
                 ScaledRow [row (* K B) (hol-smt.times K Terms)]
                 SPair (hol-smt.row-sum-to-pair (nth 3 ScaledRow))
                 SPS (hd SPair)
                 SNS (hd (tl SPair))
                 SBP (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat (* K B)))
                 SBN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat (* K B)))
                 KV (hol.mk-var k nat)
                 H (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add PS KV) BN)
                                            (hol.mk-add BP NS)))
                 MulH (hol-smt.ap-mul (hol.r-refl KN) H)
                 \\ Align K*(PS + k + BN) = (SPS + K*k) + SBN and K*(BP + NS) = SBP + SNS
                 LNorm (hol-smt.nat-eq-linear
                         (hol.mk-mul KN (hol.mk-add (hol.mk-add PS KV) BN))
                         (hol.mk-add (hol.mk-add SPS (hol.mk-mul KN KV)) SBN))
                 RNorm (hol-smt.nat-eq-linear
                         (hol.mk-mul KN (hol.mk-add BP NS))
                         (hol.mk-add SBP SNS))
                 Eq (hol.r-trans (hol.hol-sym LNorm) (hol.r-trans MulH RNorm))
                 Goal (hol-smt.line-nat-goal ScaledRow)
                 Ex (hol.exists-intro Goal (hol.mk-mul KN KV) Eq)
                 Res (hol.exists-elim-step Th k Ex)
              [ScaledRow Res])))
    where (integer? K)
  K _ -> (error "hol-smt: invalid multiplier ~A" K))

(define hol-smt.add-lines
  [[row B1 T1] Th1] [[row B2 T2] Th2] ->
    (let NewRow [row (+ B1 B2) (hol-smt.add-terms T1 T2)]
         P1Pair (hol-smt.row-sum-to-pair T1)
         P2Pair (hol-smt.row-sum-to-pair T2)
         P1 (hd P1Pair) N1 (hd (tl P1Pair))
         P2 (hd P2Pair) N2 (hd (tl P2Pair))
         BP1 (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat B1))
         BN1 (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat B1))
         BP2 (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat B2))
         BN2 (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat B2))
         K1 (hol.mk-var k1 nat)
         K2 (hol.mk-var k2 nat)
         H1 (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add P1 K1) BN1) (hol.mk-add BP1 N1)))
         H2 (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add P2 K2) BN2) (hol.mk-add BP2 N2)))
         SumH (hol-smt.ap-add H1 H2)
         MPair (hol-smt.row-sum-to-pair (nth 3 NewRow))
         PM (hd MPair) NM (hd (tl MPair))
         BPM (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat (+ B1 B2)))
         BNM (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat (+ B1 B2)))
         \\ Add NM + BNM to both sides and cancel (N1+N2) + (BN1+BN2)
         Lift (hol-smt.ap-add SumH (hol.r-refl (hol.mk-add NM BNM)))
         CancelTail (hol.mk-add (hol.mk-add N1 N2) (hol.mk-add BN1 BN2))
         \\ Prove (P1+P2) + NM = PM + (N1+N2) and (BP1+BP2) + BNM = BPM + (BN1+BN2)
         VarBal (hol-smt.nat-eq-linear (hol.mk-add (hol.mk-add P1 P2) NM)
                                       (hol.mk-add PM (hol.mk-add N1 N2)))
         BoundBal (hol-smt.nat-eq-linear (hol.mk-add (hol.mk-add BP1 BP2) BNM)
                                         (hol.mk-add BPM (hol.mk-add BN1 BN2)))
         \\ Rewrite LHS into ((PM + (k1+k2)) + BNM) + CancelTail
         LPre (hol-smt.nat-eq-linear
                (hol.mk-add (hol.mk-add (hol.mk-add (hol.mk-add P1 K1) BN1)
                                        (hol.mk-add (hol.mk-add P2 K2) BN2))
                            (hol.mk-add NM BNM))
                (hol.mk-add (hol.mk-add (hol.mk-add P1 P2) NM)
                            (hol.mk-add (hol.mk-add (hol.mk-add K1 K2) BNM)
                                        (hol.mk-add BN1 BN2))))
         LSub (hol-smt.ap-add VarBal
                (hol.r-refl (hol.mk-add (hol.mk-add (hol.mk-add K1 K2) BNM)
                                        (hol.mk-add BN1 BN2))))
         LPost (hol-smt.nat-eq-linear
                 (hol.mk-add (hol.mk-add PM (hol.mk-add N1 N2))
                             (hol.mk-add (hol.mk-add (hol.mk-add K1 K2) BNM)
                                         (hol.mk-add BN1 BN2)))
                 (hol.mk-add (hol.mk-add (hol.mk-add PM (hol.mk-add K1 K2)) BNM)
                             CancelTail))
         LEq (hol.r-trans LPre (hol.r-trans LSub LPost))
         \\ Rewrite RHS into (BPM + NM) + CancelTail
         RPre (hol-smt.nat-eq-linear
                (hol.mk-add (hol.mk-add (hol.mk-add BP1 N1) (hol.mk-add BP2 N2))
                            (hol.mk-add NM BNM))
                (hol.mk-add (hol.mk-add (hol.mk-add BP1 BP2) BNM)
                            (hol.mk-add (hol.mk-add N1 N2) NM)))
         RSub (hol-smt.ap-add BoundBal (hol.r-refl (hol.mk-add (hol.mk-add N1 N2) NM)))
         RPost (hol-smt.nat-eq-linear
                 (hol.mk-add (hol.mk-add BPM (hol.mk-add BN1 BN2))
                             (hol.mk-add (hol.mk-add N1 N2) NM))
                 (hol.mk-add (hol.mk-add BPM NM) CancelTail))
         REq (hol.r-trans RPre (hol.r-trans RSub RPost))
         Mid (hol.r-trans (hol.hol-sym LEq) (hol.r-trans Lift REq))
         Canc (hol.r-mp (hol-smt.prove-nat-add-cancel-r
                          (hol.mk-add (hol.mk-add PM (hol.mk-add K1 K2)) BNM)
                          (hol.mk-add BPM NM)
                          CancelTail)
                        Mid)
         TargetGoal (hol-smt.line-nat-goal NewRow)
         Ex (hol.exists-intro TargetGoal (hol.mk-add K1 K2) Canc)
         Elim2 (hol.exists-elim-step Th2 k2 Ex)
         Elim1 (hol.exists-elim-step Th1 k1 Elim2)
      [NewRow Elim1]))

(define hol-smt.prove-false-from-row
  [[row B []] Th] ->
    (if (>= B 0)
        (error "hol-smt: final row bound ~A is not negative" B)
        (let AbsB (- 0 B)
             M (- AbsB 1)
             K (hol.mk-var k nat)
             H (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add (hol.zero-tm) K)
                                                    (hol-smt.mk-nat-lit AbsB))
                                        (hol.mk-add (hol.zero-tm) (hol.zero-tm))))
             S1 (hol.r-trans H (hol.ax-add-zero (hol.zero-tm)))
             Bot (hol.r-mp (hol-smt.prove-nat-add-suc-neq-zero
                             (hol.mk-add (hol.zero-tm) K)
                             (hol-smt.mk-nat-lit M))
                           S1)
          (hol.exists-elim-step Th k Bot)))
  [[row _ _] _] -> (error "hol-smt: final row still has remaining variables"))

(define hol-smt.divide-line
  D [[row B Terms] Th] ->
    (if (<= D 0)
        (error "hol-smt: cut divisor must be positive, got ~A" D)
        (if (not (hol-smt.divides-terms? D Terms))
            (error "hol-smt: divisor ~A does not divide all row coefficients" D)
            (if (= D 1)
                [[row B Terms] Th]
                (let Fl (hol-smt.floor-div B D)
                     R (- B (* D Fl))
                     _ (if (and (>= R 0) (< R D))
                           ok
                           (error "hol-smt: internal rounding invariant failed"))
                     DivTerms (hol-smt.divide-terms D Terms)
                     DivRow [row Fl DivTerms]
                     DN (hol-smt.mk-nat-lit D)
                     RN (hol-smt.mk-nat-lit R)
                     UN (hol-smt.mk-nat-lit (- (- D R) 1))
                     BP (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat B))
                     BN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat B))
                     FP (hol-smt.mk-nat-lit (hol-smt.lit-pos-nat Fl))
                     FN (hol-smt.mk-nat-lit (hol-smt.lit-neg-nat Fl))
                     QPair (hol-smt.row-sum-to-pair DivTerms)
                     QP (hd QPair) QN (hd (tl QPair))
                     RP (hol-smt.row-sum-to-pair Terms)
                     PS (hd RP) NS (hd (tl RP))
                     K (hol.mk-var k nat)
                     HK (hol.r-assume (hol.mk-eq (hol.mk-add (hol.mk-add PS K) BN)
                                                 (hol.mk-add BP NS)))
                     A (hol.mk-add QP FN)
                     C (hol.mk-add QN FP)
                     Tri (hol-smt.prove-nat-le-or-gt A C)
                     Goal (hol-smt.line-nat-goal DivRow)
                     \\ Left branch: (QP + FN) + kp = QN + FP  ==>  (QP + kp) + FN = FP + QN
                     KP (hol.mk-var kp nat)
                     HL (hol.r-assume (hol.mk-eq (hol.mk-add A KP) C))
                     EqL (hol.r-trans
                           (hol-smt.nat-eq-linear (hol.mk-add (hol.mk-add QP KP) FN)
                                                  (hol.mk-add A KP))
                           (hol.r-trans HL (hol-smt.nat-eq-linear C (hol.mk-add FP QN))))
                     LeftBr (hol.exists-elim-step
                              (hol.r-assume (hol.mk-exists kp nat (hol.mk-eq (hol.mk-add A KP) C)))
                              kp (hol.exists-intro Goal KP EqL))
                     \\ Right branch: (QN + FP) + SUC gm = QP + FN  ==>  false  ==>  Goal
                     M (hol.mk-var gm nat)
                     HR (hol.r-assume (hol.mk-eq (hol.mk-add C (hol.mk-suc M)) A))
                     MulHR (hol-smt.ap-mul (hol.r-refl DN) HR)
                     RemBal (hol-smt.nat-eq-linear (hol.mk-add BP (hol.mk-mul DN FN))
                                                   (hol.mk-add (hol.mk-add (hol.mk-mul DN FP) BN) RN))
                     S1 (hol-smt.ap-add HK RemBal)
                     S2 (hol-smt.ap-add S1 MulHR)
                     TailTerm (hol.mk-add (hol.mk-add (hol.mk-mul DN QP) (hol.mk-mul DN QN))
                                          (hol.mk-add (hol.mk-add (hol.mk-mul DN FP) (hol.mk-mul DN FN))
                                                      (hol.mk-add BP BN)))
                     LeftF (hol-smt.nat-eq-linear
                             (hol.mk-add (hol.mk-add (hol.mk-add (hol.mk-add PS K) BN)
                                                     (hol.mk-add BP (hol.mk-mul DN FN)))
                                         (hol.mk-mul DN (hol.mk-add C (hol.mk-suc M))))
                             (hol.mk-add (hol.mk-add K (hol.mk-mul DN (hol.mk-suc M))) TailTerm))
                     RightF (hol-smt.nat-eq-linear
                              (hol.mk-add (hol.mk-add (hol.mk-add BP NS)
                                                      (hol.mk-add (hol.mk-add (hol.mk-mul DN FP) BN) RN))
                                          (hol.mk-mul DN A))
                              (hol.mk-add RN TailTerm))
                     Cancelled (hol.r-mp (hol-smt.prove-nat-add-cancel-r
                                           (hol.mk-add K (hol.mk-mul DN (hol.mk-suc M)))
                                           RN TailTerm)
                                         (hol.r-trans (hol.hol-sym LeftF)
                                                      (hol.r-trans S2 RightF)))
                     FullC (hol-smt.nat-eq-linear
                             (hol.mk-add K (hol.mk-mul DN (hol.mk-suc M)))
                             (hol.mk-add (hol.mk-add (hol.mk-add K (hol.mk-mul DN M)) (hol.mk-suc UN)) RN))
                     ZeroR (hol.r-trans (hol.hol-sym FullC)
                                        (hol.r-trans Cancelled (hol.hol-sym (hol.ax-add-zero RN))))
                     EqZero (hol.r-mp (hol-smt.prove-nat-add-cancel-r
                                        (hol.mk-add (hol.mk-add K (hol.mk-mul DN M)) (hol.mk-suc UN))
                                        (hol.zero-tm) RN)
                                      ZeroR)
                     Bot (hol.r-mp (hol-smt.prove-nat-add-suc-neq-zero
                                     (hol.mk-add K (hol.mk-mul DN M)) UN)
                                   EqZero)
                     RightBr (hol.exists-elim-step
                               (hol.r-assume (hol.mk-exists gm nat (hol.mk-eq (hol.mk-add C (hol.mk-suc M)) A)))
                               gm (hol.efq Bot Goal))
                     Final (hol.exists-elim-step Th k (hol.or-elim Tri
                       (hol.r-disch (hol.mk-exists kp nat (hol.mk-eq (hol.mk-add A KP) C)) LeftBr)
                       (hol.r-disch (hol.mk-exists gm nat (hol.mk-eq (hol.mk-add C (hol.mk-suc M)) A)) RightBr)))
                  [DivRow Final]))))
    where (integer? D)
  D _ -> (error "hol-smt: invalid cut divisor ~A" D))

(define hol-smt.sum-lines
  [] _ _ Acc -> Acc
  [[LineIdx Mult] | Rest] InitLines DerivedLines Acc ->
    (let _ (if (<= Mult 0)
               (error "hol-smt: step multiplier must be positive, got ~A" Mult)
               ok)
         SrcLine (if (> LineIdx 0)
                     (hol-smt.numbered LineIdx InitLines)
                     (hol-smt.numbered (- 0 LineIdx) (reverse DerivedLines)))
         Scaled (hol-smt.scale-line Mult SrcLine)
         NextAcc (if (empty? Acc) Scaled (hol-smt.add-lines Acc Scaled))
      (hol-smt.sum-lines Rest InitLines DerivedLines NextAcc)))

(define hol-smt.replay-steps
  [] _ [Last | _] -> (hol-smt.prove-false-from-row Last)
  [] _ [] -> (error "hol-smt: empty refutation steps")
  [[D Parts] | Rest] InitLines DerivedLines ->
    (let SumLine (hol-smt.sum-lines Parts InitLines DerivedLines [])
         _ (if (empty? SumLine) (error "hol-smt: step has no line parts") ok)
         CutLine (hol-smt.divide-line D SumLine)
      (hol-smt.replay-steps Rest InitLines [CutLine | DerivedLines])))

\\ --- Public Proof Replay API ---

(define hol-smt.refute
  Rows [refutation Steps] ->
    (let InitLines (map (fn hol-smt.assume-row) Rows)
      (hol-smt.replay-steps Steps InitLines []))
  _ P -> (error "hol-smt.refute: expected (refutation Steps), got ~A" P))

(define hol-smt.expand-node
  [row B Terms] Rows Choices -> [(append Rows [[row B Terms]]) Choices]
  [all Nodes] Rows Choices ->
    (hol.foldl (/. St N (hol-smt.expand-node N (hd St) (hd (tl St))))
               [Rows Choices] Nodes)
  [any []] Rows Choices -> [Rows Choices]
  [any [N]] Rows Choices -> (hol-smt.expand-node N Rows Choices)
  [any Nodes] Rows Choices -> [Rows (append Choices [Nodes])])

(define hol-smt.node-tm
  [row B Terms] -> (hol-smt.line-nat-goal [row B Terms])
  [all []] -> (hol.true-tm)
  [all [N]] -> (hol-smt.node-tm N)
  [all [N | Rest]] -> (hol.mk-and (hol-smt.node-tm N) (hol-smt.node-tm [all Rest]))
  [any []] -> (hol.false-tm)
  [any [N]] -> (hol-smt.node-tm N)
  [any [N | Rest]] -> (hol.mk-or (hol-smt.node-tm N) (hol-smt.node-tm [any Rest])))

(define hol-smt.mk-disj-tm
  [] -> (hol.false-tm)
  [N] -> (hol-smt.node-tm N)
  [N | Rest] -> (hol.mk-or (hol-smt.node-tm N) (hol-smt.mk-disj-tm Rest)))

(define hol-smt.elim-disj
  DisjTh [_] [Th] -> Th
  DisjTh [P | Ps] [Th | Ths] ->
    (let PTm (hol-smt.node-tm P)
         RestTm (hol-smt.mk-disj-tm Ps)
         RestTh (hol-smt.elim-disj (hol.r-assume RestTm) Ps Ths)
      (hol.or-elim DisjTh (hol.r-disch PTm Th) (hol.r-disch RestTm RestTh))))

(define hol-smt.prove-branches
  [] [] _ _ -> []
  [P | Ps] [Prf | Prfs] Rows Choices ->
    (let Next (hol-smt.expand-node P Rows Choices)
         Th (hol-smt.prove-facts (hd Next) (hd (tl Next)) Prf)
      [Th | (hol-smt.prove-branches Ps Prfs Rows Choices)]))

(define hol-smt.prove-facts
  Rows Choices [refutation Steps] ->
    (let InitLines (map (fn hol-smt.assume-row) Rows)
      (hol-smt.replay-steps Steps InitLines []))
  Rows Choices [split ChoiceIdx CaseProofs] ->
    (let Parts (hol-smt.numbered ChoiceIdx Choices)
         _ (if (= (length Parts) (length CaseProofs))
               ok
               (error "hol-smt: split case count mismatch (~A vs ~A)"
                      (length Parts) (length CaseProofs)))
         BranchThms (hol-smt.prove-branches Parts CaseProofs Rows Choices)
         DisjTm (hol-smt.mk-disj-tm Parts)
      (hol.r-disch DisjTm (hol-smt.elim-disj (hol.r-assume DisjTm) Parts BranchThms))))

(define hol-smt.discharge-hyps
  [] Th -> Th
  [H | Hs] Th -> (hol-smt.discharge-hyps Hs (hol.r-disch H Th)))

(define hol-smt.prove
  Rows Proof ->
    (let RefTh (hol-smt.refute Rows Proof)
      (hol-smt.discharge-hyps (hol.thm-hyps RefTh) RefTh)))

(define hol-smt.prove-split
  Rows Choices Proof ->
    (let RefTh (hol-smt.prove-facts Rows Choices Proof)
      (hol-smt.discharge-hyps (hol.thm-hyps RefTh) RefTh)))
