\\ tests/anvil-props.shen
\\ Property-based test suite for ANVIL using Shen/JIT's native `-m prop` library.

(set anvil.prop.*hits* 0)

(define anvil.prop.bump-bool
  Val -> (do (set anvil.prop.*hits* (+ 1 (value anvil.prop.*hits*))) Val))

(define anvil.prop.assert-prop
  Name Seed Trials Gen Pred ->
    (let Report (prop.check-seed Name Seed Trials Gen Pred)
      (if (prop.failed? Report)
          (error "[PROP FAIL] ~A:~%~A~%Shrunk: ~S"
                 Name (prop.format Report) (prop.shrunk Report))
          (output "[PROP PASS] ~A (~A trials)~%" Name Trials))))

\\ --- Property 1: Capture-avoiding anvil.kl-subst on shadowed let/lambda ---

(define anvil.prop.draw-int
  S -> (- (prop.draw-nat S 20) 10))

(define anvil.prop.gen-subst-case
  S -> [(anvil.prop.draw-int S) (anvil.prop.draw-int S) (anvil.prop.draw-int S) (prop.draw-nat S 1)])

(define anvil.prop.check-subst
  [A B C Kind] ->
    (let Val [+ y A]
         Body (if (= Kind 0)
                  [let y B [+ x y]]
                  [[lambda y [+ x y]] B])
         Subbed (anvil.kl-subst Val x Body)
         OrigRes (eval-kl [let y C [let x Val Body]])
         SubRes  (eval-kl [let y C Subbed])
      (= OrigRes SubRes)))

(anvil.prop.assert-prop "kl-subst-capture-avoiding" 1 200
  (fn anvil.prop.gen-subst-case)
  (fn anvil.prop.check-subst))

\\ --- Property 2: Supercompiler preserves return value AND side-effect count ---

(define anvil.prop.gen-sc-case
  S -> [(prop.draw-nat S 5) (anvil.prop.draw-int S) (= (prop.draw-nat S 1) 1)])

(define anvil.prop.build-sc-expr
  0 N B -> [if [anvil.prop.bump-bool B] N N]
  1 _ B -> [and [anvil.prop.bump-bool B] false]
  2 _ B -> [or [anvil.prop.bump-bool B] true]
  3 N _ -> [let t [cons N []] [cons t t]]
  4 N B -> [if [= x x] [+ N 1] [+ N 2]]
  _ N B -> [if [anvil.prop.bump-bool B] [+ x N] [+ x N]])

(define anvil.prop.eval-with-hits
  Expr XVal ->
    (let _ (set anvil.prop.*hits* 0)
         Res (eval-kl [let x XVal Expr])
         Hits (value anvil.prop.*hits*)
      [Res Hits]))

(define anvil.prop.check-sc
  [Kind N B] ->
    (let Expr (anvil.prop.build-sc-expr Kind N B)
         Opt (anvil.sc 64 Expr [] [] [x])
         Orig (anvil.prop.eval-with-hits Expr N)
         After (anvil.prop.eval-with-hits Opt N)
      (= Orig After)))

(anvil.prop.assert-prop "sc-preserves-effects-and-values" 7 200
  (fn anvil.prop.gen-sc-case)
  (fn anvil.prop.check-sc))

\\ --- Property 3: KBO strict partial order (irreflexive & asymmetric) ---

(define anvil.prop.gen-term
  0 S -> (nth (+ 1 (prop.draw-nat S 3)) [a b x y])
  Depth S ->
    (let Choice (prop.draw-nat S 4)
      (cases (= Choice 0) (nth (+ 1 (prop.draw-nat S 3)) [a b x y])
             (= Choice 1) [f (anvil.prop.gen-term (- Depth 1) S)]
             (= Choice 2) [g (anvil.prop.gen-term (- Depth 1) S) (anvil.prop.gen-term (- Depth 1) S)]
             (= Choice 3) [h (anvil.prop.gen-term (- Depth 1) S) (anvil.prop.gen-term (- Depth 1) S)]
             true         [f (anvil.prop.gen-term (- Depth 1) S)])))

(define anvil.prop.gen-term-pair
  S -> [(anvil.prop.gen-term 3 S) (anvil.prop.gen-term 3 S)])

(define anvil.prop.check-kbo
  [T1 T2] ->
    (and (not (anvil.kbo> T1 T1 [x y]))
         (not (anvil.kbo> T2 T2 [x y]))
         (not (and (anvil.kbo> T1 T2 [x y]) (anvil.kbo> T2 T1 [x y])))))

(anvil.prop.assert-prop "kbo-irreflexive-and-asymmetric" 13 200
  (fn anvil.prop.gen-term-pair)
  (fn anvil.prop.check-kbo))

\\ --- Property 4: FIPS 180-4 SHA-256 test vectors + determinism/avalanche ---

(if (and (= (anvil.sha256-hex "")
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
         (= (anvil.sha256-hex "abc")
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
         (= (anvil.sha256-hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"))
    (output "[PROP PASS] sha256-nist-vectors~%")
    (error "[PROP FAIL] sha256-nist-vectors mismatch"))

(define anvil.prop.gen-str-loop
  0 _ Acc -> Acc
  N S Acc -> (anvil.prop.gen-str-loop (- N 1) S (cn Acc (n->string (+ 97 (prop.draw-nat S 25))))))

(define anvil.prop.gen-str
  S -> (anvil.prop.gen-str-loop (prop.draw-nat S 70) S ""))

(define anvil.prop.check-sha256
  Str ->
    (let H1 (anvil.sha256-hex Str)
         H2 (anvil.sha256-hex Str)
         H3 (anvil.sha256-hex (cn Str "z"))
      (and (= H1 H2)
           (= (shen-jit.bytes-length H1) 64)
           (not (= H1 H3)))))

(anvil.prop.assert-prop "sha256-determinism-and-avalanche" 19 100
  (fn anvil.prop.gen-str)
  (fn anvil.prop.check-sha256))

\\ --- Property 5: Size-pruned homeomorphic embedding invariants ---

(define anvil.prop.check-embed
  [T1 T2] ->
    (and (anvil.embed? T1 T1 [x y])
         (anvil.embed? T2 T2 [x y])
         (if (anvil.embed? T1 T2 [x y])
             (<= (anvil.term-size T1) (anvil.term-size T2))
             true)))

(anvil.prop.assert-prop "embed-reflexive-and-size-monotone" 23 200
  (fn anvil.prop.gen-term-pair)
  (fn anvil.prop.check-embed))

(output "All ANVIL -m prop properties passed~%")
