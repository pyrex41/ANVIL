\\ tools/anvil-manifest.shen
\\ Auditable JSON build witness manifests (with pure-Shen FIPS 180-4 SHA-256
\\ content digests and claim verification) and per-phase forge profiling.

(set anvil.*version* "0.3.0")
(set anvil.*fuzz-log* [])
(set anvil.*sc-log* [])
(set anvil.*proof-log* [])
(set anvil.*profile-log* [])
(set anvil.*manifest-path* "")
(set anvil.*profile-mode* false)
(set anvil.*buri-bundle-dir* "")
(set anvil.*legacy-json* false)
(set anvil.*bundle-targets* [])
(set anvil.*bundle-spec-defs* [])
(set anvil.*bundle-variants* [])
(set anvil.*bundle-hops* [])
(set anvil.*egraph-trace* [])

(define anvil.manifest.reset
  -> (do (set anvil.*fuzz-log* [])
         (set anvil.*sc-log* [])
         (set anvil.*proof-log* [])
         (set anvil.*profile-log* [])
         (set anvil.*bundle-targets* [])
         (set anvil.*bundle-spec-defs* [])
         (set anvil.*bundle-variants* [])
         (set anvil.*bundle-hops* [])
         (set anvil.*egraph-trace* [])
         ok))

(define anvil.bundle.reset-egraph-trace
  -> (do (set anvil.*egraph-trace* []) ok))

(define anvil.bundle.record-egraph-rewrite
  From To ->
    (set anvil.*egraph-trace* [[From To] | (value anvil.*egraph-trace*)]))

(define anvil.bundle.record-target
  Fn Changed SpecKL ResidualKL ResDefs SpecCache EgraphTrace ->
    (set anvil.*bundle-targets*
         [[Fn Changed SpecKL ResidualKL ResDefs SpecCache EgraphTrace]
          | (value anvil.*bundle-targets*)]))

(define anvil.bundle.record-hops
  F Hops ->
    (set anvil.*bundle-hops* [[F Hops] | (value anvil.*bundle-hops*)]))

(define anvil.manifest.record-fuzz
  Name Seed Trials ->
    (set anvil.*fuzz-log* [[Name Seed Trials] | (value anvil.*fuzz-log*)]))

(define anvil.manifest.record-sc
  Fn ResCount Changed ->
    (set anvil.*sc-log* [[Fn ResCount Changed] | (value anvil.*sc-log*)]))

\\ Status is unchanged, proved (Notes are the facts about numbers it assumes),
\\ proved-calls (the same, for calls with all arguments only) or unproved (Notes
\\ has the reason).
(define anvil.manifest.record-proof
  Fn Status Notes ->
    (set anvil.*proof-log* [[Fn Status Notes] | (value anvil.*proof-log*)]))

(define anvil.manifest.record-phase
  Phase Ms ->
    (set anvil.*profile-log* [[Phase Ms] | (value anvil.*profile-log*)]))

(define anvil.dq -> (n->string 34))
(define anvil.bs -> (n->string 92))
(define anvil.nl -> (n->string 10))

\\ --- 1. Pure-Shen FIPS 180-4 SHA-256 ---

(define anvil.make-pow2-vec
  -> (let V (absvector 33)
       (anvil.fill-pow2 V 0 1)))

(define anvil.fill-pow2
  V 33 _ -> V
  V I Val -> (do (address-> V I Val) (anvil.fill-pow2 V (+ I 1) (* Val 2))))

(set anvil.*pow2* (anvil.make-pow2-vec))

(define anvil.pow2
  N -> (<-address (value anvil.*pow2*) N))

(define anvil.u32
  X -> (shen-jit.remainder X 4294967296))

(define anvil.u32-add
  A B -> (shen-jit.remainder (+ A B) 4294967296))

(define anvil.u32-not
  X -> (- 4294967295 X))

(define anvil.u32-shr
  X N -> (shen-jit.quotient X (anvil.pow2 N)))

(define anvil.u32-rotr
  X N ->
    (let P (anvil.pow2 N)
      (+ (shen-jit.quotient X P)
         (* (shen-jit.remainder X P) (anvil.pow2 (- 32 N))))))

(define anvil.bit-and4
  0 0 _ Acc -> Acc
  A B Mult Acc ->
    (let BA (shen-jit.remainder A 2)
         BB (shen-jit.remainder B 2)
         NextAcc (if (and (= BA 1) (= BB 1)) (+ Acc Mult) Acc)
      (anvil.bit-and4 (shen-jit.quotient A 2) (shen-jit.quotient B 2) (* Mult 2) NextAcc)))

(define anvil.bit-xor4
  0 0 _ Acc -> Acc
  A B Mult Acc ->
    (let BA (shen-jit.remainder A 2)
         BB (shen-jit.remainder B 2)
         NextAcc (if (not (= BA BB)) (+ Acc Mult) Acc)
      (anvil.bit-xor4 (shen-jit.quotient A 2) (shen-jit.quotient B 2) (* Mult 2) NextAcc)))

(define anvil.make-nib-table
  Op ->
    (let V (absvector 256)
      (anvil.fill-nib-table V Op 0)))

(define anvil.fill-nib-table
  V _ 256 -> V
  V Op I ->
    (let A (shen-jit.quotient I 16)
         B (shen-jit.remainder I 16)
         _ (address-> V I (Op A B 1 0))
      (anvil.fill-nib-table V Op (+ I 1))))

(set anvil.*and4* (anvil.make-nib-table (fn anvil.bit-and4)))
(set anvil.*xor4* (anvil.make-nib-table (fn anvil.bit-xor4)))

(define anvil.u32-binop-loop
  0 0 _ _ Acc -> Acc
  A B Tbl Mult Acc ->
    (let NA (shen-jit.remainder A 16)
         NB (shen-jit.remainder B 16)
         R (<-address Tbl (+ (* NA 16) NB))
      (anvil.u32-binop-loop (shen-jit.quotient A 16) (shen-jit.quotient B 16)
                            Tbl (* Mult 16) (+ Acc (* R Mult)))))

(define anvil.u32-and
  A B -> (anvil.u32-binop-loop A B (value anvil.*and4*) 1 0))

(define anvil.u32-xor
  A B -> (anvil.u32-binop-loop A B (value anvil.*xor4*) 1 0))

(define anvil.list->vec
  Xs -> (let V (absvector (length Xs)) (anvil.fill-vec V Xs 0)))

(define anvil.fill-vec
  V [] _ -> V
  V [X | Xs] I -> (do (address-> V I X) (anvil.fill-vec V Xs (+ I 1))))

(set anvil.*sha256-k*
  (anvil.list->vec
    [1116352408 1899447441 3049323471 3921009573  961987163 1508970993 2453635748 2870763221
     3624381080  310598401  607225278 1426881987 1925078388 2162078206 2614888103 3248222580
     3835390401 4022224774  264347078  604807628  770255983 1249150122 1555081692 1996064986
     2554220882 2821834349 2952996808 3210313671 3336571891 3584528711  113926993  338241895
      666307205  773529912 1294757372 1396182291 1695183700 1986661051 2177026350 2456956037
     2730485921 2820302411 3259730800 3345764771 3516065817 3600352804 4094571909  275423344
      430227734  506948616  659060556  883997877  958139571 1322822218 1537002063 1747873779
     1955562222 2024104815 2227730452 2361852424 2428436474 2756734187 3204031479 3329325298]))

(define anvil.sha256-pad-byte
  Str Len Total I ->
    (cases (< I Len) (shen-jit.u8 Str I)
           (= I Len) 128
           (>= I (- Total 8))
           (let BitLen (* Len 8)
                Shift (* 8 (- (- Total 1) I))
             (if (>= Shift 32)
                 (shen-jit.remainder
                   (shen-jit.quotient (shen-jit.quotient BitLen 4294967296)
                                      (anvil.pow2 (- Shift 32)))
                   256)
                 (shen-jit.remainder (shen-jit.quotient BitLen (anvil.pow2 Shift)) 256)))
           true 0))

(define anvil.sha256-fill-w0
  _ _ _ _ W 16 -> W
  Str Len Total Off W I ->
    (let Base (+ Off (* I 4))
         B0 (anvil.sha256-pad-byte Str Len Total Base)
         B1 (anvil.sha256-pad-byte Str Len Total (+ Base 1))
         B2 (anvil.sha256-pad-byte Str Len Total (+ Base 2))
         B3 (anvil.sha256-pad-byte Str Len Total (+ Base 3))
         Word (+ (* B0 16777216) (+ (* B1 65536) (+ (* B2 256) B3)))
         _ (address-> W I Word)
      (anvil.sha256-fill-w0 Str Len Total Off W (+ I 1))))

(define anvil.sha256-expand-w
  W 64 -> W
  W I ->
    (let W15 (<-address W (- I 15))
         W2  (<-address W (- I 2))
         S0 (anvil.u32-xor (anvil.u32-xor (anvil.u32-rotr W15 7) (anvil.u32-rotr W15 18))
                           (anvil.u32-shr W15 3))
         S1 (anvil.u32-xor (anvil.u32-xor (anvil.u32-rotr W2 17) (anvil.u32-rotr W2 19))
                           (anvil.u32-shr W2 10))
         Val (anvil.u32 (+ (<-address W (- I 16)) (+ S0 (+ (<-address W (- I 7)) S1))))
         _ (address-> W I Val)
      (anvil.sha256-expand-w W (+ I 1))))

(define anvil.sha256-rounds
  64 _ A B C D E F G H -> [A B C D E F G H]
  I W A B C D E F G H ->
    (let S1 (anvil.u32-xor (anvil.u32-xor (anvil.u32-rotr E 6) (anvil.u32-rotr E 11))
                           (anvil.u32-rotr E 25))
         Ch (anvil.u32-xor (anvil.u32-and E F) (anvil.u32-and (anvil.u32-not E) G))
         T1 (anvil.u32 (+ H (+ S1 (+ Ch (+ (<-address (value anvil.*sha256-k*) I) (<-address W I))))))
         S0 (anvil.u32-xor (anvil.u32-xor (anvil.u32-rotr A 2) (anvil.u32-rotr A 13))
                           (anvil.u32-rotr A 22))
         Maj (anvil.u32-xor (anvil.u32-xor (anvil.u32-and A B) (anvil.u32-and A C))
                            (anvil.u32-and B C))
         T2 (anvil.u32-add S0 Maj)
      (anvil.sha256-rounds (+ I 1) W
        (anvil.u32-add T1 T2) A B C (anvil.u32-add D T1) E F G)))

(define anvil.sha256-blocks
  _ _ Total Off State -> State where (>= Off Total)
  Str Len Total Off [H0 H1 H2 H3 H4 H5 H6 H7] ->
    (let W (anvil.sha256-expand-w
             (anvil.sha256-fill-w0 Str Len Total Off (absvector 64) 0) 16)
         Res (anvil.sha256-rounds 0 W H0 H1 H2 H3 H4 H5 H6 H7)
         NewState [(anvil.u32-add H0 (nth 1 Res))
                   (anvil.u32-add H1 (nth 2 Res))
                   (anvil.u32-add H2 (nth 3 Res))
                   (anvil.u32-add H3 (nth 4 Res))
                   (anvil.u32-add H4 (nth 5 Res))
                   (anvil.u32-add H5 (nth 6 Res))
                   (anvil.u32-add H6 (nth 7 Res))
                   (anvil.u32-add H7 (nth 8 Res))]
      (anvil.sha256-blocks Str Len Total (+ Off 64) NewState)))

(define anvil.hex-nibble
  N -> (nth (+ N 1) ["0" "1" "2" "3" "4" "5" "6" "7" "8" "9" "a" "b" "c" "d" "e" "f"]))

(define anvil.hex8-loop
  0 _ Acc -> Acc
  K N Acc ->
    (let Nib (shen-jit.remainder N 16)
         Rest (shen-jit.quotient N 16)
      (anvil.hex8-loop (- K 1) Rest (cn (anvil.hex-nibble Nib) Acc))))

(define anvil.hex8
  N -> (anvil.hex8-loop 8 N ""))

(define anvil.hex-words
  [] -> ""
  [W | Ws] -> (cn (anvil.hex8 W) (anvil.hex-words Ws)))

(define anvil.sha256-hex
  Str ->
    (let Len (shen-jit.bytes-length Str)
         Rem (shen-jit.remainder (+ Len 9) 64)
         Total (if (= Rem 0) (+ Len 9) (+ (+ Len 9) (- 64 Rem)))
         Init [1779033703 3144134277 1013904242 2773480762
               1359893119 2600822924  528734635 1541459225]
         Final (anvil.sha256-blocks Str Len Total 0 Init)
      (anvil.hex-words Final)))

(define anvil.str-digest
  Str -> (cn "sha256:" (anvil.sha256-hex Str)))

(define anvil.file-digest
  "" -> ""
  Path ->
    (trap-error
      (anvil.str-digest (read-file-as-string Path))
      (/. E "")))

\\ --- 2. JSON Formatting & Field/Array Parsing ---

(define anvil.json-escape-chars
  [] -> ""
  [C | Cs] ->
    (let Esc (cases (= C 34) (cn (anvil.bs) (anvil.dq))
                    (= C 92) (cn (anvil.bs) (anvil.bs))
                    (= C 10) (cn (anvil.bs) "n")
                    (= C 13) (cn (anvil.bs) "r")
                    (= C 9)  (cn (anvil.bs) "t")
                    true (n->string C))
      (cn Esc (anvil.json-escape-chars Cs))))

(define anvil.str->bytes
  Str I Len -> [] where (= I Len)
  Str I Len -> [(shen-jit.u8 Str I) | (anvil.str->bytes Str (+ I 1) Len)])

(define anvil.json-str
  S -> (let Str (if (string? S) S (str S))
            Q (anvil.dq)
         (cn Q (cn (anvil.json-escape-chars
                     (anvil.str->bytes Str 0 (shen-jit.bytes-length Str)))
                   Q))))

(define anvil.json-bool
  true -> "true"
  false -> "false")

(define anvil.json-join
  [] _ -> ""
  [X] _ -> X
  [X | Xs] Sep -> (cn X (cn Sep (anvil.json-join Xs Sep))))

(define anvil.json-array
  Items -> (cn "[" (cn (anvil.json-join Items ", ") "]")))

(define anvil.json-kv
  K V -> (cn (anvil.json-str K) (cn ": " V)))

(define anvil.json-fuzz-entry
  [Name Seed Trials] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "name" (anvil.json-str Name))
                   (anvil.json-kv "seed" (str Seed))
                   (anvil.json-kv "trials" (str Trials))]
                  ", ")
                "}")))

(define anvil.json-sc-entry
  [Fn ResCount Changed] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "fn" (anvil.json-str Fn))
                   (anvil.json-kv "residual_helpers" (str ResCount))
                   (anvil.json-kv "changed" (anvil.json-bool Changed))]
                  ", ")
                "}")))

(define anvil.json-proof-entry
  [Fn Status Notes] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "fn" (anvil.json-str Fn))
                   (anvil.json-kv "status" (anvil.json-str Status))
                   (anvil.json-kv (if (= Status unproved) "reason" "assumes")
                     (anvil.json-array (map (fn anvil.json-str) Notes)))]
                  ", ")
                "}")))

(define anvil.json-phase-entry
  [Phase Ms] -> (anvil.json-kv Phase (str Ms)))

(define anvil.substr-match?
  _ _ _ J SubLen -> true where (= J SubLen)
  Str Sub I J SubLen ->
    (and (= (shen-jit.u8 Str (+ I J)) (shen-jit.u8 Sub J))
         (anvil.substr-match? Str Sub I (+ J 1) SubLen)))

(define anvil.json-find-substr
  Str Sub I SLen SubLen -> -1 where (> (+ I SubLen) SLen)
  Str Sub I SLen SubLen ->
    (if (anvil.substr-match? Str Sub I 0 SubLen)
        I
        (anvil.json-find-substr Str Sub (+ I 1) SLen SubLen)))

(define anvil.json-read-str-with-end
  Str I Len Acc -> [Acc I] where (>= I Len)
  Str I Len Acc ->
    (let C (shen-jit.u8 Str I)
      (cases (= C 34) [Acc (+ I 1)]
             (and (= C 92) (< (+ I 1) Len))
             (let Next (shen-jit.u8 Str (+ I 1))
                  Ch (cases (= Next 110) (n->string 10)
                            (= Next 114) (n->string 13)
                            (= Next 116) (n->string 9)
                            true (n->string Next))
               (anvil.json-read-str-with-end Str (+ I 2) Len (cn Acc Ch)))
             true
             (anvil.json-read-str-with-end Str (+ I 1) Len (cn Acc (n->string C))))))

(define anvil.json-skip-ws
  Str I Len -> I where (>= I Len)
  Str I Len ->
    (let C (shen-jit.u8 Str I)
      (if (or (= C 32) (= C 9) (= C 10) (= C 13))
          (anvil.json-skip-ws Str (+ I 1) Len)
          I)))

(define anvil.json-get-str
  Json Key ->
    (let Needle (cn (anvil.json-str Key) ":")
         SLen (shen-jit.bytes-length Json)
         NLen (shen-jit.bytes-length Needle)
         Pos (anvil.json-find-substr Json Needle 0 SLen NLen)
      (if (< Pos 0)
          ""
          (let Start (anvil.json-skip-ws Json (+ Pos NLen) SLen)
            (if (and (< Start SLen) (= (shen-jit.u8 Json Start) 34))
                (hd (anvil.json-read-str-with-end Json (+ Start 1) SLen ""))
                "")))))

(define anvil.json-read-str-array-loop
  Str I Len Acc -> (reverse Acc) where (>= I Len)
  Str I Len Acc ->
    (let J (anvil.json-skip-ws Str I Len)
      (if (>= J Len)
          (reverse Acc)
          (let C (shen-jit.u8 Str J)
            (cases (= C 93) (reverse Acc)
                   (= C 44) (anvil.json-read-str-array-loop Str (+ J 1) Len Acc)
                   (= C 34)
                   (let Pair (anvil.json-read-str-with-end Str (+ J 1) Len "")
                     (anvil.json-read-str-array-loop Str (hd (tl Pair)) Len [(hd Pair) | Acc]))
                   true (reverse Acc))))))

(define anvil.json-get-str-array
  Json Key ->
    (let Needle (cn (anvil.json-str Key) ":")
         SLen (shen-jit.bytes-length Json)
         NLen (shen-jit.bytes-length Needle)
         Pos (anvil.json-find-substr Json Needle 0 SLen NLen)
      (if (< Pos 0)
          []
          (let Start (anvil.json-skip-ws Json (+ Pos NLen) SLen)
            (if (and (< Start SLen) (= (shen-jit.u8 Json Start) 91))
                (anvil.json-read-str-array-loop Json (+ Start 1) SLen [])
                [])))))

\\ --- 3. Manifest Writing & Independent Claim Verification ---

(define anvil.format-manifest
  Mode Source Target Entry Closed ->
    (let NL (anvil.nl)
         FuzzJson (anvil.json-array (map (fn anvil.json-fuzz-entry) (reverse (value anvil.*fuzz-log*))))
         DefvJson (anvil.json-array (map (fn anvil.json-str) (reverse (value anvil.*verified-fns*))))
         LawsJson (anvil.json-array (map (/. L (anvil.json-str (hd L))) (reverse (value anvil.*verified-laws*))))
         ScJson   (anvil.json-array (map (fn anvil.json-sc-entry) (reverse (value anvil.*sc-log*))))
         ProfJson (cn "{" (cn (anvil.json-join (map (fn anvil.json-phase-entry) (reverse (value anvil.*profile-log*))) ", ") "}"))
         SrcDigest (anvil.file-digest Source)
         Fields   [(cn "  " (anvil.json-kv "anvil_version" (anvil.json-str (value anvil.*version*))))
                   (cn "  " (anvil.json-kv "shen_version" (anvil.json-str (value *version*))))
                   (cn "  " (anvil.json-kv "mode" (anvil.json-str Mode)))
                   (cn "  " (anvil.json-kv "source" (anvil.json-str Source)))
                   (cn "  " (anvil.json-kv "source_digest" (anvil.json-str SrcDigest)))
                   (cn "  " (anvil.json-kv "target" (anvil.json-str Target)))
                   (cn "  " (anvil.json-kv "entry" (anvil.json-str Entry)))
                   (cn "  " (anvil.json-kv "closed" (anvil.json-bool Closed)))
                   (cn "  " (anvil.json-kv "fuzz_checks" FuzzJson))
                   (cn "  " (anvil.json-kv "defverified" DefvJson))
                   (cn "  " (anvil.json-kv "verified_laws" LawsJson))
                   (cn "  " (anvil.json-kv "law_mode" (anvil.json-str (str (value anvil.*law-mode*)))))
                   (cn "  " (anvil.json-kv "egraph_rule_count" (str (length (value anvil.*egraph-rules*)))))
                   (cn "  " (anvil.json-kv "targets" ScJson))
                   (cn "  " (anvil.json-kv "proofs" (anvil.json-array (map (fn anvil.json-proof-entry) (reverse (value anvil.*proof-log*))))))
                   (cn "  " (anvil.json-kv "profile_ms" ProfJson))]
      (cn "{" (cn NL (cn (anvil.json-join Fields (cn "," NL)) (cn NL (cn "}" NL)))))))

(define anvil.write-manifest
  "" _ _ _ _ _ -> ok
  Path Mode Source Target Entry Closed ->
    (let Body (anvil.format-manifest Mode Source Target Entry Closed)
         _ (write-to-file Path Body)
      (do (output "[ANVIL] Wrote manifest ~A~%" Path) ok)))

(define anvil.check-claimed-set
  _ [] _ -> true
  Kind [Claim | Rest] Actual ->
    (if (element? Claim Actual)
        (anvil.check-claimed-set Kind Rest Actual)
        (error "[ANVIL] Manifest claim mismatch: ~A ~A was not verified" Kind Claim)))

(define anvil.check-manifest
  Path ->
    (let Json (read-file-as-string Path)
         Source (anvil.json-get-str Json "source")
         Expected (anvil.json-get-str Json "source_digest")
         ClaimedDefv (anvil.json-get-str-array Json "defverified")
         ClaimedLaws (anvil.json-get-str-array Json "verified_laws")
         Actual (anvil.file-digest Source)
      (cases (= Source "")
             (error "[ANVIL] Manifest missing source field: ~A" Path)
             (= Expected "")
             (error "[ANVIL] Manifest missing source_digest field: ~A" Path)
             (not (= Expected Actual))
             (error "[ANVIL] Manifest source digest mismatch for ~A (expected ~A, got ~A)"
                    Source Expected Actual)
             true
             (let _ (anvil.cli.verify [Source])
                  ActualDefv (map (fn str) (value anvil.*verified-fns*))
                  ActualLaws (map (/. L (str (hd L))) (value anvil.*verified-laws*))
                  _ (anvil.check-claimed-set "defverified" ClaimedDefv ActualDefv)
                  _ (anvil.check-claimed-set "verified_law" ClaimedLaws ActualLaws)
               (do (output "[ANVIL] Manifest verified: ~A (~A)~%" Path Actual)
                   true)))))

\\ --- 4. KLambda S-Expression Serializer & Buri Proof-Carrying Bundle ---

(define anvil.str-has-byte?
  Str Byte I Len -> false where (>= I Len)
  Str Byte I Len ->
    (if (= (shen-jit.u8 Str I) Byte)
        true
        (anvil.str-has-byte? Str Byte (+ I 1) Len)))

(define anvil.kl->sexp
  [] -> "()"
  X -> (if (anvil.str-has-byte? X 34 0 (shen-jit.bytes-length X))
           (error "[ANVIL] KLambda string literal contains raw quote: ~S" X)
           (cn (anvil.dq) (cn X (anvil.dq)))) where (string? X)
  [H | T] -> (cn "(" (cn (anvil.kl-list->sexp [H | T]) ")"))
  X -> (str X))

(define anvil.kl-list->sexp
  [X] -> (anvil.kl->sexp X)
  [X | Xs] -> (cn (anvil.kl->sexp X) (cn " " (anvil.kl-list->sexp Xs))) where (cons? Xs)
  [X | Y] -> (cn (anvil.kl->sexp X) (cn " . " (anvil.kl->sexp Y))))

(define anvil.alpha-lookup
  X [] -> X
  X [[K V] | _] -> V where (= X K)
  X [_ | Rest] -> (anvil.alpha-lookup X Rest))

(define anvil.alpha-bind-params
  [] Env Idx -> [[] Env Idx]
  [P | Ps] Env Idx ->
    (let NewName (intern (cn "V" (str Idx)))
         Res (anvil.alpha-bind-params Ps [[P NewName] | Env] (+ Idx 1))
         Rest (hd Res)
         Env2 (hd (tl Res))
         Idx2 (hd (tl (tl Res)))
      [[NewName | Rest] Env2 Idx2]))

(define anvil.alpha-norm-list
  [] _ Idx -> [[] Idx]
  [E | Es] Env Idx ->
    (let R1 (anvil.alpha-norm-expr E Env Idx)
         E1 (hd R1)
         Idx1 (hd (tl R1))
         R2 (anvil.alpha-norm-list Es Env Idx1)
         Es1 (hd R2)
         Idx2 (hd (tl R2))
      [[E1 | Es1] Idx2]))

(define anvil.alpha-norm-cond
  [] _ Idx -> [[] Idx]
  [[Test Body] | Rest] Env Idx ->
    (let RT (anvil.alpha-norm-expr Test Env Idx)
         Test1 (hd RT)
         Idx1 (hd (tl RT))
         RB (anvil.alpha-norm-expr Body Env Idx1)
         Body1 (hd RB)
         Idx2 (hd (tl RB))
         RR (anvil.alpha-norm-cond Rest Env Idx2)
         Rest1 (hd RR)
         Idx3 (hd (tl RR))
      [[[Test1 Body1] | Rest1] Idx3]))

(define anvil.alpha-norm-expr
  [protect X] _ Idx -> [[protect X] Idx]
  [fn F] _ Idx -> [[fn F] Idx]
  [let X Val Body] Env Idx ->
    (let RV (anvil.alpha-norm-expr Val Env Idx)
         Val1 (hd RV)
         Idx1 (hd (tl RV))
         NewName (intern (cn "V" (str Idx1)))
         RB (anvil.alpha-norm-expr Body [[X NewName] | Env] (+ Idx1 1))
         Body1 (hd RB)
         Idx2 (hd (tl RB))
      [[let NewName Val1 Body1] Idx2])
  [lambda X Body] Env Idx ->
    (let NewName (intern (cn "V" (str Idx)))
         RB (anvil.alpha-norm-expr Body [[X NewName] | Env] (+ Idx 1))
         Body1 (hd RB)
         Idx1 (hd (tl RB))
      [[lambda NewName Body1] Idx1])
  [cond | Clauses] Env Idx ->
    (let RC (anvil.alpha-norm-cond Clauses Env Idx)
      [[cond | (hd RC)] (hd (tl RC))])
  [Op | Args] Env Idx ->
    (let RO (anvil.alpha-norm-expr Op Env Idx)
         Op1 (hd RO)
         Idx1 (hd (tl RO))
         RA (anvil.alpha-norm-list Args Env Idx1)
         Args1 (hd RA)
         Idx2 (hd (tl RA))
      [[Op1 | Args1] Idx2]) where (cons? Op)
  [Op | Args] Env Idx ->
    (let RA (anvil.alpha-norm-list Args Env Idx)
         Args1 (hd RA)
         Idx1 (hd (tl RA))
      [[(anvil.alpha-lookup Op Env) | Args1] Idx1])
  X Env Idx -> [(anvil.alpha-lookup X Env) Idx] where (symbol? X)
  X _ Idx -> [X Idx])

(define anvil.kl-alpha-norm
  [defun F Params Body] ->
    (let RP (anvil.alpha-bind-params Params [] 0)
         Params1 (hd RP)
         Env1 (hd (tl RP))
         Idx1 (hd (tl (tl RP)))
         RB (anvil.alpha-norm-expr Body Env1 Idx1)
         Body1 (hd RB)
      [defun F Params1 Body1])
  Form -> Form)

(define anvil.kl-defs->text
  [] -> ""
  Defs -> (cn (anvil.json-join
                (map (/. D (anvil.kl->sexp (anvil.kl-alpha-norm D))) Defs)
                (anvil.nl))
              (anvil.nl)))

(define anvil.ends-with-slash?
  S -> (let Len (shen-jit.bytes-length S)
         (and (> Len 0) (= (shen-jit.u8 S (- Len 1)) 47))))

(define anvil.path-join
  Dir File -> (if (anvil.ends-with-slash? Dir)
                  (cn Dir File)
                  (cn Dir (cn "/" File))))

(define anvil.collect-defun-kl
  [] -> []
  [F | Fs] ->
    (let KL (trap-error (ps F) (/. E []))
      (if (and (cons? KL) (= (hd KL) defun))
          [KL | (anvil.collect-defun-kl Fs)]
          (anvil.collect-defun-kl Fs))))

(define anvil.bundle.capture-specs
  Targets ->
    (let Res (anvil.discover-dfs-list Targets [[] []])
         Order (hd (tl Res))
      (set anvil.*bundle-spec-defs* (anvil.collect-defun-kl Order))))

(define anvil.bundle-collect-specs
  [] -> []
  [[_ _ SpecKL _ _ _ _] | Rest] -> [SpecKL | (anvil.bundle-collect-specs Rest)])

(define anvil.bundle-collect-residuals
  [] -> []
  [[_ _ _ ResidualKL ResDefs _ _] | Rest] ->
    (append ResDefs [ResidualKL | (anvil.bundle-collect-residuals Rest)]))

(define anvil.json-datatype-entry
  [Name Ctors] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "name" (anvil.json-str Name))
                   (anvil.json-kv "ctors"
                     (anvil.json-array (map (/. C (anvil.json-str (anvil.kl->sexp C))) Ctors)))]
                  ", ")
                "}")))

(define anvil.json-defverified-eq
  [Fn Lhs Rhs] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "fn" (anvil.json-str Fn))
                   (anvil.json-kv "lhs" (anvil.json-str (anvil.kl->sexp Lhs)))
                   (anvil.json-kv "rhs" (anvil.json-str (anvil.kl->sexp Rhs)))]
                  ", ")
                "}")))

(define anvil.json-law-entry
  [Name Formula] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "name" (anvil.json-str Name))
                   (anvil.json-kv "formula" (anvil.json-str (anvil.kl->sexp Formula)))]
                  ", ")
                "}")))

(define anvil.json-egraph-rule-entry
  R ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "name" (anvil.json-str (egraph.rule-name R)))
                   (anvil.json-kv "lhs" (anvil.json-str (anvil.kl->sexp (egraph.rule-lhs R))))
                   (anvil.json-kv "rhs" (anvil.json-str (anvil.kl->sexp (egraph.rule-rhs R))))]
                  ", ")
                "}")))

(define anvil.json-egraph-rewrite
  [From To] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "from" (anvil.json-str (anvil.kl->sexp From)))
                   (anvil.json-kv "to" (anvil.json-str (anvil.kl->sexp To)))]
                  ", ")
                "}")))

(define anvil.json-spec-corr
  [GenCall ResFn Params] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "gen_call" (anvil.json-str (anvil.kl->sexp GenCall)))
                   (anvil.json-kv "residual_fn" (anvil.json-str ResFn))
                   (anvil.json-kv "params" (anvil.json-array (map (fn anvil.json-str) Params)))]
                  ", ")
                "}")))

(define anvil.json-bundle-target
  [Fn Changed SpecKL ResidualKL ResDefs SpecCache EgraphTrace] ->
    (cn "{" (cn (anvil.json-join
                  [(anvil.json-kv "fn" (anvil.json-str Fn))
                   (anvil.json-kv "changed" (anvil.json-bool Changed))
                   (anvil.json-kv "spec_kl" (anvil.json-str (anvil.kl->sexp SpecKL)))
                   (anvil.json-kv "residual_kl" (anvil.json-str (anvil.kl->sexp ResidualKL)))
                   (anvil.json-kv "residual_helpers"
                     (anvil.json-array (map (/. D (anvil.json-str (anvil.kl->sexp D))) ResDefs)))
                   (anvil.json-kv "egraph_rewrites"
                     (anvil.json-array (map (fn anvil.json-egraph-rewrite) EgraphTrace)))
                   (anvil.json-kv "spec_correspondence"
                     (anvil.json-array (map (fn anvil.json-spec-corr) SpecCache)))]
                  ", ")
                "}")))

(define anvil.find-defun-override
  _ [] -> []
  F [[defun F Params Body] | _] -> [[defun F Params Body]]
  F [_ | Rest] -> (anvil.find-defun-override F Rest))

(define anvil.overlay-defuns
  [] _ -> []
  [[defun F Params Body] | Rest] Overrides ->
    (let Hit (anvil.find-defun-override F Overrides)
         Def (if (cons? Hit) (hd Hit) [defun F Params Body])
      [Def | (anvil.overlay-defuns Rest Overrides)])
  [D | Rest] Overrides -> [D | (anvil.overlay-defuns Rest Overrides)])

(define anvil.write-variant-files
  _ _ [] -> []
  Dir ResDefs [[ProfileName DefList] | Rest] ->
    (let FileName (cn "variant-" (cn ProfileName ".kl"))
         FullPath (anvil.path-join Dir FileName)
         Text (anvil.kl-defs->text (anvil.overlay-defuns ResDefs DefList))
         _ (write-to-file FullPath Text)
      [FileName | (anvil.write-variant-files Dir ResDefs Rest)]))

(define anvil.find-bundle-target
  _ [] -> []
  F [[F Changed SpecKL ResidualKL ResDefs SpecCache EgraphTrace] | _] ->
    [F Changed SpecKL ResidualKL ResDefs SpecCache EgraphTrace]
  F [_ | Rest] -> (anvil.find-bundle-target F Rest))

(define anvil.format-datatype-sexp
  [Name Ctors] ->
    (if (empty? Ctors)
        (cn "(datatype " (cn (str Name) ")"))
        (cn "(datatype " (cn (str Name)
                             (cn " " (cn (anvil.json-join (map (fn anvil.kl->sexp) Ctors) " ") ")"))))))

(define anvil.format-datatypes-sexp
  Datatypes ->
    (let NL (anvil.nl)
         Entries (map (/. D (cn "    " (anvil.format-datatype-sexp D))) Datatypes)
      (cn "(datatypes" (cn NL (cn (anvil.json-join Entries NL) ")")))))

(define anvil.format-law-sexp
  [Name Formula] ->
    (cn "(law " (cn (str Name) (cn " " (cn (anvil.kl->sexp Formula) ")")))))

(define anvil.format-laws-sexp
  Laws ->
    (let NL (anvil.nl)
         Entries (map (/. L (cn "    " (anvil.format-law-sexp L))) Laws)
      (cn "(laws" (cn NL (cn (anvil.json-join Entries NL) ")")))))

(define anvil.alpha-norm-with-params
  F Params Expr ->
    (let Norm (anvil.kl-alpha-norm [defun F Params Expr])
      (hd (tl (tl (tl Norm))))))

(define anvil.format-sim-sexp
  [GenCall ResFn Params] ->
    (let Norm (anvil.kl-alpha-norm [defun ResFn Params GenCall])
         NormParams (hd (tl (tl Norm)))
         NormCall (hd (tl (tl (tl Norm))))
      (cn "(sim " (cn (anvil.kl->sexp NormCall)
                      (cn " " (cn (str ResFn)
                                  (cn " " (cn (anvil.kl->sexp NormParams) ")"))))))))

(define anvil.format-rw-sexp
  F Params [From To] ->
    (let NormFrom (anvil.alpha-norm-with-params F Params From)
         NormTo (anvil.alpha-norm-with-params F Params To)
      (cn "(rw " (cn (anvil.kl->sexp NormFrom)
                     (cn " " (cn (anvil.kl->sexp NormTo) ")"))))))

(define anvil.format-egraph-rewrites-sexp
  F Params Rewrites ->
    (let Entries (map (/. Rw (anvil.format-rw-sexp F Params Rw)) Rewrites)
      (cn "(egraph-rewrites " (cn (anvil.json-join Entries " ") ")"))))

(define anvil.format-hop-sexp
  [Pass FromDef ToDef] ->
    (let FromSexp (anvil.kl->sexp (anvil.kl-alpha-norm FromDef))
         ToSexp (anvil.kl->sexp (anvil.kl-alpha-norm ToDef))
      (cn "(hop " (cn (str Pass) (cn " " (cn FromSexp (cn " " (cn ToSexp ")"))))))))

(define anvil.format-target-parts
  F Hops Params SpecCache EgraphTrace ->
    (let NL (anvil.nl)
         HopLines (map (/. H (cn "    " (anvil.format-hop-sexp H))) Hops)
         SimLines (map (/. S (cn "    " (anvil.format-sim-sexp S))) SpecCache)
         EgLines (if (empty? EgraphTrace)
                     []
                     [(cn "    " (anvil.format-egraph-rewrites-sexp F Params EgraphTrace))])
         Body (append HopLines (append SimLines EgLines))
      (if (empty? Body)
          (cn "(target " (cn (str F) ")"))
          (cn "(target " (cn (str F) (cn NL (cn (anvil.json-join Body NL) ")")))))))

(define anvil.format-target-entry
  F Hops [F _ [defun _ Params _] _ _ SpecCache EgraphTrace] ->
    (anvil.format-target-parts F Hops Params SpecCache EgraphTrace)
  F Hops _ ->
    (anvil.format-target-parts F Hops [] [] []))

(define anvil.format-target-cert-sexp
  [F Hops] Targets ->
    (anvil.format-target-entry F Hops (anvil.find-bundle-target F Targets)))

(define anvil.format-target-hops-sexp
  [F Hops] -> (anvil.format-target-parts F Hops [] [] []))

(define anvil.format-cert-kl-v2
  TargetHops Targets Datatypes Laws ->
    (let NL (anvil.nl)
         DtLines (if (empty? Datatypes)
                     []
                     [(cn "  " (anvil.format-datatypes-sexp Datatypes))])
         LawLines (if (empty? Laws)
                      []
                      [(cn "  " (anvil.format-laws-sexp Laws))])
         TargetLines (map (/. T (cn "  " (anvil.format-target-cert-sexp T Targets))) TargetHops)
         Sections (append DtLines (append LawLines TargetLines))
      (if (empty? Sections)
          (cn "(cert-v2)" NL)
          (cn "(cert-v2" (cn NL (cn (anvil.json-join Sections NL) (cn ")" NL)))))))

(define anvil.format-digest-sexp
  Key Val -> (cn "(" (cn Key (cn " " (cn (anvil.kl->sexp Val) ")")))))

(define anvil.format-meta-sexp
  SrcDigest SpecDigest ResDigest EntryDigest ->
    (let NL (anvil.nl)
         FmtLine (cn "    (format " (cn (anvil.kl->sexp "anvil-buri-bundle-3") ")"))
         DigEntries [(cn "      " (anvil.format-digest-sexp "source" SrcDigest))
                     (cn "      " (anvil.format-digest-sexp "spec" SpecDigest))
                     (cn "      " (anvil.format-digest-sexp "residual" ResDigest))
                     (cn "      " (anvil.format-digest-sexp "entry" EntryDigest))]
         DigBlock (cn "    (digests" (cn NL (cn (anvil.json-join DigEntries NL) ")")))
      (cn "(meta" (cn NL (cn FmtLine (cn NL (cn DigBlock ")")))))))

(define anvil.format-op-list-sexp
  Tag [] -> (cn "(" (cn Tag ")"))
  Tag Ops -> (cn "(" (cn Tag (cn " " (cn (anvil.json-join (map (fn anvil.kl->sexp) Ops) " ") ")")))))

(define anvil.format-b-theory-sexp
  AcOps AssocOps CommOps ->
    (let NL (anvil.nl)
         Entries [(cn "    " (anvil.format-op-list-sexp "ac" AcOps))
                  (cn "    " (anvil.format-op-list-sexp "assoc" AssocOps))
                  (cn "    " (anvil.format-op-list-sexp "comm" CommOps))]
      (cn "(b-theory" (cn NL (cn (anvil.json-join Entries NL) ")")))))

(define anvil.format-target-parts-ind
  Ind F Hops Params SpecCache EgraphTrace ->
    (let NL (anvil.nl)
         ChildInd (cn Ind "  ")
         HopLines (map (/. H (cn ChildInd (anvil.format-hop-sexp H))) Hops)
         SimLines (map (/. S (cn ChildInd (anvil.format-sim-sexp S))) SpecCache)
         EgLines (if (empty? EgraphTrace)
                     []
                     [(cn ChildInd (anvil.format-egraph-rewrites-sexp F Params EgraphTrace))])
         Body (append HopLines (append SimLines EgLines))
      (if (empty? Body)
          (cn Ind (cn "(target " (cn (str F) ")")))
          (cn Ind (cn "(target " (cn (str F) (cn NL (cn (anvil.json-join Body NL) ")"))))))))

(define anvil.format-target-entry-ind
  Ind F Hops [F _ [defun _ Params _] _ _ SpecCache EgraphTrace] ->
    (anvil.format-target-parts-ind Ind F Hops Params SpecCache EgraphTrace)
  Ind F Hops _ ->
    (anvil.format-target-parts-ind Ind F Hops [] [] []))

(define anvil.format-targets-sexp
  TargetHops Targets ->
    (let NL (anvil.nl)
         Entries (map (/. T
                        (let F (hd T)
                             Hops (hd (tl T))
                          (anvil.format-target-entry-ind "    " F Hops (anvil.find-bundle-target F Targets))))
                      TargetHops)
      (if (empty? Entries)
          "(targets)"
          (cn "(targets" (cn NL (cn (anvil.json-join Entries NL) ")"))))))

(define anvil.format-cert-kl-v3
  SrcDigest SpecDigest ResDigest EntryDigest TargetHops Targets Datatypes Laws AcOps AssocOps CommOps ->
    (let NL (anvil.nl)
         MetaLine (cn "  " (anvil.format-meta-sexp SrcDigest SpecDigest ResDigest EntryDigest))
         TargetsLine (cn "  " (anvil.format-targets-sexp TargetHops Targets))
         DtLines (if (empty? Datatypes)
                     []
                     [(cn "  " (anvil.format-datatypes-sexp Datatypes))])
         LawLines (if (empty? Laws)
                      []
                      [(cn "  " (anvil.format-laws-sexp Laws))])
         BLine (cn "  " (anvil.format-b-theory-sexp AcOps AssocOps CommOps))
         Sections (append [MetaLine TargetsLine] (append DtLines (append LawLines [BLine])))
      (cn "(cert-v3" (cn NL (cn (anvil.json-join Sections NL) (cn ")" NL))))))

(define anvil.format-cert-kl
  TargetHops ->
    (anvil.format-cert-kl-v2
      TargetHops
      (reverse (value anvil.*bundle-targets*))
      (reverse (value anvil.*datatypes*))
      (reverse (value anvil.*verified-laws*))))

(define anvil.format-certificate
  Source Entry Closed SpecDigest ResDigest EntryDigest CertKlDigest Targets VariantFiles ->
    (let NL (anvil.nl)
         BJson (cn "{" (cn (anvil.json-join
                             [(anvil.json-kv "ac" (anvil.json-array (map (fn anvil.json-str) (value anvil.*ac-ops*))))
                              (anvil.json-kv "assoc" (anvil.json-array (map (fn anvil.json-str) (value anvil.*assoc-ops*))))
                              (anvil.json-kv "comm" (anvil.json-array (map (fn anvil.json-str) (value anvil.*comm-ops*))))]
                             ", ")
                           "}"))
         DtJson (anvil.json-array (map (fn anvil.json-datatype-entry) (value anvil.*datatypes*)))
         DefvJson (anvil.json-array (map (fn anvil.json-str) (reverse (value anvil.*verified-fns*))))
         DefvEqsJson (anvil.json-array (map (fn anvil.json-defverified-eq) (reverse (value anvil.*defverified-eqs*))))
         LawsJson (anvil.json-array (map (fn anvil.json-law-entry) (reverse (value anvil.*verified-laws*))))
         AllRules (append (value anvil.*egraph-rules*) (anvil.structural-egraph-rules))
         RulesJson (anvil.json-array (map (fn anvil.json-egraph-rule-entry) AllRules))
         TargetsJson (anvil.json-array (map (fn anvil.json-bundle-target) Targets))
         VariantsJson (anvil.json-array (map (fn anvil.json-str) VariantFiles))
         SrcDigest (anvil.file-digest Source)
         Fields [(cn "  " (anvil.json-kv "format" (anvil.json-str "anvil-buri-bundle-1")))
                 (cn "  " (anvil.json-kv "anvil_version" (anvil.json-str (value anvil.*version*))))
                 (cn "  " (anvil.json-kv "shen_version" (anvil.json-str (value *version*))))
                 (cn "  " (anvil.json-kv "source" (anvil.json-str Source)))
                 (cn "  " (anvil.json-kv "source_digest" (anvil.json-str SrcDigest)))
                 (cn "  " (anvil.json-kv "entry" (anvil.json-str Entry)))
                 (cn "  " (anvil.json-kv "closed" (anvil.json-bool Closed)))
                 (cn "  " (anvil.json-kv "spec_kl" (anvil.json-str "spec.kl")))
                 (cn "  " (anvil.json-kv "spec_kl_digest" (anvil.json-str SpecDigest)))
                 (cn "  " (anvil.json-kv "residual_kl" (anvil.json-str "residual.kl")))
                 (cn "  " (anvil.json-kv "residual_kl_digest" (anvil.json-str ResDigest)))
                 (cn "  " (anvil.json-kv "entry_kl" (anvil.json-str "entry.kl")))
                 (cn "  " (anvil.json-kv "entry_kl_digest" (anvil.json-str EntryDigest)))
                 (cn "  " (anvil.json-kv "cert_kl" (anvil.json-str "cert.kl")))
                 (cn "  " (anvil.json-kv "cert_kl_digest" (anvil.json-str CertKlDigest)))
                 (cn "  " (anvil.json-kv "b_theory" BJson))
                 (cn "  " (anvil.json-kv "datatypes" DtJson))
                 (cn "  " (anvil.json-kv "defverified" DefvJson))
                 (cn "  " (anvil.json-kv "defverified_equations" DefvEqsJson))
                 (cn "  " (anvil.json-kv "verified_laws" LawsJson))
                 (cn "  " (anvil.json-kv "egraph_rules" RulesJson))
                 (cn "  " (anvil.json-kv "targets" TargetsJson))
                 (cn "  " (anvil.json-kv "variants" VariantsJson))]
      (cn "{" (cn NL (cn (anvil.json-join Fields (cn "," NL)) (cn NL (cn "}" NL)))))))

(define anvil.exclude-symbols
  [] _ -> []
  [X | Xs] Excluded ->
    (if (element? X Excluded)
        (anvil.exclude-symbols Xs Excluded)
        [X | (anvil.exclude-symbols Xs Excluded)]))

(define anvil.write-buri-bundle
  "" _ _ _ -> ok
  Dir Source Entry Closed ->
    (let Targets (reverse (value anvil.*bundle-targets*))
         TargetFns (map (fn hd) Targets)
         SpecDefs (let S (value anvil.*bundle-spec-defs*)
                    (if (empty? S) (anvil.bundle-collect-specs Targets) S))
         SpecText (anvil.kl-defs->text SpecDefs)
         ResOrder (if (empty? TargetFns)
                      []
                      (hd (tl (anvil.discover-dfs-list TargetFns [[] []]))))
         ResDefs (let D (anvil.collect-defun-kl ResOrder)
                   (if (empty? D) (anvil.bundle-collect-residuals Targets) D))
         ResText (anvil.kl-defs->text ResDefs)
         EntryOrder (anvil.exclude-symbols
                      (hd (tl (anvil.discover-dfs-list [Entry] [[] []])))
                      ResOrder)
         EntryDefs (anvil.collect-defun-kl EntryOrder)
         EntryText (anvil.kl-defs->text EntryDefs)
         SpecPath (anvil.path-join Dir "spec.kl")
         ResPath (anvil.path-join Dir "residual.kl")
         EntryPath (anvil.path-join Dir "entry.kl")
         CertKlPath (anvil.path-join Dir "cert.kl")
         CertPath (anvil.path-join Dir "certificate.json")
         _ (write-to-file SpecPath SpecText)
         _ (write-to-file ResPath ResText)
         _ (write-to-file EntryPath EntryText)
         SrcDigest (anvil.file-digest Source)
         SpecDigest (anvil.str-digest SpecText)
         ResDigest (anvil.str-digest ResText)
         EntryDigest (anvil.str-digest EntryText)
         CertKlText (anvil.format-cert-kl-v3
                      SrcDigest SpecDigest ResDigest EntryDigest
                      (reverse (value anvil.*bundle-hops*))
                      Targets
                      (reverse (value anvil.*datatypes*))
                      (reverse (value anvil.*verified-laws*))
                      (value anvil.*ac-ops*)
                      (value anvil.*assoc-ops*)
                      (value anvil.*comm-ops*))
         _ (write-to-file CertKlPath CertKlText)
         VariantFiles (anvil.write-variant-files Dir ResDefs (value anvil.*bundle-variants*))
         CertKlDigest (anvil.str-digest CertKlText)
         _ (if (value anvil.*legacy-json*)
               (write-to-file CertPath
                 (anvil.format-certificate Source Entry Closed SpecDigest ResDigest EntryDigest CertKlDigest Targets VariantFiles))
               ok)
         _ (if (= (value anvil.*emit-shen0-path*) "")
               ok
               (anvil.s0.lower-kl-file ResPath (value anvil.*emit-shen0-path*) "macos"
                 (map (fn hd) Targets)))
      (do (output "[ANVIL] Wrote Buri bundle ~A~%" Dir) ok)))
