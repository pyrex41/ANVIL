\\ Read the whole file as load does, so
\\ arities and macro expansion are settled before the database is built.
\\ Only the top-level query suffix is delayed. Its arguments, including
\\ calls to theorem constructors, must also wait until the program runs.
(define anvil.program.queries?
  [] -> true
  [[<-kb Goal] | Rest] -> (and (= 0 (occurrences <-kb Goal)) (anvil.program.queries? Rest))
  _ -> false)

(define anvil.program.split
  [] _ -> (error "expected a final sequence of <-kb queries")
  [[<-kb Goal] | Tail] Prefix ->
    [(reverse Prefix) | [[<-kb Goal] | Tail]]
    where (anvil.program.queries? [[<-kb Goal] | Tail])
  [[<-kb | _] | _] _ -> (error "expected only unary <-kb queries after the first query")
  [Form | Tail] Prefix -> (anvil.program.split Tail [Form | Prefix])
    where (= 0 (occurrences <-kb Form))
  _ _ -> (error "expected top-level <-kb queries"))

\\ Keep the call to <-kb in a named function. Closed builds can then
\\ attribute computed predicate names to the prover, separate from any
\\ dynamic calls in a user-supplied theorem constructor.
(define anvil.program.query
  Form -> (let Code (shen.shen->kl Form)
            (if (and (= <-kb (hd Code)) (= 1 (occurrences <-kb Code)))
                (eval-kl [freeze (hd (tl Code))])
                (error "expected a single top-level <-kb query"))))

(define anvil.program.run
  [] -> done
  [Query | Rest] -> (do (output "~S~%" (<-kb (thaw Query))) (anvil.program.run Rest)))

\\ Closed images discard lambda forms. Record the replacement only
\\ when kernel dispatch itself creates it. A theorem constructor can
\\ inspect the property or install its own form before the first call.
(define anvil.program.remember
  F Form [F N _ | Entry] -> [F N Form | Entry]
  _ _ Other -> Other)

(define anvil.program.lookup
  F -> (fn F) where (<= (arity F) 9)
  F -> (let Current (trap-error (get F shen.lambda-form (value *property-vector*)) (/. E []))
         (if (= Current [])
             (let Form (fn F)
                  _ (set anvil.scan.entries
                       (map (anvil.program.remember F Form) (value anvil.scan.entries)))
               Form)
             Current)))

(define anvil.program.prepare
  -> (if (and (cons? (value anvil.scan.entries))
              (shen-jit.same? (value anvil.scan.original) (shen-jit.function thorn.running-F)))
         (eval-kl (subst anvil.program.lookup fn (ps thorn.running-F))) skip))

(define anvil.program.main
  -> (anvil.program.run (value anvil.program.queries)))

\\ running-F calls a database predicate by name. Identity and arity
\\ checks also use database names. The closed builder tracks computed
\\ names through arguments up to the caller supplying a compound goal.
(define anvil.program.dispatch
  \\ Tautologies can leave names without definitions in *predicates*.
  F -> [] where (trap-error (do (shen-jit.function F) false) (/. E true))
  F -> [[anvil.program.lookup F] [anvil.scan.current? F] [thorn.running-F F] [anvil.memo.eligible? F] [anvil.scan.eligible? F]
        [anvil.scan.form? F] [anvil.memo.query F] [<-kb F] [anvil.program.run F]])

(define anvil.program.readable?
  Path -> (trap-error (do (close (open Path in)) true) (/. E false)))

(define anvil.program.build
  Source Target Closed ->
    (let Parts (anvil.program.split (read-file Source) [])
         _ (shen.load-help false (hd Parts))
         _ (set anvil.program.queries (map (fn anvil.program.query) (tl Parts)))
      (cases (anvil.program.readable? Target) (error "setup created the output file")
             (not Closed) (shen-jit.save-executable Target anvil.program.main)
             (not (value anvil.memo.loaded)) (error "closed THORN programs require a database")
             true (do (anvil.program.prepare)
                      (shen-jit.save-closed Target anvil.program.main
                        [[] (mapcan (fn anvil.program.dispatch) (value thorn.*predicates*))]))))
    where (and (not (= Source Target)) (not (anvil.program.readable? Target))
               (not (value anvil.memo.loaded)) (not (value shen.*tc*)))
  _ _ _ -> (error "expected a fresh untyped prover and a new output file"))

(define anvil.compile
  Source Target -> (anvil.program.build Source Target false))

(define anvil.compile-closed
  Source Target -> (anvil.program.build Source Target true))
