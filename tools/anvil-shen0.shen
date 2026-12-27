\\ Verified KLambda -> Shen/0 c-export lowerer (Slice II.2).
\\
\\ Lowers first-order/scalar residual.kl defuns (1..6 i64 parameters,
\\ checked +, -, *, shen-jit.quotient, shen-jit.remainder, comparisons,
\\ if/cond/and/or/not, let, helper calls, and self-tail-recursive loops)
\\ into statically typed .shen0 with (c-export "<c_name>" <wrapper>).
\\
\\ Cleanly rejects higher-order, heap-allocating, or unsupported forms with
\\ an explicit diagnostic pointing to `--shared` (save-library.shen).

(set anvil.*emit-shen0-path* "")

(define anvil.s0.char-ident?
  C -> (let N (string->n C)
         (or (and (>= N 97) (<= N 122))
             (and (>= N 65) (<= N 90))
             (and (>= N 48) (<= N 57))
             (= C "_"))))

(define anvil.s0.sanitize-chars
  [] -> ""
  [C | Rest] ->
    (let Out (if (anvil.s0.char-ident? C) C "_")
      (cn Out (anvil.s0.sanitize-chars Rest))))

(define anvil.s0.sanitize-id
  Sym ->
    (let S (str Sym)
         Clean (anvil.s0.sanitize-chars (explode S))
      (if (= Clean "") "fn"
          (let First (string->n (hd (explode Clean)))
            (if (and (>= First 48) (<= First 57))
                (cn "fn_" Clean)
                Clean)))))

(define anvil.s0.var-name
  Sym ->
    (let Clean (anvil.s0.sanitize-id Sym)
         First (hd (explode Clean))
         N (string->n First)
      (if (and (>= N 65) (<= N 90))
          Clean
          (cn "V_" Clean))))

(define anvil.s0.fn-name
  Sym -> (cn "anvil_fn_" (anvil.s0.sanitize-id Sym)))

(define anvil.s0.export-wrapper-name
  Sym -> (cn "anvil_exp_" (anvil.s0.sanitize-id Sym)))

(define anvil.s0.c-name
  Sym -> (anvil.s0.sanitize-id Sym))

(define anvil.s0.join
  [] _ -> ""
  [X] _ -> X
  [X | Rest] Sep -> (cn X (cn Sep (anvil.s0.join Rest Sep))))

(define anvil.s0.i64-sig
  0 -> "{--> i64}"
  N -> (let Args (anvil.s0.repeat N "i64")
         (cn "{" (cn (anvil.s0.join Args " --> ") " --> i64}"))))

(define anvil.s0.usize-sig
  N -> (let Args (anvil.s0.repeat N "usize")
         (cn "{" (cn (anvil.s0.join Args " --> ") " --> usize}"))))

(define anvil.s0.repeat
  0 _ -> []
  N X -> [X | (anvil.s0.repeat (- N 1) X)])

(define anvil.s0.int-lit?
  X -> (integer? X))

(define anvil.s0.reject
  Reason Form ->
    (error "[ANVIL] --emit-shen0: ~A in ~S (use --shared / save-library.shen for heap-allocating or higher-order code)"
           Reason Form))

\\ Check if an expression has type boolean (comparison, boolean literal, and/or/not)
(define anvil.s0.bool-expr?
  true -> true
  false -> true
  [= _ _] -> true
  [< _ _] -> true
  [> _ _] -> true
  [<= _ _] -> true
  [>= _ _] -> true
  [and _ _] -> true
  [or _ _] -> true
  [not _] -> true
  [cond | _] -> false
  [if _ _ _] -> false
  _ -> false)

\\ Emit a boolean expression in Shen/0 syntax
(define anvil.s0.emit-bool
  true _ _ -> "true"
  false _ _ -> "false"
  [= A B] Env Fns -> (cn "(= " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [< A B] Env Fns -> (cn "(< " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [> A B] Env Fns -> (cn "(> " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [<= A B] Env Fns -> (cn "(<= " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [>= A B] Env Fns -> (cn "(>= " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [and A B] Env Fns -> (cn "(and " (cn (anvil.s0.emit-bool A Env Fns) (cn " " (cn (anvil.s0.emit-bool B Env Fns) ")"))))
  [or A B] Env Fns -> (cn "(or " (cn (anvil.s0.emit-bool A Env Fns) (cn " " (cn (anvil.s0.emit-bool B Env Fns) ")"))))
  [not A] Env Fns -> (cn "(not " (cn (anvil.s0.emit-bool A Env Fns) ")"))
  [if P T E] Env Fns ->
    (cn "(if " (cn (anvil.s0.emit-bool P Env Fns)
               (cn " " (cn (anvil.s0.emit-bool T Env Fns)
                       (cn " " (cn (anvil.s0.emit-bool E Env Fns) ")"))))))
  Expr _ _ -> (anvil.s0.reject "expected boolean condition" Expr))

\\ Emit a cond clause list returning i64
(define anvil.s0.emit-cond-i64
  [] _ _ -> (anvil.s0.reject "cond without fallback branch" [])
  [[true Body]] Env Fns -> (anvil.s0.emit-i64 Body Env Fns)
  [[true Body] | _] Env Fns -> (anvil.s0.emit-i64 Body Env Fns)
  [[Test Body] | Rest] Env Fns ->
    (cn "(if " (cn (anvil.s0.emit-bool Test Env Fns)
               (cn " " (cn (anvil.s0.emit-i64 Body Env Fns)
                       (cn " " (cn (anvil.s0.emit-cond-i64 Rest Env Fns) ")")))))))

\\ Lookup a variable in Env: list of [Sym Shen0Name]
(define anvil.s0.lookup-var
  Sym [] -> ""
  Sym [[Sym Name] | _] -> Name
  Sym [_ | Rest] -> (anvil.s0.lookup-var Sym Rest))

\\ Lookup a function arity in Fns: list of [Sym Arity]
(define anvil.s0.lookup-fn
  Sym [] -> -1
  Sym [[Sym A] | _] -> A
  Sym [_ | Rest] -> (anvil.s0.lookup-fn Sym Rest))

\\ Emit an i64 expression in Shen/0 syntax
(define anvil.s0.emit-i64
  true _ _ -> "1"
  false _ _ -> "0"
  N _ _ -> (str N) where (and (integer? N) (>= N 0))
  N _ _ -> (str N) where (and (integer? N) (< N 0))
  Sym Env _ ->
    (let Hit (anvil.s0.lookup-var Sym Env)
      (if (= Hit "")
          (anvil.s0.reject "unbound symbol or unsupported value" Sym)
          Hit))
    where (symbol? Sym)
  [+ A B] Env Fns -> (cn "(+ " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [- A B] Env Fns -> (cn "(- " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [* A B] Env Fns -> (cn "(* " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [shen-jit.quotient A B] Env Fns ->
    (cn "(i64.checked-quot " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [shen-jit.remainder A B] Env Fns ->
    (cn "(i64.checked-rem " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [quotient A B] Env Fns ->
    (cn "(i64.checked-quot " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [remainder A B] Env Fns ->
    (cn "(i64.checked-rem " (cn (anvil.s0.emit-i64 A Env Fns) (cn " " (cn (anvil.s0.emit-i64 B Env Fns) ")"))))
  [let X Val Body] Env Fns ->
    (let VName (anvil.s0.var-name X)
         ValS (anvil.s0.emit-i64 Val Env Fns)
         BodyS (anvil.s0.emit-i64 Body [[X VName] | Env] Fns)
      (cn "(let " (cn VName (cn " " (cn ValS (cn " " (cn BodyS ")")))))))
  [if P T E] Env Fns ->
    (cn "(if " (cn (anvil.s0.emit-bool P Env Fns)
               (cn " " (cn (anvil.s0.emit-i64 T Env Fns)
                       (cn " " (cn (anvil.s0.emit-i64 E Env Fns) ")"))))))
  [cond | Clauses] Env Fns -> (anvil.s0.emit-cond-i64 Clauses Env Fns)
  [= A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [= A B] Env Fns) " 1 0)"))
  [< A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [< A B] Env Fns) " 1 0)"))
  [> A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [> A B] Env Fns) " 1 0)"))
  [<= A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [<= A B] Env Fns) " 1 0)"))
  [>= A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [>= A B] Env Fns) " 1 0)"))
  [and A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [and A B] Env Fns) " 1 0)"))
  [or A B] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [or A B] Env Fns) " 1 0)"))
  [not A] Env Fns -> (cn "(if " (cn (anvil.s0.emit-bool [not A] Env Fns) " 1 0)"))
  [cons | _] _ _ -> (anvil.s0.reject "heap allocation (cons)" [cons])
  [lambda | _] _ _ -> (anvil.s0.reject "higher-order lambda" [lambda])
  [freeze | _] _ _ -> (anvil.s0.reject "higher-order freeze" [freeze])
  [F | Args] Env Fns ->
    (let Arity (anvil.s0.lookup-fn F Fns)
      (if (< Arity 0)
          (anvil.s0.reject "unsupported call or primitive" [F | Args])
          (if (not (= (length Args) Arity))
              (anvil.s0.reject "arity mismatch in call" [F | Args])
              (let ArgStrs (map (/. A (anvil.s0.emit-i64 A Env Fns)) Args)
                   Target (anvil.s0.fn-name F)
                (if (empty? ArgStrs)
                    (cn "(" (cn Target ")"))
                    (cn "(" (cn Target (cn " " (cn (anvil.s0.join ArgStrs " ") ")")))))))))
    where (symbol? F)
  Expr _ _ -> (anvil.s0.reject "unsupported expression" Expr))

\\ Collect [Sym Arity] for all defuns
(define anvil.s0.collect-fns
  [] -> []
  [[defun Name Params _] | Rest] -> [[Name (length Params)] | (anvil.s0.collect-fns Rest)]
  [Form | _] -> (anvil.s0.reject "non-defun top-level form" Form))

\\ Emit a single i64 helper defun
(define anvil.s0.emit-def
  [defun Name Params Body] Fns ->
    (let _ (if (and (>= (length Params) 1) (<= (length Params) 6))
               ok
               (anvil.s0.reject "exported function requires 1..6 parameters" Name))
         S0Name (anvil.s0.fn-name Name)
         Env (map (/. P [P (anvil.s0.var-name P)]) Params)
         ParamNames (map (/. P (hd (tl P))) Env)
         Sig (anvil.s0.i64-sig (length Params))
         BodyS (anvil.s0.emit-i64 Body Env Fns)
         NL (anvil.nl)
      (cn "(define " (cn S0Name (cn " " (cn Sig (cn NL
        (cn "  " (cn (anvil.s0.join ParamNames " ") (cn " -> " (cn BodyS (cn ")" NL))))))))))))

\\ Emit C-ABI wrapper (usize -> ... -> usize) + (c-export "c_name" wrapper)
(define anvil.s0.emit-export
  [defun Name Params _] ->
    (let Arity (length Params)
         CName (anvil.s0.c-name Name)
         ExpName (anvil.s0.export-wrapper-name Name)
         FnName (anvil.s0.fn-name Name)
         UParams (anvil.s0.make-uparams 0 Arity)
         Converted (map (/. U (cn "(i64.bits-usize " (cn U ")"))) UParams)
         Call (cn "(" (cn FnName (cn " " (cn (anvil.s0.join Converted " ") ")"))))
         NL (anvil.nl)
      (cn "(define " (cn ExpName (cn " " (cn (anvil.s0.usize-sig Arity) (cn NL
        (cn "  " (cn (anvil.s0.join UParams " ")
          (cn " -> (usize.bits-i64 " (cn Call (cn "))" (cn NL
            (cn "(c-export " (cn (anvil.kl->sexp CName) (cn " " (cn ExpName (cn ")" NL))))))))))))))))))

(define anvil.s0.make-uparams
  _ 0 -> []
  I N -> [(cn "P" (str I)) | (anvil.s0.make-uparams (+ I 1) (- N 1))])

\\ Emit a complete .shen0 source file from a list of KLambda defuns.
\\ ExportNames restricts which defuns receive (c-export ...); if empty, exports all.
(define anvil.s0.emit-program
  Defs ExportNames ->
    (let NL (anvil.nl)
         Fns (anvil.s0.collect-fns Defs)
         ToExport (if (empty? ExportNames)
                      Defs
                      (anvil.s0.filter-exports Defs ExportNames))
         _ (if (empty? ToExport)
               (anvil.s0.reject "no exportable first-order defuns found" ExportNames)
               ok)
         Header (cn "(macos)" NL)
         DefBlocks (map (/. D (anvil.s0.emit-def D Fns)) Defs)
         ExpBlocks (map (fn anvil.s0.emit-export) ToExport)
      (cn Header
          (cn NL
              (cn (anvil.s0.join ExpBlocks NL)
                  (cn NL (anvil.s0.join DefBlocks NL)))))))

(define anvil.s0.emit-program-for-target
  Platform Defs ExportNames ->
    (let NL (anvil.nl)
         Fns (anvil.s0.collect-fns Defs)
         ToExport (if (empty? ExportNames)
                      Defs
                      (anvil.s0.filter-exports Defs ExportNames))
         _ (if (empty? ToExport)
               (anvil.s0.reject "no exportable first-order defuns found" ExportNames)
               ok)
         Header (cn "(" (cn Platform (cn ")" NL)))
         DefBlocks (map (/. D (anvil.s0.emit-def D Fns)) Defs)
         ExpBlocks (map (fn anvil.s0.emit-export) ToExport)
      (cn Header
          (cn NL
              (cn (anvil.s0.join ExpBlocks NL)
                  (cn NL (anvil.s0.join DefBlocks NL)))))))

(define anvil.s0.filter-exports
  [] _ -> []
  [[defun Name Params Body] | Rest] ExportNames ->
    (let Tail (anvil.s0.filter-exports Rest ExportNames)
      (if (element? Name ExportNames)
          [[defun Name Params Body] | Tail]
          Tail)))

(define anvil.s0.write-file
  OutPath Platform Defs ExportNames ->
    (let Text (anvil.s0.emit-program-for-target Platform Defs ExportNames)
      (do (write-to-file OutPath Text)
          (output "[ANVIL] Wrote Shen/0 source ~A~%" OutPath)
          ok)))

(define anvil.s0.lower-kl-file
  InPath OutPath Platform ExportNames ->
    (let Forms (read-file InPath)
      (anvil.s0.write-file OutPath Platform Forms ExportNames)))
