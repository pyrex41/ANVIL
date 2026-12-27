\\ Verified Looping Bytecode / Pattern State-Machine Compiler (Slice III.3).
\\ Executes a stateful accumulator loop (steps N, opcode, stride, init)
\\ lowered via ANVIL -> Shen/0 to a zero-runtime native ARM64 loop.

(define vm-step
  Op Stride Acc ->
    (if (= Op 1)
        (+ Acc Stride)
        (if (= Op 2)
            (* Acc Stride)
            (- Acc Stride))))

(define vm-run
  N Op Stride Acc ->
    (if (<= N 0)
        Acc
        (vm-run (- N 1) Op Stride (vm-step Op Stride Acc))))
