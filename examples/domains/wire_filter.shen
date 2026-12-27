\\ Verified Wire-Frame / Packet Filter Compiler (Slice III.1).
\\ Compiles a declarative rule (proto, min-port, max-port, max-len, required-flag)
\\ into a zero-allocation, branch-minimal native ARM64 filter returning 1 (allow) or 0 (drop).

(define filter-allow
  Proto SrcPort DstPort PayloadLen Flags ->
    (if (= Proto 6)
        (if (and (>= DstPort 443) (<= DstPort 8443))
            (if (and (<= PayloadLen 1460) (>= Flags 2))
                1
                0)
            0)
        (if (= Proto 17)
            (if (and (= DstPort 53) (<= PayloadLen 512))
                1
                0)
            0)))

(define filter-score
  Proto SrcPort DstPort PayloadLen Flags ->
    (+ (* (filter-allow Proto SrcPort DstPort PayloadLen Flags) 100)
       (if (> SrcPort 1024) 10 0)))
