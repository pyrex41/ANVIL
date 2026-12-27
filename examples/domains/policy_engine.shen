\\ Verified Declarative Policy & Pricing Rule Engine (Slice III.2).
\\ Tiered pricing / rebate / risk-scoring rule engine lowered to straight-line
\\ checked 64-bit integer arithmetic via ANVIL -> Shen/0 -> native ARM64 .dylib.

(define tier-price
  Units BasePrice ->
    (if (>= Units 1000)
        (* Units (- BasePrice 3))
        (if (>= Units 100)
            (* Units (- BasePrice 1))
            (* Units BasePrice))))

(define net-invoice
  Units BasePrice Rebate RiskPct ->
    (let Gross (tier-price Units BasePrice)
         Discounted (- Gross Rebate)
         RiskFee (shen-jit.quotient (* Discounted RiskPct) 100)
      (if (< Discounted 0) 0 (+ Discounted RiskFee))))
