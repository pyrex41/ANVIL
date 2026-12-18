\\ Verified list reversal + dead-branch elimination via ANVIL.
\\ Run: anvil forge --closed --print-kl examples/packet.shen -e app-main -o packet-app handle-frame

(anvil.declare [assoc append])

(defverified rev
  [] -> []
  [X | Xs] -> (append (rev Xs) [X]))

(anvil.fuzz-law rev-append-fuzz [[xs [list int]] [ys [list int]]]
  [[rev [append xs ys]] = [append [rev ys] [rev xs]]] 1 50)

(anvil.verify-law rev-append
  [all xs [all ys [[rev [append xs ys]] = [append [rev ys] [rev xs]]]]] [])

(anvil.verify-law rev-involutive
  [all xs [[rev [rev xs]] = xs]] [])

(define handle-frame
  Frame -> (let Checked (rev (rev Frame))
             (if (= Checked Frame)
                 (hd Checked)
                 (error "frame corrupted"))))

(define app-main
  -> (output "~S~%" (handle-frame [42 99])))
