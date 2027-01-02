\\ tools/hol-data.shen
\\ Options, lists and strings, defined with hol-datatype.shen.
\\
\\ A string is a list of bits, eight for each byte. In terms, write a string as
\\ in Shen: [= x "abc"]. Strings are printed the same way.

(define hol.init-data
  -> (let _ (hol.init-theory)
       (if (element? string (hol.defined-types)) ok (hol.define-data))))

(define hol.define-data
  -> (do (hol.datatype ['a] [[opt [none] [some 'a]]])
         (hol.datatype ['a] [[list [nil] [cons 'a [list 'a]]]])
         (hol.datatype [] [[string [string.end] [string.0 string] [string.1 string]]])
         (hol.define append.eqs
           [[= [append nil ys] ys]
            [= [append [cons x xs] ys] [cons x [append xs ys]]]])
         (hol.define len.eqs
           [[= [len nil] 0]
            [= [len [cons x xs]] [suc [len xs]]]])
         (hol.define mem.eqs
           [[= [mem x nil] false]
            [= [mem x [cons y ys]] [or [= x y] [mem x ys]]]])
         (hol.define all.eqs
           [[= [all p nil] true]
            [= [all p [cons x xs]] [and [p x] [all p xs]]]])
         (hol.define map.eqs
           [[= [map f nil] nil]
            [= [map f [cons x xs]] [cons [f x] [map f xs]]]])
         (hol.define or-else.eqs
           [[= [or-else none y] y]
            [= [or-else [some x] y] [some x]]])
         \\ look finds the first value listed for a key.
         (hol.define look.eqs
           [[= [look nil k] none]
            [= [look [cons x xs] k] [if [= k [fst x]] [some [snd x]] [look xs k]]]])
         (hol.theorem append-nil [! xs [= [append xs nil] xs]] [(fn hol.induct) (hol.auto [])])
         (hol.theorem append-assoc
           [! xs ys zs [= [append [append xs ys] zs] [append xs [append ys zs]]]]
           [(fn hol.induct) (hol.auto [])])
         (hol.theorem look-append
           [! xs ys k [= [look [append xs ys] k] [or-else [look xs k] [look ys k]]]]
           [(fn hol.induct) (hol.auto [])])
         (hol.simp-always [(hol.thm append-nil)])
         ok))

\\ --- String constants ---

(define hol.string-tm
  S -> (hol.string-tm-h S (hol.const-at string.end [])))

(define hol.string-tm-h
  "" End -> End
  (@s C S) End -> (hol.byte-tm 8 (string->n C) (hol.string-tm-h S End)))

\\ The lowest bit comes first.
(define hol.byte-tm
  0 _ Rest -> Rest
  K N Rest -> (let Half (hol.half N)
                [app [const (if (= N (* 2 Half)) string.0 string.1) [fun string string]]
                     (hol.byte-tm (- K 1) Half Rest)]))

(define hol.half
  N -> (hol.half-h N 0 128))

(define hol.half-h
  N Acc 0 -> Acc
  N Acc B -> (if (>= N (* 2 B))
                 (hol.half-h (- N (* 2 B)) (+ Acc B) (hol.next-bit B))
                 (hol.half-h N Acc (hol.next-bit B))))

(define hol.next-bit
  128 -> 64  64 -> 32  32 -> 16  16 -> 8  8 -> 4  4 -> 2  2 -> 1  1 -> 0)

\\ The Shen string a term stands for, or the symbol fail.
(define hol.string-of
  [const string.end _] -> ""
  Tm -> (hol.string-of-h Tm 1 0))

(define hol.string-of-h
  Tm 256 N -> (let Rest (hol.string-of Tm)
                (if (= Rest fail) fail (@s (n->string N) Rest)))
  [app [const string.0 _] Tm] B N -> (hol.string-of-h Tm (* 2 B) N)
  [app [const string.1 _] Tm] B N -> (hol.string-of-h Tm (* 2 B) (+ N B))
  _ _ _ -> fail)
