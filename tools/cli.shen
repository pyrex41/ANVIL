(define thorn.cli.usage
  -> (output "Usage: shen-thorn prove [--cache] FILE~%       shen-thorn compile [--closed] [--cache] FILE -o EXECUTABLE~%"))

(define thorn.cli.compile
  ["--cache" | Args] Closed false -> (thorn.cli.compile Args Closed true)
  ["--closed" | Args] false Cache -> (thorn.cli.compile Args true Cache)
  [Source "-o" Target] Closed Cache ->
    (do (if Cache (thorn.memo.configure auto auto auto) skip)
        (thorn.program.build Source Target Closed))
    where (and (not (element? Source ["--cache" "--closed" "-o"]))
               (not (element? Target ["--cache" "--closed" "-o"])))
  _ _ _ -> (do (thorn.cli.usage) (shen-jit.exit 2)))

(define thorn.cli.run
  ["--help"] -> (thorn.cli.usage)
  ["prove" "--cache" File] -> (do (thorn.memo.configure auto auto auto) (load File))
  ["prove" File] -> (load File) where (not (= File "--cache"))
  ["compile" | Args] -> (thorn.cli.compile Args false false)
  _ -> (do (thorn.cli.usage) (shen-jit.exit 2)))

(define thorn.cli.main
  -> (thorn.cli.run (tl (value *argv*))))
