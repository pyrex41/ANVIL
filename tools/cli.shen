(define anvil.cli.usage
  -> (output "Usage: anvil prove [--cache] FILE~%       anvil compile [--closed] [--cache] FILE -o EXECUTABLE~%       anvil solve FILE~%       anvil verify FILE~%       anvil forge [--closed] [--print-kl] FILE -e ENTRY -o EXECUTABLE [FN ...]~%"))

(define anvil.cli.compile
  ["--cache" | Args] Closed false -> (anvil.cli.compile Args Closed true)
  ["--closed" | Args] false Cache -> (anvil.cli.compile Args true Cache)
  [Source "-o" Target] Closed Cache ->
    (do (if Cache (anvil.memo.configure auto auto auto) skip)
        (anvil.program.build Source Target Closed))
    where (and (not (element? Source ["--cache" "--closed" "-o"]))
               (not (element? Target ["--cache" "--closed" "-o"])))
  _ _ _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.print-kl-list
  [] -> ok
  [F | Fs] -> (do (output "[ANVIL] KL ~A: ~S~%" F (trap-error (ps F) (/. E [])))
                  (anvil.print-kl-list Fs)))

(define anvil.cli.forge
  ["--closed" | Args] false PrintKL -> (anvil.cli.forge Args true PrintKL)
  ["--print-kl" | Args] Closed false -> (anvil.cli.forge Args Closed true)
  [Source "-e" Entry "-o" Target | Fns] Closed PrintKL ->
    (let EntrySym (intern Entry)
         FnSyms (map (fn intern) Fns)
      (anvil.build-verified-opts Source Target EntrySym FnSyms Closed PrintKL))
    where (and (not (element? Source ["--closed" "--print-kl" "-e" "-o"]))
               (not (element? Entry ["--closed" "--print-kl" "-e" "-o"]))
               (not (element? Target ["--closed" "--print-kl" "-e" "-o"])))
  _ _ _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.cli.run
  ["--help"] -> (anvil.cli.usage)
  ["prove" "--cache" File] -> (do (anvil.memo.configure auto auto auto) (load File))
  ["prove" File] -> (load File) where (not (= File "--cache"))
  ["compile" | Args] -> (anvil.cli.compile Args false false)
  ["solve" File] -> (do (anvil.maude.enable) (load File))
  ["verify" File] -> (do (anvil.reset-theory) (anvil.seed-list-laws) (set anvil.*verified-laws* []) (load File))
  ["forge" | Args] -> (anvil.cli.forge Args false false)
  _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.cli.main
  -> (anvil.cli.run (tl (value *argv*))))
