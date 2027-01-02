(define anvil.cli.usage
  -> (output "Usage: anvil prove [--cache] FILE~%       anvil compile [--closed] [--cache] FILE -o EXECUTABLE~%       anvil solve [--cache] FILE~%       anvil verify [--manifest FILE] [--profile] [--hol-check] FILE | --check-manifest FILE~%       anvil forge [--closed] [--print-kl] [--profile] [--manifest FILE] [--buri-bundle DIR] [--legacy-json] [--hol-check] [--emit-shen0 OUT.shen0] [--no-proofs | --require-proofs] [--proof-seconds N] [--assume-laws] FILE -e ENTRY -o EXECUTABLE [FN ...]~%"))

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
  ["--profile" | Args] Closed PrintKL ->
    (do (set anvil.*profile-mode* true) (anvil.cli.forge Args Closed PrintKL))
  ["--manifest" Path | Args] Closed PrintKL ->
    (do (set anvil.*manifest-path* Path) (anvil.cli.forge Args Closed PrintKL))
  ["--buri-bundle" Dir | Args] Closed PrintKL ->
    (do (set anvil.*buri-bundle-dir* Dir) (anvil.cli.forge Args Closed PrintKL))
  ["--legacy-json" | Args] Closed PrintKL ->
    (do (set anvil.*legacy-json* true) (anvil.cli.forge Args Closed PrintKL))
  ["--hol-check" | Args] Closed PrintKL ->
    (do (set anvil.*hol-check* true) (anvil.cli.forge Args Closed PrintKL))
  ["--no-proofs" | Args] Closed PrintKL ->
    (do (set anvil.*proofs* skip) (anvil.cli.forge Args Closed PrintKL))
  ["--require-proofs" | Args] Closed PrintKL ->
    (do (set anvil.*proofs* require) (anvil.cli.forge Args Closed PrintKL))
  ["--proof-seconds" N | Args] Closed PrintKL ->
    (let Seconds (trap-error (hd (read-from-string N)) (/. E none))
      (if (and (number? Seconds) (> Seconds 0))
          (do (set anvil.*proof-seconds* Seconds) (anvil.cli.forge Args Closed PrintKL))
          (do (anvil.cli.usage) (shen-jit.exit 2))))
  ["--assume-laws" | Args] Closed PrintKL ->
    (do (set anvil.*law-mode* assume) (anvil.cli.forge Args Closed PrintKL))
  ["--emit-shen0" OutPath | Args] Closed PrintKL ->
    (do (set anvil.*emit-shen0-path* OutPath) (anvil.cli.forge Args Closed PrintKL))
  [Source "-e" Entry "-o" Target | Fns] Closed PrintKL ->
    (let EntrySym (intern Entry)
         FnSyms (map (fn intern) Fns)
      (anvil.build-verified-opts Source Target EntrySym FnSyms Closed PrintKL))
    where (and (not (element? Source ["--closed" "--print-kl" "--profile" "--manifest" "--buri-bundle" "--legacy-json" "--hol-check" "--emit-shen0" "--no-proofs" "--require-proofs" "--proof-seconds" "--assume-laws" "-e" "-o"]))
               (not (element? Entry ["--closed" "--print-kl" "--profile" "--manifest" "--buri-bundle" "--legacy-json" "--hol-check" "--emit-shen0" "--no-proofs" "--require-proofs" "--proof-seconds" "--assume-laws" "-e" "-o"]))
               (not (element? Target ["--closed" "--print-kl" "--profile" "--manifest" "--buri-bundle" "--legacy-json" "--hol-check" "--emit-shen0" "--no-proofs" "--require-proofs" "--proof-seconds" "--assume-laws" "-e" "-o"])))
  _ _ _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.cli.verify
  ["--check-manifest" Path] -> (anvil.check-manifest Path)
  ["--profile" | Args] -> (do (set anvil.*profile-mode* true) (anvil.cli.verify Args))
  ["--hol-check" | Args] -> (do (set anvil.*hol-check* true) (anvil.cli.verify Args))
  ["--manifest" Path | Args] -> (do (set anvil.*manifest-path* Path) (anvil.cli.verify Args))
  [File] ->
    (let T0 (get-time run)
         _ (anvil.reset-theory)
         _ (anvil.seed-list-laws)
         _ (anvil.manifest.reset)
         _ (set anvil.*verified-laws* [])
         _ (set anvil.*verified-fns* [])
         _ (set anvil.*defverified-eqs* [])
         _ (set anvil.*datatypes* (anvil.default-datatypes))
         _ (load File)
         T1 (get-time run)
         LoadMs (anvil.elapsed-ms T0 T1)
         _ (anvil.manifest.record-phase "load" LoadMs)
         _ (anvil.manifest.record-phase "total" LoadMs)
         _ (if (value anvil.*profile-mode*)
               (output "[ANVIL] Profile (ms): load=~S total=~S~%" LoadMs LoadMs)
               ok)
         _ (if (value anvil.*hol-check*) (anvil.hol-check-bundle) ok)
      (anvil.write-manifest (value anvil.*manifest-path*) "verify" File "" "" false))
    where (not (element? File ["--profile" "--manifest"]))
  _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.cli.run
  ["--help"] -> (anvil.cli.usage)
  ["prove" "--cache" File] -> (do (anvil.memo.configure auto auto auto) (load File))
  ["prove" File] -> (load File) where (not (= File "--cache"))
  ["compile" | Args] -> (anvil.cli.compile Args false false)
  ["solve" "--cache" File] -> (do (anvil.memo.configure auto auto auto) (anvil.maude.enable) (load File))
  ["solve" File] -> (do (anvil.maude.enable) (load File)) where (not (= File "--cache"))
  ["verify" | Args] -> (anvil.cli.verify Args)
  ["lower-shen0" InKl OutS0 Platform | Fns] ->
    (anvil.s0.lower-kl-file InKl OutS0 Platform (map (fn intern) Fns))
  ["forge" | Args] -> (anvil.cli.forge Args false false)
  _ -> (do (anvil.cli.usage) (shen-jit.exit 2)))

(define anvil.cli.main
  -> (anvil.cli.run (tl (value *argv*))))
