{
  description = "ANVIL — Algebraic Normalizer, Verifier, and Inlining Lowerer for Shen/THORN";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      supportedSystems = [ "aarch64-darwin" "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: nixpkgs.lib.genAttrs supportedSystems (system: f system);

      shenJitSources = {
        aarch64-darwin = {
          platform = "macos-arm64";
          sha256 = "56c33d304b8b105a43663a8c1a6b2df69178b974c78989ac2d2b84bf358f8b81";
        };
        x86_64-linux = {
          platform = "linux-x86_64";
          sha256 = "29ebcba011f394d48a5640593c1560c660963eb6d5d4c34b07f126dc2566040f";
        };
        aarch64-linux = {
          platform = "linux-arm64";
          sha256 = "3fb40c986b8457ca655ffe9083f91388006ec600a35ea1487c38f8ef984f106f";
        };
      };

      shenKernelMeta = {
        version = "43.9";
        url = "https://github.com/Shen-Language/shen-sources/releases/download/shen-43.9/ShenOSKernel-43.9.tar.gz";
        sha256 = "c1f15da146c3b32e901925eacfba957dc7a2ba9908e1a4cc258a4d9e7374f63d";
      };
    in
    {
      packages = forAllSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          jitMeta = shenJitSources.${system};

          shen-jit-tarball = pkgs.fetchurl {
            url = "https://github.com/tizoc/shen-jit/releases/download/v0.21/shen-jit-0.21-${jitMeta.platform}.tar.gz";
            inherit (jitMeta) sha256;
          };

          shen-kernel-tarball = pkgs.fetchurl {
            inherit (shenKernelMeta) url sha256;
          };

          shen-jit = pkgs.stdenvNoCC.mkDerivation {
            pname = "shen-jit";
            version = "0.21";
            src = shen-jit-tarball;
            dontBuild = true;
            dontStrip = true;
            dontPatchELF = true;
            dontFixup = true;
            installPhase = ''
              mkdir -p "$out"
              cp -a . "$out/"
            '';
          };

          shen-kernel = pkgs.stdenvNoCC.mkDerivation {
            pname = "shen-os-kernel";
            version = shenKernelMeta.version;
            src = shen-kernel-tarball;
            dontBuild = true;
            dontFixup = true;
            installPhase = ''
              mkdir -p "$out"
              cp -a . "$out/"
            '';
          };

          anvil = pkgs.stdenv.mkDerivation {
            pname = "anvil";
            version = "0.3.0";
            src = pkgs.lib.cleanSourceWith {
              src = self;
              filter = path: type:
                let base = baseNameOf (toString path); in
                !(builtins.elem base [ ".deps" "build" ".git" ".jj" "prf.txt" "__pycache__" "result" ]);
            };

            nativeBuildInputs = [ pkgs.gnumake ];

            # Shen/JIT executables carry an appended heap image payload; never strip or rewrite ELF/Mach-O headers.
            dontStrip = true;
            dontPatchELF = true;
            dontFixup = true;

            buildPhase = ''
              runHook preBuild
              make JIT_DIR="${shen-jit}" KERNEL_DIR="${shen-kernel}" build/anvil build/prover
              runHook postBuild
            '';

            installPhase = ''
              runHook preInstall
              mkdir -p "$out/bin" "$out/libexec/anvil" "$out/share/licenses/anvil"
              cp build/anvil "$out/bin/anvil"
              cp build/prover "$out/libexec/anvil/prover"
              cp LICENSE "$out/share/licenses/anvil/LICENSE"
              cp "${shen-jit}"/LICENSE*.txt "$out/share/licenses/anvil/"
              cp "${shen-kernel}/lib/thorn/License.txt" "$out/share/licenses/anvil/LICENSE-thorn.txt"
              runHook postInstall
            '';

            meta = with pkgs.lib; {
              description = "Algebraic Normalizer, Verifier, and Inlining Lowerer for Shen/THORN";
              homepage = "https://github.com/pyrex41/ANVIL";
              license = licenses.bsd3;
              platforms = supportedSystems;
              mainProgram = "anvil";
            };
          };
        in
        {
          inherit anvil shen-jit shen-kernel;
          default = anvil;
        });

      apps = forAllSystems (system: {
        default = {
          type = "app";
          program = "${self.packages.${system}.anvil}/bin/anvil";
        };
        anvil = {
          type = "app";
          program = "${self.packages.${system}.anvil}/bin/anvil";
        };
      });

      devShells = forAllSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          shen-jit = self.packages.${system}.shen-jit;
          shen-kernel = self.packages.${system}.shen-kernel;
        in
        {
          default = pkgs.mkShell {
            packages = [
              pkgs.gnumake
              pkgs.python3
              pkgs.curl
              pkgs.gnutar
              pkgs.coreutils
            ];

            JIT_DIR = "${shen-jit}";
            KERNEL_DIR = "${shen-kernel}";
            ANVIL_JIT = "${shen-jit}";
            ANVIL_KERNEL = "${shen-kernel}";

            shellHook = ''
              mkdir -p .deps
              if [ -L .deps/jit ] || [ ! -e .deps/jit ]; then
                ln -sfn "$ANVIL_JIT" .deps/jit
              fi
              if [ -L .deps/kernel ] || [ ! -e .deps/kernel ]; then
                ln -sfn "$ANVIL_KERNEL" .deps/kernel
              fi
              touch .deps/ready
            '';
          };
        });

      checks = forAllSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          anvilPkg = self.packages.${system}.anvil;
          shen-jit = self.packages.${system}.shen-jit;
          shen-kernel = self.packages.${system}.shen-kernel;

          mkTestCheck = name: cmd:
            pkgs.stdenvNoCC.mkDerivation {
              inherit name;
              src = pkgs.lib.cleanSourceWith {
                src = self;
                filter = path: type:
                  let base = baseNameOf (toString path); in
                  !(builtins.elem base [ ".deps" "build" ".git" ".jj" "prf.txt" "__pycache__" "result" ]);
              };
              nativeBuildInputs = [ pkgs.python3 ];
              dontBuild = true;
              installPhase = ''
                mkdir -p build .deps
                cp "${anvilPkg}/bin/anvil" build/anvil
                cp "${anvilPkg}/libexec/anvil/prover" build/prover
                ln -s "${shen-jit}" .deps/jit
                ln -s "${shen-kernel}" .deps/kernel
                ${cmd}
                touch "$out"
              '';
            };
        in
        {
          build = anvilPkg;
          test-anvil = mkTestCheck "anvil-test-anvil" "python3 -B tests/anvil.py";
          test-cli = mkTestCheck "anvil-test-cli" "python3 -B tests/cli.py";
          test-differential-smoke = mkTestCheck "anvil-test-differential-smoke"
            "python3 -B tests/bench/anvil_differential.py --count 10 --jobs 1";
        });
    };
}
