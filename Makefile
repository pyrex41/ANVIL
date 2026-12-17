PYTHON ?= python3
THORN := .deps/kernel/lib/thorn
STLIB := .deps/jit/shen-jit-stlib
BENCH := $(PYTHON) -B tests/bench/thorn_compile.py

.PHONY: all deps test test-cli test-image test-properties bench clean
all: build/shen-thorn

deps: .deps/ready
.deps/ready: tools/deps.sh
	sh tools/deps.sh
	touch $@

build/prover: .deps/ready tests/thorn-setup.shen tools/thorn-memo.shen tools/thorn-program.shen tools/cli.shen
	mkdir -p build
	cd "$(THORN)" && "$(abspath $(STLIB))" eval -l "$(abspath tests/thorn-setup.shen)" \
	  -l "$(abspath tools/thorn-memo.shen)" -l "$(abspath tools/thorn-program.shen)" \
	  -l "$(abspath tools/cli.shen)" -e '(thorn.memo.enable)' -e '(shen-jit.save-executable "$(abspath $@).tmp" [])' >/dev/null
	mv "$@.tmp" "$@"

build/shen-thorn: build/prover
	$< eval -e '(shen-jit.save-executable "$@.tmp" thorn.cli.main)' >/dev/null
	mv "$@.tmp" "$@"

build/shen-process.so: .deps/ready
	mkdir -p build
	sh .deps/jit/lib/build-process.sh $@

test: test-cli test-image test-properties
test-cli: build/shen-thorn
	$(PYTHON) -B tests/cli.py

test-image: build/prover
	$(BENCH) --rounds 1
	$(BENCH) --audit
	$(BENCH) --audit --cache
	$(PYTHON) -B tests/bench/thorn_differential.py --count 100 --jobs 2

test-properties: build/prover build/shen-process.so
	$(PYTHON) -B tests/bench/thorn_properties.py

bench: build/prover
	$(BENCH) --cpu --rounds 4

clean:
	rm -rf build
