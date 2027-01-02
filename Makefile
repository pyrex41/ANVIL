PYTHON ?= python3
JIT_DIR ?= .deps/jit
KERNEL_DIR ?= .deps/kernel
THORN := $(KERNEL_DIR)/lib/thorn
STLIB := $(JIT_DIR)/shen-jit-stlib
DEPS_STAMP := $(if $(filter .deps/jit,$(JIT_DIR)),.deps/ready,)
BENCH := $(PYTHON) -B tests/bench/anvil_compile.py
ANVIL_TOOLS := tools/anvil-maude.shen tools/anvil-complete.shen tools/anvil-manifest.shen tools/anvil-futamura.shen tools/anvil-verify.shen tools/anvil-guards.shen tools/anvil-plan.shen tools/anvil-planner.shen tools/anvil-shen0.shen
# What `forge` proves its output with: the HOL library, a model of KLambda, and the prover.
PROOF_TOOLS := $(foreach f,hol-tactics hol-theory hol-inductive hol-datatype hol-data anvil-proof-model anvil-proof-answer anvil-proof-replace anvil-proof-run anvil-proof-lists anvil-proof,tools/$(f).shen)

.PHONY: all deps test test-cli test-anvil test-hol test-hol-datatype test-proofs test-run-proofs test-list-proofs test-long-proofs test-image test-properties bench clean
all: build/anvil

deps: .deps/ready
.deps/ready: tools/deps.sh
	sh tools/deps.sh
	touch $@

build/prover: $(DEPS_STAMP) tests/anvil-setup.shen tools/anvil-memo.shen tools/anvil-program.shen $(ANVIL_TOOLS) $(PROOF_TOOLS) tools/hol-kernel.shen tools/hol-egraph.shen tools/hol-numbers.shen tools/hol-smt.shen tools/cli.shen
	mkdir -p build
	cd "$(THORN)" && "$(abspath $(STLIB))" eval -m prop -m numbers -m egraph \
	  -l "$(abspath tests/anvil-setup.shen)" \
	  -l "planner.shen" \
	  -l "$(abspath tools/anvil-memo.shen)" -l "$(abspath tools/anvil-program.shen)" \
	  -l "$(abspath tools/anvil-maude.shen)" -l "$(abspath tools/anvil-complete.shen)" \
	  -l "$(abspath tools/anvil-manifest.shen)" \
	  -l "$(abspath tools/anvil-futamura.shen)" -l "$(abspath tools/anvil-verify.shen)" -l "$(abspath tools/anvil-guards.shen)" \
	  -l "$(abspath tools/anvil-plan.shen)" -l "$(abspath tools/anvil-planner.shen)" -l "$(abspath tools/hol-kernel.shen)" -l "$(abspath tools/hol-egraph.shen)" -l "$(abspath tools/hol-numbers.shen)" -l "$(abspath tools/hol-smt.shen)" -l "$(abspath tools/anvil-shen0.shen)" \
	  $(foreach f,$(PROOF_TOOLS),-l "$(abspath $(f))") \
	  -l "$(abspath tools/cli.shen)" -e '(anvil.memo.enable)' -e '(shen-jit.save-executable "$(abspath $@).tmp" [])' >/dev/null </dev/null
	mv "$@.tmp" "$@"

build/anvil: build/prover
	$< eval -e '(shen-jit.save-executable "$@.tmp" anvil.cli.main)' >/dev/null
	mv "$@.tmp" "$@"

build/shen-process.so: $(DEPS_STAMP)
	mkdir -p build
	sh "$(JIT_DIR)/lib/build-process.sh" $@

test: test-cli test-anvil test-proofs test-image test-properties
test-cli: build/anvil
	$(PYTHON) -B tests/cli.py

test-anvil: build/anvil
	$(PYTHON) -B tests/anvil.py
	$(PYTHON) -B tests/law_guards.py

test-hol: $(DEPS_STAMP) tools/hol-kernel.shen tools/hol-egraph.shen tools/hol-numbers.shen tools/hol-smt.shen tests/hol.shen
	"$(abspath $(STLIB))" eval -l "$(abspath tools/hol-kernel.shen)" -l "$(abspath tools/hol-egraph.shen)" -l "$(abspath tools/hol-numbers.shen)" -l "$(abspath tools/hol-smt.shen)" -l "$(abspath tests/hol.shen)"

HOL_LIBRARY := $(foreach f,kernel tactics theory inductive datatype data,-l "$(abspath tools/hol-$(f).shen)")

test-hol-datatype: $(DEPS_STAMP)
	"$(abspath $(STLIB))" eval $(HOL_LIBRARY) -l "$(abspath tests/hol-datatype.shen)" </dev/null
	"$(abspath $(STLIB))" eval $(HOL_LIBRARY) -l "$(abspath tests/hol-data.shen)" </dev/null
	"$(abspath $(STLIB))" eval $(HOL_LIBRARY) -l "$(abspath examples/hol-programs.shen)" </dev/null

test-proofs: test-run-proofs test-list-proofs test-long-proofs
test-run-proofs: build/prover
	$< eval -l examples/futamura.shen -l tests/proof-checks.shen -l tests/forge-proofs.shen </dev/null
test-list-proofs: build/prover
	$< eval -e '(anvil.reset-theory)' -e '(anvil.seed-list-laws)' -l tests/proof-checks.shen -l tests/list-law-proofs.shen </dev/null
test-long-proofs: build/prover
	$< eval -l tests/proof-checks.shen -l tests/long-proofs.shen </dev/null

test-image: build/prover
	$(BENCH) --rounds 1
	$(BENCH) --audit
	$(BENCH) --audit --cache
	$(PYTHON) -B tests/bench/anvil_differential.py --count 100 --jobs 2

test-properties: build/prover build/shen-process.so
	$(PYTHON) -B tests/bench/anvil_properties.py

bench: build/prover
	$(BENCH) --cpu --rounds 4

clean:
	rm -rf build
