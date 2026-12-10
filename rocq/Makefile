# Invoke from this directory. The isolated build works alongside a checkout
# containing .vo files produced by another Rocq release.
ROCQ ?= rocq
BUILD := _build
MODULES := Kernel Equations Focus Progress Edges Polynomial PolynomialEquations SideCycle SideProgress Compositional Enumeration Totality Orbit DDSRules PeriodWords PeriodicDDS RawSubformula SizeToDDS PeriodDecomposition PeriodRealization PeriodicCriterion Substitution MuFunctor FiniteFold FairSearch Omniscience OmniscienceTest OmniscienceThreads ClockBridge Converter Audit Extract
SOURCES := $(addsuffix .v,$(MODULES))

.PHONY: all check engine test clean
all: check engine
check: $(BUILD)/checked
$(BUILD)/checked: $(SOURCES) Makefile
	mkdir -p $(BUILD)/generated
	cp $(SOURCES) $(BUILD)/
	cd $(BUILD) && set -e && for m in $(MODULES); do $(ROCQ) compile -w -deprecated-from-Coq $$m.v; done
	cd $(BUILD) && rocqchk -silent $(filter-out Extract,$(MODULES))
	touch $@
engine: $(BUILD)/checked browser/bridge.ml
	mkdir -p extracted
	cp $(BUILD)/generated/engine.ml $(BUILD)/generated/engine.mli extracted/
	cp browser/bridge.ml $(BUILD)/generated/
	cd $(BUILD)/generated && ocamlfind ocamlc -package js_of_ocaml,yojson -linkpkg engine.mli engine.ml bridge.ml -o worker.byte
	cd $(BUILD)/generated && js_of_ocaml compile --disable genprim worker.byte -o ../../../web/engine.js
test: all
	node --test tests/*.test.cjs
clean:
	rm -rf $(BUILD)
