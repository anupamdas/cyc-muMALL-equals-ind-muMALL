# Invoke from this directory. The isolated build works alongside a checkout
# containing .vo files produced by another Rocq release.
ROCQ ?= rocq
BUILD := _build
MODULES := Kernel Equations Focus Progress Edges Polynomial PolynomialEquations SideCycle SideProgress Compositional Enumeration Totality Orbit DDSRules PeriodWords PeriodicDDS RawSubformula SizeToDDS PeriodDecomposition PeriodRealization PeriodicCriterion Substitution MuFunctor FiniteFold FairSearch Omniscience OmniscienceTest OmniscienceThreads ClockBridge Converter PersistenceCompiler EquationTerms EquationEvidence DirectedExamples ProofBuild CompileEquations ProofBuildCorrect EquationSolverCorrect EquationBlockCorrect EquationPinCorrect ParityMonitor MarkedProfiles MaskSyntax MaskingSchedule ArenaReplay Transfer MaskingCompiler MaskingCorrect CutResource CutDischargeCorrect DirectedConversion SimulationAssembly CompilerExamples Audit Extract ExtractDirected
WITNESSES := WitnessEquations WitnessPin WitnessBlocks WitnessCopy WitnessFinite WitnessProfiles WitnessCoinduction WitnessPorts WitnessThreads WitnessPriority WitnessFull WitnessRaw WitnessTerminal WitnessReplay WitnessMasking WitnessLocal WitnessTags WitnessDecoration WitnessSimulation WitnessCharts WitnessCompareGraph WitnessCompareFinite WitnessDual WitnessArena WitnessRankRows WitnessRouting WitnessBucketCopy WitnessRoleRows WitnessPortInput WitnessPortFormula WitnessLocalRules WitnessUnfoldPort WitnessPersistenceCheck WitnessComparison WitnessTranslation WitnessLassoPath WitnessMonitor WitnessTrack WitnessCycleSign WitnessHistory WitnessMaskedThread WitnessBuchi WitnessThreadPath WitnessOwner WitnessTraceAcceptance WitnessSettling WitnessLiveRun WitnessCutFreeProgress WitnessCutLayout WitnessCutRules WitnessCutExpand WitnessCutStitch WitnessCutNoCuts WitnessCutClassification WitnessMacroProgress WitnessFragmentPaths WitnessFragmentStitch WitnessCutExchange WitnessCutShuffle WitnessCutContext WitnessCutLinks WitnessCutBinaryLinks WitnessCutPaths WitnessCutTrace WitnessFullSimulation WitnessExamples WitnessNative
MODULES := $(filter-out Audit Extract ExtractDirected,$(MODULES)) $(WITNESSES) Audit Extract ExtractDirected ExtractWitnesses
SOURCES := $(addsuffix .v,$(MODULES))

.PHONY: all check engine directed witnesses test clean
all: check engine
check: $(BUILD)/checked
$(BUILD)/checked: $(SOURCES) Makefile
	mkdir -p $(BUILD)/generated
	cp $(SOURCES) $(BUILD)/
	cd $(BUILD) && set -e && for m in $(MODULES); do $(ROCQ) compile -w -deprecated-from-Coq $$m.v; done
	cd $(BUILD) && rocqchk -silent $(filter-out Extract ExtractDirected ExtractWitnesses,$(MODULES))
	touch $@
engine: $(BUILD)/checked browser/bridge.ml
	mkdir -p extracted
	cp $(BUILD)/generated/engine.ml $(BUILD)/generated/engine.mli extracted/
	cp browser/bridge.ml $(BUILD)/generated/
	cd $(BUILD)/generated && ocamlfind ocamlc -package js_of_ocaml,yojson -linkpkg engine.mli engine.ml bridge.ml -o worker.byte
	cd $(BUILD)/generated && js_of_ocaml compile --disable genprim worker.byte -o ../../../web/engine.js
directed: $(BUILD)/checked examples/run_directed.ml
	mkdir -p extracted
	cp $(BUILD)/generated/directed.ml $(BUILD)/generated/directed.mli extracted/
	cp examples/run_directed.ml $(BUILD)/generated/
	cd $(BUILD)/generated && ocamlc -w -20 directed.mli directed.ml run_directed.ml -o run_directed
	ocamlrun $(BUILD)/generated/run_directed
witnesses: $(BUILD)/checked examples/run_witnesses.ml
	cp examples/run_witnesses.ml $(BUILD)/generated/
	cd $(BUILD)/generated && ocamlc -w -20 witnesses.mli witnesses.ml run_witnesses.ml -o run_witnesses
	ocamlrun $(BUILD)/generated/run_witnesses
test: all directed witnesses
	node --test tests/*.test.cjs
clean:
	rm -rf $(BUILD)
