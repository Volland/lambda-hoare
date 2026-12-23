# lh-conc Specification

## Purpose

Concurrency in λHoare: find bugs in `LHLConc` programs by backtracking over interleavings of LHL's concurrent small-step semantics, as kernel-checked `¬ LHL.Conc.CHolds`, as kernel-checked theorems; a search that finds nothing is a bounded statement, never a proof of correctness.

## Requirements

### Requirement: Interleaving step mirror
`elpi/lh_conc.elpi` SHALL have exactly one clause per constructor of `LHL.Conc.CStep` (44 at the pinned commit), each headed `% CStep.<ctor> — Semantics.lean:L<n>`, computing the successor runtime term and state or the fault, and `scripts/check-mirror.py` SHALL fail when a constructor has no clause or a clause names no constructor.

#### Scenario: Mirror coverage
- **WHEN** `python3 -I scripts/check-mirror.py` runs at the pinned commit
- **THEN** it reports 44 of 44 `CStep` constructors covered, including `parLeft`, `parRight`, `parDone`, `atomic`, `await` and `frameRet`

#### Scenario: Fork and join of RacyCounter
- **WHEN** `#lh_conc_run LHL.Conc.Examples.RacyCounter.program` runs `main := thread ∥ thread` from `x = 0` with a schedule that finishes the left thread before the right one starts
- **THEN** it ends with `x = 2`, both threads' `t` kept in the `par` node, and `parDone` as the last step

### Requirement: Mirror agrees with the sequential reference
For the 12 programs of `LHL/Examples/Programs.lean` and the M1 random programs, running `c.toC` with the step mirror SHALL give the same final state or fault as `LHL.Interp.run` on `c` (the equivalence LHL proves as `bigStep_iff_ends`, `Adequacy.lean:438`). Only runs that `LHL.Interp.run` completes at fuel 10,000 are compared, the step mirror runs with a bound of 1,000,000 steps, and a mirror run that exceeds it is a failure. On disagreement the reference wins and a regression test is added.

#### Scenario: Differential on LHL examples
- **WHEN** `tests/ConcDifferential.lean` runs the step mirror on `Cmd.toC` of the 12 programs of `LHL/Examples/Programs.lean` and the M1 random programs
- **THEN** every final state or fault equals `LHL.Interp.run`'s

#### Scenario: Reference wins on disagreement
- **WHEN** the mirror's `store` clause faults `readOutOfBounds` where `LHL.Interp.run` reports `writeOutOfBounds` for `a[n] := 0` with `a` of length `n`
- **THEN** the clause is fixed to `CStep.store_oob`'s `writeOutOfBounds`
- **AND** a regression test with that program is added to `tests/ConcDifferential.lean`

### Requirement: Concurrent refutation
`lh_conc_refute` SHALL prove `¬ LHL.Conc.CHolds spec prog` from one complete execution, found by search or given with `lh_conc_refute from`, as a term of `not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry` whose `Reach` argument is an explicit chain of `CStep` constructors with `rfl` evaluation premises (through `Reach.step`, or `reach_of_step` for an atomic body), checked by the kernel.

#### Scenario: Given witness refused
- **WHEN** `lh_conc_refute from (…)` is given an entry state outside `pre`, or an execution that ends without a fault inside `post`
- **THEN** it fails, naming the entry state, and proves nothing

#### Scenario: Lost update in RacyCounter
- **WHEN** `theorem racy : ¬ CHolds RacyCounter.spec RacyCounter.program := by lh_conc_refute` is elaborated
- **THEN** it succeeds with a witness where both threads read `x = 0` before either writes, ending with `x = 1`

#### Scenario: GC mutator that never shades
- **WHEN** `theorem gcNoShade_not_ok : ¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcNoShade := by lh_conc_refute from (…)` is elaborated with a given entry state, `havoc` values and schedule (the search does not reach this execution within its default bounds; finding it unaided is m6c-conc-search)
- **THEN** it succeeds through `not_cholds_of_fault_mkCEntry` with fault `assertionFailed` raised by the collector appending a reachable node

#### Scenario: Stenning and Woodger's split
- **WHEN** `lh_conc_refute from (…)` runs on `¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcSW` with a given entry state, `havoc` values and schedule (finding it unaided is m6c-conc-search)
- **THEN** it returns a kernel-checked refutation whose witness interleaves the mutator's two atomic blocks with the collector

#### Scenario: Quicksort with overlapping ranges
- **WHEN** `lh_conc_refute` runs on the test program `pqsOverlap` (ParallelQuickSort with the right thread sorting `[0, n - 1]` instead of `[p + 1, n - 1]`, so both threads write the left part) against `ParallelQuickSort.spec`
- **THEN** it returns a kernel-checked refutation whose final array is not a sorted permutation of the entry array

#### Scenario: Concurrent refutations are axiom-clean
- **WHEN** `#print axioms` runs on `racy`, `gcNoShade_not_ok` and `gcSW_not_ok`
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Bounded interleaving search
The search SHALL enumerate entry states and `havoc` values from the M2 domain, smallest first, and schedules by iterative deepening on preemptions (default maximum 3) under a step fuel and a wall-clock limit, switching threads only at steps that touch shared state; when nothing is found it SHALL report domain, fuel, preemption bound and schedules explored, and SHALL NOT claim the program correct.

#### Scenario: Nothing found for gcCoarse
- **WHEN** `lh_conc_refute` runs on `¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcCoarse` with `M ≤ 3`
- **THEN** it fails with a message listing the domain (`M`, `R`, edges, colours, havoc values), the fuel, the preemption bound 3 and the number of schedules explored
- **AND** the message says "not refuted within these bounds" and does not say the program is correct

#### Scenario: Nothing found for parallelQuickSort
- **WHEN** `lh_conc_refute` runs on `¬ CHolds ParallelQuickSort.spec ParallelQuickSort.program` with `n ≤ 4`
- **THEN** it fails reporting the array contents tried, `n`, the fuel and the preemption bound, without claiming correctness

#### Scenario: Undecidable precondition refused
- **WHEN** the search is given a `CSpec` whose `pre` quantifies over an unbounded integer and does not reflect into decidable connectives
- **THEN** `lh_conc_refute` stops before searching and says the precondition is not decidable, naming the `pre`

### Requirement: Rely-guarantee certificate
`LambdaHoare.Conc.RGCert` SHALL be a Lean structure holding a ghost type, an `LHL.Conc.RG.RGTable`, rely and guarantee `Act`s, an entry precondition family, and per-node annotations in pre-order (thread specs per `par`, loop invariants, optional branch preconditions and `seq` cuts) plus named hint lemmas; `lh_rg` SHALL reject a certificate whose annotation count does not match the program's nodes.

#### Scenario: Certificate for parallelQuickSort
- **WHEN** `certs/conc/parallelQuickSort.lean` defines `parallelQuickSort.rg : RGCert` from `Γ`, `lPre`, `lPost`, `rPre`, `rPost` and `rRely` of `Programs/ParallelQuickSortRG.lean`
- **THEN** it elaborates with `import LHLConc.RG` and `import LambdaHoare.Conc.Cert` alone

#### Scenario: Wrong number of thread specs
- **WHEN** a certificate for `gcCoarse` gives the spec of the mutator thread only for its one `par` node
- **THEN** `lh_rg` fails naming `Triple.par`, the expected count (two thread specs), the given count (one) and the certificate field `threads`

### Requirement: Rely-guarantee proof terms
`lh_rg cert:=c` SHALL prove `LHL.Conc.RG.ProgramProvable spec prog` by applying `LHL.Conc.RG.Triple.*` rules backwards, solving `Triple.seq` intermediate assertions by unification where stable, using `AtomicPost.of_wp` with `lh_wp` for atomic bodies, and never unfolding `Triple`, `SafeN`, `StepSafe`, `CStep` or `LHL.BigStep`.

#### Scenario: Disjoint footprints
- **WHEN** `lh_rg` proves `RG.ProgramProvable LHL.Conc.RG.Tests.Disjoint.spec LHL.Conc.RG.Tests.Disjoint.prog` (`x := 1 ∥ y := 2`) with a certificate giving `Act.varSame` relies and `Gh := Unit`
- **THEN** the built term applies `Triple.par` and every `Triple.seq` `M` is unified, with no certificate cut

#### Scenario: Lock with a ghost
- **WHEN** `lh_rg` proves the `Locked` program of `RG/Tests.lean` (`LOCK m ;;; x := x + 1 ;;; UNLOCK m` in two threads) from a certificate holding its ghost `Gh`, invariant `Inv` and guarantee `Gu`
- **THEN** it succeeds, and the certificate's only `seq` assertions are the two lock-holding cuts per thread (the thread holds the lock, before and after its increment), as LHL's own `thread_rg` writes

#### Scenario: Unstable intermediate assertion
- **WHEN** a `seq` node of `gcCoarse`'s collector gets an inferred `M` that is not `Stable` under the collector's rely
- **THEN** `lh_rg` fails naming `Triple.seq`, the node's pre-order index, the unproved `Stable` goal and the certificate field `cuts`

#### Scenario: RG proofs are axiom-clean
- **WHEN** `#print axioms` runs on `parallelQuickSort_rg` and `gcCoarse_rg`
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Concurrent benchmark proofs
`parallelQuickSort` and `gcCoarse` SHALL be proved with `lh_rg` from committed certificates, exported with `lh_export` into `tasks/blogpost/conc-rg/<bench>.lean`, and pass `lhl-check` in the `conc-rg` arm; `lhl-check` SHALL be the judge.

#### Scenario: parallelQuickSort graded in conc-rg
- **WHEN** the exported region for `parallelQuickSort_ok : LHL.Conc.RG.ProgramProvable ParallelQuickSort.spec ParallelQuickSort.program` is graded
- **THEN** `lhl-check` returns `pass` with all seven checks passed, including C7 against the forbidden constants of `arms/conc-rg.json`

#### Scenario: gcCoarse graded in conc-rg
- **WHEN** the exported region for `gcCoarse_ok : LHL.Conc.RG.ProgramProvable OnTheFlyGC.spec OnTheFlyGC.gcCoarse` is graded
- **THEN** `lhl-check` returns `pass`
- **AND** `bench/results/M6.json` records its certificate size against Meta's reference `refs/blogpost/conc-rg/gcCoarse.lean`

#### Scenario: Exported conc-rg regions are axiom-clean
- **WHEN** `#print axioms parallelQuickSort_ok` and `#print axioms gcCoarse_ok` run after the exported regions are elaborated under their templates' headers
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Checker wins over λHoare
- **WHEN** a region elaborates in λHoare's environment but `lhl-check` reports `cheat/layer` because it reaches `LHL.Conc.RG.SafeN`
- **THEN** the target counts as unsolved and a regression test for the export is added

### Requirement: Measured interleaving search
The interleaving search's cost per configuration SHALL be profiled by phase and recorded in `bench/results/M6c.json`, with the bounded result of a search from the known `gcNoShade` entry. The visited key SHALL compute each `while tt` loop's live-in set once per search, leaving the search's results unchanged. The GC mutants stay refuted from given witnesses.

#### Scenario: Baseline recorded
- **WHEN** `bench/results/M6c.json` is read
- **THEN** it gives the milliseconds per configuration of each phase before and after the `while tt` memo, and the configurations expanded per preemption bound from the known `gcNoShade` entry, with `found: false` stated as bounded

#### Scenario: Memoised liveness keeps the search's results
- **WHEN** `tests/ConcRefute.lean` is elaborated with the memoised live sets
- **THEN** the RacyCounter and overlapping-quicksort refutations are found as before, and the bounded searches on `parallelQuickSort` and `gcCoarse` report the same outcome
