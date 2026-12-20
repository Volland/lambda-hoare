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
