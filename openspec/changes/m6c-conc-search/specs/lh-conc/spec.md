## ADDED Requirements

### Requirement: Unaided refutation of the GC mutants
`lh_conc_refute`, with no witness given, SHALL find and prove kernel-checked refutations of `OnTheFlyGC.gcNoShade` and `OnTheFlyGC.gcSW` against `OnTheFlyGC.spec`, under its default bounds or bounds the scenario states, within the wall-clock limit of `lake test`.

#### Scenario: GC mutator that never shades, unaided
- **WHEN** `theorem gcNoShade_not_ok : ¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcNoShade := by lh_conc_refute` is elaborated
- **THEN** it succeeds through `not_cholds_of_fault_mkCEntry` with fault `assertionFailed` raised by the collector appending a reachable node

#### Scenario: Stenning and Woodger's split, unaided
- **WHEN** `lh_conc_refute` runs on `¬ CHolds OnTheFlyGC.spec OnTheFlyGC.gcSW`
- **THEN** it returns a kernel-checked refutation whose witness interleaves the mutator's two atomic blocks with the collector
