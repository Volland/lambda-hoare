## ADDED Requirements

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
