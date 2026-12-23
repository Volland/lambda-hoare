# lh-vcgen Specification

## Purpose

The `lh_vcgen` tactic: proofs of LHL's VCGen task statement `LHL.Vcgen.ProgramProvable S P` (`LHL/Vcgen/Vcgen.lean:610`) whose verification conditions are computed by ELPI clauses mirroring `LHL.Vcgen.vcj` and checked against it by definitional equality, from the same certificates as `lh_wp` and `lh_hoare`.

## Requirements

### Requirement: lh_vcgen proves LHL.Vcgen.ProgramProvable
`theorem x_ok : LHL.Vcgen.ProgramProvable S P := by lh_vcgen cert:=x.cert` SHALL close the goal with `LHL.Vcgen.ProgramProvable.intro A invs cuts procs main`, where `A` is the certificate without `main`'s entry, `invs` are `main`'s, the cuts are `[]` (λHoare certificates hold no cut, see `lh-certificates`), and `procs : ProcsVC P A`, `main : MainVC P A S invs cuts` are built in ELPI. Statements SHALL mention only `LHL.*` and the program and spec under test.

#### Scenario: The four programs in VCGen
- **WHEN** `lh_vcgen` proves `LHL.Vcgen.ProgramProvable` for `arrayMax`/`arrayMaxSpec`, `factProg`/`factMainSpec`, `clampProg`/`clampMainSpec` and `searchProg`/`searchSpec`
- **THEN** all four elaborate with no error and no `sorry`

#### Scenario: VCGen theorems are axiom-clean and in the vcgen arm
- **WHEN** `#print axioms` and `#lh_arm_check vcgen` run on the four `_vcgen_ok` theorems
- **THEN** the axioms are among `propext`, `Classical.choice`, `Quot.sound`, and the arm check prints `ok`, so no `LHL.BigStep`, `LHL.Safe` or `LHL.ExactContracts` constant is reached

### Requirement: VC clauses mirror vcj
`elpi/lh_vcgen.elpi` SHALL have one clause per defining equation of `LHL.Vcgen.vcj` (16, `LHL/Vcgen/Vcgen.lean:516`) and of `LHL.Vcgen.rel` (15, `:455`), each headed `% vcj.<case> — Vcgen/Vcgen.lean:L<n>`, and one per equation of `annotAux` (`:142`). `python3 scripts/check-mirror.py --vcgen` SHALL fail on a missing, duplicated or mis-numbered equation.

#### Scenario: VCGen coverage passes
- **WHEN** `python3 scripts/check-mirror.py --vcgen` runs
- **THEN** it reports `vcj 16/16, rel 15/15, annotAux 15/15` and exits 0

### Requirement: ELPI conditions agree with vcj by definitional equality
Before building any proof, `lh_vcgen` SHALL compute in ELPI the conditions of every certificate procedure and of `main`, keeping LHL's markers (`At`, `Lbl`, `Hyp`, `Join`, `Rest`, `InProc`), and check each by Lean's definitional equality (`isDefEq`, on the elaborated conditions) against the body of `LHL.Vcgen.ProcVC` or `LHL.Vcgen.MainVC` under the same binders. A mismatch SHALL stop the tactic with the first differing marker path.

#### Scenario: arrayMax conditions agree
- **WHEN** `lh_vcgen cert:=arrayMax.cert` runs on `arrayMax` with `maxInv` (`LHL/Examples/Vcgen.lean:72`)
- **THEN** the defeq check succeeds and is timed in `bench/results/M4.json`

#### Scenario: LHL's vcj wins on disagreement
- **WHEN** an ELPI `vcj` clause differs from LHL's equation (for example it drops the `wframe` hypothesis of `vcj.whileDo`, injected in the test by `set_option lh.vcgen.inject "drop-wframe"`)
- **THEN** `lh_vcgen` fails with `vc mismatch at main/while1/wframe` before building a proof, the clause is fixed to match `LHL/Vcgen/Vcgen.lean:568`, and a regression test is added to `tests/Vcgen.lean`

### Requirement: VC goals carry LHL's marker names
The proof skeleton SHALL split the conditions in ELPI and return each leaf as a residual goal tagged `<proc>.<kind><k>.<label>` from LHL's markers, as `vc_split` names them (`LHL/Vcgen/VcgenHelpers.lean:1596`), with hypotheses named `inv1`, `guard1`, `wframe1`, `callpost1`, `cond2`. Residual goals SHALL be closed by LHL's `vc_gen` and `vc_intros`, then `first | vc_arith | omega | simp_all`, then the `using` tactic.

#### Scenario: arrayMax goal names
- **WHEN** `lh_vcgen` stops before discharge on `arrayMax` (`set_option lh.discharge false`)
- **THEN** the goals include `main.while1.entry`, `main.while1.inductive` and `main.post`, matching the tags `vc_split` gives on `arrayMax_vc` (`LHL/Examples/Vcgen.lean:77`)

### Requirement: One certificate for every method
`lh_vcgen` SHALL accept, unchanged, the certificates M3 uses for `lh_wp` and `lh_hoare`; invariants are given unframed, since `vcj` adds the frame itself.

#### Scenario: arrayMax certificate shared
- **WHEN** `certs/arrayMax.lean` proves `arrayMax_wp_ok`, `arrayMax_hoare_ok` and `arrayMax_vcgen_ok`
- **THEN** no theorem uses a second certificate, and `#lh_cert_audit arrayMax.cert arrayMax` reports one invariant and no intermediate assertion

### Requirement: Structured VCGen errors
A residual goal no tactic closes SHALL fail `lh_vcgen` with the proof layer's error format: the `vcj` case and line, the marker path, the certificate entry, the goal, the tactics tried and `docs/vcgen.md`.

#### Scenario: Invariant not inductive
- **WHEN** `arrayMax.cert` gives `main` an invariant that is true at the loop's entry but not inductive (`maxInv` and `σ.loc "m" = a[0]`; dropping `σ.loc "m" ∈ a` leaves an inductive invariant, too weak only for the exit)
- **THEN** the error names `vcj.whileDo — Vcgen/Vcgen.lean:L568`, `main.while1.inductive` and `arrayMax.cert.main.invs[0]`
