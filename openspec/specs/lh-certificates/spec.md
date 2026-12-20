# lh-certificates Specification

## Purpose

Certificates: the creative part of a proof, given as data. A certificate is a value of LHL's own `LHL.Vcgen.Annots` (`LHL/Vcgen/Vcgen.lean:232`), one `ProcAnn` (`spec`, `invs`, `cuts`, `arity`; `LHL/Vcgen/Vcgen.lean:224`) per procedure, written in a Lean file and read by ELPI through reflection, plus λHoare's candidate-list extension tried by backtracking. It holds loop invariants and contracts, never an intermediate assertion: λHoare refuses every cut, because a cut is an assertion at a conditional join, which λHoare infers.

## Requirements

### Requirement: Certificates are LHL Annots values
`lh_wp`, `lh_hoare` (and M4's `lh_vcgen`, `lh_opsem`) SHALL accept `cert:=<ident>` naming a Lean constant of type `LHL.Vcgen.Annots`, unfold it with `lean.whnf` to a list of `(PName, ProcAnn)` pairs in ELPI, and take the first entry for a name, as `LHL.Vcgen.findAnn` does. A constant of any other type SHALL be refused before ELPI runs, naming the expected type.

#### Scenario: arrayMax certificate read
- **WHEN** `certs/arrayMax.lean` defines `arrayMax.cert : Annots := [(⟨"main"⟩, { spec := …, invs := [maxInv] })]` and `lh_wp cert:=arrayMax.cert` runs
- **THEN** ELPI receives one procedure `main` with one invariant and no cut

#### Scenario: Wrong type refused
- **WHEN** `cert:=arrayMaxSpec` (a `LHL.Spec`) is passed
- **THEN** the tactic fails with `lh_wp: cert arrayMaxSpec has type LHL.Spec, expected LHL.Vcgen.Annots`

### Requirement: Certificates hold no cuts
`lh_wp`, `lh_hoare`, `lh_vcgen` and `lh_opsem` SHALL refuse, before ELPI runs, a certificate in which any procedure's `cuts` has a `some` entry, with an error naming `<cert>.<proc>.cuts[k]` and the anchor `docs/proof-layer.md#cuts`. A `cuts` list of `none` entries, or the empty list, SHALL be accepted and ignored. `lh_vcgen` SHALL pass `[]` as the cuts of `LHL.Vcgen.ProgramProvable.intro` and of every `ProcAnn` in `A`.

#### Scenario: A cut is refused
- **WHEN** `lh_hoare cert:=clampProg.cert` runs with `clamp`'s entry carrying `cuts := [some c]`
- **THEN** the tactic fails with `lh_hoare: clampProg.cert.clamp.cuts[0] is a cut; λHoare certificates hold no intermediate assertion (docs/proof-layer.md#cuts)`, before any proof is built

#### Scenario: Empty cuts are accepted by VCGen
- **WHEN** `lh_vcgen cert:=arrayMax.cert` runs with `cuts := [none]` on `main`
- **THEN** the emitted term is `ProgramProvable.intro A invs [] procs main`, and the proof closes

### Requirement: Invariants are matched to loops in pre-order
For each procedure, the proof layer SHALL attach `invs` to the procedure body's `whileDo` loops in pre-order, as `LHL.Vcgen.annot` does for loops (`LHL/Vcgen/Vcgen.lean:169`). Unlike `annot`, which gives a missing invariant `True` and drops extra entries, a missing invariant or an unused entry SHALL be a structured error naming the procedure, the loop's marker (`while<k>`) and the entry index.

#### Scenario: searchFind has one loop
- **WHEN** the certificate for `searchProg` gives `find` one invariant
- **THEN** it is attached to the single `WHILE` of `searchFind` (`LHL/Examples/Programs.lean:223`)

#### Scenario: Extra invariant reported
- **WHEN** `arrayMax.cert` gives `main` two invariants
- **THEN** the tactic fails naming `arrayMax.cert.main.invs[1]` as unused, before any proof is built

### Requirement: Two-state invariants with the body's entry state
An invariant `inv : LHL.Vcgen.Inv` (`State → State → Prop`, `LHL/Vcgen/Vcgen.lean:72`) SHALL be applied to the entry state of the enclosing body: in `main`, the `σ₀` bound by `ProgramWp` or `MainHoare`; in a procedure, `calleeEntry i.1 proc i.2` of the `InitialState` `i` bound by `Valid`. The proof layer SHALL use `fun σ => inv σ₀ σ`, reduced as `Certificate content is inlined into proof terms` requires, as the `I` of `WpD.whileDo` and `HoareP.whileDo`.

#### Scenario: arrayMax invariant mentions the entry array
- **WHEN** `maxInv` reads `σ₀.glob.arrs "a"` (`LHL/Examples/Vcgen.lean:72`)
- **THEN** the emitted `I` is the body of `maxInv` applied to the `σ₀` of `ProgramWp` and the loop state `σ`, after delta- and beta-reduction, and the proof closes

### Requirement: Certificate content is inlined into proof terms
Terms emitted by `lh_wp`, `lh_hoare`, `lh_vcgen` and `lh_opsem` SHALL contain certificate content only after delta- and beta-reduction into the method's arm scope: no constant from a certificate file, from `LHL.Examples.*` other than the program and spec under test, or from `LHL.Vcgen.*` outside the vcgen arm. Content that does not reduce that far SHALL be refused before ELPI runs.

#### Scenario: maxInv is inlined
- **WHEN** `lh_wp cert:=arrayMax.cert` proves `arrayMax_wp_ok` with `invs := [maxInv]` (`LHL/Examples/Vcgen.lean:72`)
- **THEN** `maxInv` and `arrayMax.cert` are not among the constants of the theorem's value, and `#lh_arm_check wp arrayMax_wp_ok` prints `ok wp arrayMax_wp_ok`

#### Scenario: Irreducible certificate constant refused
- **WHEN** a certificate invariant calls an `opaque` Lean definition `secretInv`
- **THEN** the tactic fails with `lh_wp: certificate entry arrayMax.cert.main.invs[0] mentions secretInv, which does not reduce into the wp arm scope`

### Requirement: Invariants framed as in LHL's VCGen
The proof layer SHALL conjoin to every loop invariant the frame LHL's VCGen adds (`frameAfter`, `LHL/Vcgen/Vcgen.lean:412`): each slot of the body (all globals, parameters, locals) that the loop body does not write keeps its value from the loop's entry. The frame SHALL be emitted inline as equalities over `σ.loc`, `σ.glob.vars`, `σ.glob.arrs` and `σ.glob`, mentioning no `LHL.Vcgen` constant, so one certificate serves WP, Hoare and VCGen alike and the WP and Hoare proofs pass their arm check.

#### Scenario: VCGen invariant reused by Hoare
- **WHEN** `lh_hoare` runs on `arrayMax` with LHL's VCGen invariant `maxInv`, which omits `σ.glob = σ₀.glob`
- **THEN** the proof closes, because the frame supplies `σ.glob = σ₀.glob`
- **AND** `#lh_arm_check hoare arrayMax_hoare_ok` prints `ok`

### Requirement: Contracts from the certificate
The proof layer SHALL build the contract table as `LHL.specContracts prog.table specs` (`LHL/Logic/Tables.lean:76`), `specs` being the certificate's `(name, spec)` pairs other than `main`'s, validated per procedure through the method's `programProvable_of_specs`. An entry with `arity := false` SHALL be refused, since `specContracts` always adds the arity check.

#### Scenario: arity false refused
- **WHEN** `clampProg.cert` gives `clamp` the field `arity := false`
- **THEN** the tactic fails naming `clampProg.cert.clamp.arity` and `docs/proof-layer.md#contracts`

#### Scenario: factProg recursion by its own contract
- **WHEN** `factProg.cert` lists `fact` with `factSpec` (`LHL/Examples/Programs.lean:120`)
- **THEN** the recursive `CALL "fact"` inside `factProc` is proved against `factSpec` itself, and `LHL.WP.ProgramProvable factMainSpec factProg` closes

#### Scenario: Missing callee contract is named
- **WHEN** `clampProg.cert` has no entry for `clamp`, which `main` calls
- **THEN** the tactic fails with `lh_wp: no contract for procedure clamp, called in main at call<1>; add (⟨"clamp"⟩, …) to clampProg.cert (docs/proof-layer.md#contracts)`

#### Scenario: main's spec is not read
- **WHEN** `arrayMax.cert` gives `main` a `spec` different from `arrayMaxSpec`, and the goal is `LHL.WP.ProgramProvable arrayMaxSpec arrayMax`
- **THEN** the proof uses the goal's `arrayMaxSpec`, and the trace (`set_option trace.lh.proof true`) prints `main.spec ignored: the goal's spec is used`

### Requirement: Candidate lists tried by backtracking
`lh_wp` and `lh_hoare` SHALL accept `candidates:=<ident>` of type `List (PName × List LHL.Vcgen.ProcAnn)` and try combinations in list order. A candidate SHALL be rejected before Lean tries it when its invariant count does not match the loops, or when a concrete run of LHL's evaluation reaches a loop head where a decidable invariant is false. Survivors SHALL be tried in Lean, up to `maxCandidates` (default 64), and success SHALL report the indices chosen.

#### Scenario: Wrong candidate filtered by execution
- **WHEN** `arrayMax.candidates` lists `main` with `[i ≤ n ∧ m = 0, maxInv]`
- **THEN** the first is rejected before Lean tries it, by a run of LHL's own `evalExpr`/`evalBExpr` from an entry state of the filter's domain that reaches the loop head with `m ≠ 0` (`n = 1`, `a = [-2]`), and the trace names that state
- **AND** the tactic reports `main: candidate 2 of 2` and closes the goal

#### Scenario: No candidate works
- **WHEN** every candidate combination fails
- **THEN** the error lists each combination tried with its first failing rule and goal, the execution domain and fuel used by the filter, and states that the program was not shown incorrect

### Requirement: Certificates hold only invariants and contracts
For every theorem in `tests/WP.lean` and `tests/Hoare.lean`, the certificate SHALL contain only contracts and one invariant per loop, and no assertion for a `seq`, a leaf rule or a conditional join (so no `some` cut). `#lh_cert_audit <cert> <program>` SHALL print per procedure the loops, invariants, cuts, contract and inferred assertions, and `bench/run_m3.py` SHALL record these counts in `bench/results/M3.json`.

#### Scenario: Measured on the four M3 programs
- **WHEN** `python3 -I bench/run_m3.py` runs on `arrayMax`, `factProg`, `clampProg` and `searchProg` in both methods
- **THEN** `bench/results/M3.json` has, for each program and method, `intermediate_in_cert: 0`, `invariants == loops`, `cuts_given: 0` and `inferred` > 0
- **AND** the run fails if any `intermediate_in_cert` is not 0
