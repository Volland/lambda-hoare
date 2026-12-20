# lh-wp Specification

## Purpose

The `lh_wp` tactic: proofs of LHL's weakest-precondition task statement `LHL.WP.ProgramProvable S P` (`LHL/WP/WP.lean:201`) built in ELPI as `LHL.WP.WpD` derivations (`LHL/WP/WP.lean:83`) from a certificate of invariants and contracts, with `WpD.seq`'s intermediate assertion `M` solved by unification.

## Requirements

### Requirement: lh_wp proves LHL.WP.ProgramProvable
`theorem x_ok : LHL.WP.ProgramProvable S P := by lh_wp cert:=x.cert` SHALL close the goal when the certificate suffices, with a term `LHL.WP.programProvable_of_specs h hmain` (`LHL/WP/WPHelpers.lean:1167`) where `h` proves `LHL.WP.ProcWp` per certificate procedure and `hmain` proves `LHL.WP.ProgramWp`, both by `WpD` terms built in ELPI. Statements SHALL mention only `LHL.*` and the program and spec under test.

#### Scenario: arrayMax
- **WHEN** `theorem arrayMax_wp_ok : LHL.WP.ProgramProvable arrayMaxSpec arrayMax := by lh_wp cert:=arrayMax.cert` is checked
- **THEN** it elaborates with no error and no `sorry`

#### Scenario: factProg through a recursive contract
- **WHEN** `lh_wp cert:=factProg.cert` proves `LHL.WP.ProgramProvable factMainSpec factProg`
- **THEN** `fact`'s body, which calls `fact`, is derived under `specContracts factProg.table [("fact", factSpec)]`

#### Scenario: clampProg and searchProg
- **WHEN** `lh_wp` proves `LHL.WP.ProgramProvable clampMainSpec clampProg` and `LHL.WP.ProgramProvable searchSpec searchProg`
- **THEN** both close, `searchProg` with `find`'s contract `findSpec` and one invariant for its loop

#### Scenario: WP theorems are axiom-clean and in the wp arm
- **WHEN** `#print axioms` and `#lh_arm_check wp` run on the four `_wp_ok` theorems
- **THEN** the axioms are among `propext`, `Classical.choice`, `Quot.sound`, and the arm check prints `ok` for each

### Requirement: WP sequence assertion by unification
For `WpD.seq` (`LHL/WP/WP.lean:127`) the clause SHALL build the second premise `∀ τ, M τ → WpD F Γ c₂ Q τ` first, under `pi τ\` with `M τ` assumed, and solve `M` by pattern unification with the conjunction of the obligations on `τ` that `c₂`'s derivation leaves; it SHALL then build the first premise against `onOk M Q`. `c₂`'s derivation SHALL appear once in the term however many exits `c₁` has.

#### Scenario: Linear term size on a chain of conditionals
- **WHEN** `lh_wp` proves `LHL.WP.ProgramProvable safetySpec (chain n)` (`LHL/Examples/Vcgen.lean:262`) with no cuts, for `n` from 3 to 7
- **THEN** `bench/results/M3.json` records, per `n`, the inferred assertions and the `WpD` rule applications of the proof term, which grow linearly in `n` (`c₂`'s derivation is built once per `seq`)
- **AND** it records the residual goals and the full term size, which grow as `2^(n+1)`: one goal per path through the conditionals, as LHL's own `vc_intros` paths do without cuts (`LHL/Examples/Vcgen.lean:247`)

### Requirement: WP guards split in Lean
For an `ite` or loop guard whose value is not fixed by reduction on the symbolic state, the clause SHALL emit `LHL.WP.WpD.ite_cases` (`LHL/WP/WPHelpers.lean:462`) with both branches built in ELPI under the hypothesis `evalBExpr b σ = .ok true` or `.ok false`, and the definedness premise as a residual goal; when the guard reduces to a literal it SHALL emit `WpD.ite_true` or `WpD.ite_false` directly.

#### Scenario: clamp's nested conditionals
- **WHEN** `lh_wp` derives `clampProc`'s body (`LHL/Examples/Programs.lean:131`)
- **THEN** the term contains two `WpD.ite_cases` and three `WpD.retv` leaves

### Requirement: WP loops from certificate invariants
For `WpD.whileDo` (`LHL/WP/WP.lean:142`) the clause SHALL use the certificate's framed invariant as `I`, build the body premise under `pi τ\` with `I τ` and the true guard assumed, and return the entry, definedness and exit premises as residual goals when they do not close by reduction.

#### Scenario: arrayMax loop goals
- **WHEN** `lh_wp` derives `arrayMax`'s loop
- **THEN** the residual goals are the entry, guard definedness, the body's array-bounds obligation and the exit, closed by `omega` and, for the exit's `∀ v ∈ a, v ≤ m` and `m ∈ a`, by the theorem's `using` tactic, as the `lh.proof` trace reports

### Requirement: WP calls by contract
For `WpD.call` and `WpD.lcall` (`LHL/WP/WP.lean:151`, `:159`) the clause SHALL take the callee's contract from the table built from the certificate, leave `(Γ p).pre (σ.glob, vs)` as a residual goal, and build the continuation under `pi e\` with the postcondition assumed; `F p = some proc` and `evalArgs args σ = .ok vs` SHALL close by `rfl`.

#### Scenario: clamp call in main
- **WHEN** `lh_wp` derives `"t" ::= CALL "clamp" [G "g", 0, 255]` in `clampProg`
- **THEN** the call is derived by `LHL.WP.WpD.lcall_returning` with `clampSpec`, and its residual goal (the precondition with arity) is closed by the fixed residual list
