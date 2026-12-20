# lh-hoare Specification

## Purpose

The `lh_hoare` tactic: proofs of LHL's Hoare task statement `LHL.Hoare.ProgramProvable S P` (`LHL/Hoare/Hoare.lean:157`) built in ELPI as `LHL.Hoare.HoareP` derivations (`LHL/Hoare/Hoare.lean:79`), where every intermediate assertion (`HoareP.seq`'s `R`, the precondition of every leaf rule) is inferred by unification, so the certificate holds only invariants and contracts.

## Requirements

### Requirement: lh_hoare proves LHL.Hoare.ProgramProvable
`theorem x_ok : LHL.Hoare.ProgramProvable S P := by lh_hoare cert:=x.cert` SHALL close the goal when the certificate suffices, with a term `LHL.Hoare.programProvable_of_specs h hmain` (`LHL/Hoare/HoareHelpers.lean:1768`) whose body derivations are `HoareP` terms built in ELPI, each brought to the entry precondition `fun σ => σ = σ₀` by `LHL.Hoare.strengthen`. Statements SHALL mention only `LHL.*` and the program and spec under test.

#### Scenario: The four M3 programs
- **WHEN** `lh_hoare` proves `LHL.Hoare.ProgramProvable` for `arrayMax`/`arrayMaxSpec`, `factProg`/`factMainSpec`, `clampProg`/`clampMainSpec` and `searchProg`/`searchSpec`
- **THEN** all four elaborate with no error and no `sorry`, from the same certificates as `lh_wp`

#### Scenario: Hoare theorems are axiom-clean and in the hoare arm
- **WHEN** `#print axioms` and `#lh_arm_check hoare` run on the four `_hoare_ok` theorems
- **THEN** the axioms are among `propext`, `Classical.choice`, `Quot.sound`, and the arm check prints `ok` for each

### Requirement: Hoare intermediate assertions by unification
For `HoareP.seq` (`LHL/Hoare/Hoare.lean:124`) the clause SHALL derive `c₂` first with its precondition a fresh variable `R : term -> term`, then derive `c₁` against `SeqPost R Q`. For every leaf rule (`skip`, `lassign`, `gassign`, `store`, `havocL`, `havocG`, `assert`, `assume`, `ret`, `retv`, `call`, `lcall`) the clause SHALL solve its precondition `P` by `pi s\ P s = <the rule's premise body at s>` and prove the premise with `fun σ h => h`.

#### Scenario: Leaf precondition of an assignment
- **WHEN** `lh_hoare` derives `"i" ::= V "i" + 1` in `arrayMax`'s loop body
- **THEN** it is derived by `LHL.Hoare.lassign_bw` (`Hoare/HoareHelpers.lean:1567`), whose precondition `fun σ => ∃ v, evalExpr (V "i" + 1) σ = .ok v ∧ R (.ok (σ.updLocal "i" v))` Lean infers from the rule with `R` the inferred assertion after it; `arrayMax_hoare_ok` holds four such derivations

#### Scenario: Nothing is asked of the certificate between commands
- **WHEN** `#lh_cert_audit factProg.cert factProg` runs after `factProg_hoare_ok`
- **THEN** it reports one contract (`fact`), zero invariants, and every `HoareP.seq` assertion as inferred

### Requirement: Hoare conditionals by weakest precondition
For `HoareP.ite` the clause SHALL derive both branches with inferred preconditions `P₁`, `P₂` and emit `LHL.Hoare.ite_bw` (`LHL/Hoare/HoareHelpers.lean:1697`), whose precondition `∃ bv, evalBExpr b σ = .ok bv ∧ (bv = true → P₁ σ) ∧ (bv = false → P₂ σ)` becomes the conditional's inferred `P`.

#### Scenario: searchProg's final conditional
- **WHEN** `lh_hoare` derives `IF (V "j" >=? 0) (G "found" ::= 1 ;; RET) (G "found" ::= 0)`
- **THEN** the term contains `LHL.Hoare.ite_bw` (twice in `searchProg_hoare_ok`: this one and the loop body's) and the `RET` branch is derived by `LHL.Hoare.ret_bw`, which owes `Q (.ret none σ)`

### Requirement: Hoare loops from certificate invariants
For `HoareP.whileDo` (`LHL/Hoare/Hoare.lean:133`) the clause SHALL set the loop's precondition to the framed invariant `I` (first premise `fun σ h => h`), derive the body against `LoopPost I Q` with an inferred precondition `W`, and return `∀ σ, I σ ∧ evalBExpr b σ = .ok true → W σ`, guard definedness and the exit premise as residual goals, closed by `hoare_simp_omega`, `hoare_arith`, `omega` or `simp_all`.

#### Scenario: searchFind's short-circuit guard
- **WHEN** `lh_hoare` derives `WHILE (V "i" <? G "n" &&? A "a" (V "i") !=? V "x") …` in `searchFind`
- **THEN** the guard-definedness residual goal uses the invariant's `0 ≤ i ≤ n` and the short circuit, and closes by the fixed residual list; the trace reports the tactic that closed each residual goal
