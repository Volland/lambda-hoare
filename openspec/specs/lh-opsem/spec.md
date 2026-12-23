# lh-opsem Specification

## Purpose

The `lh_opsem` tactic: proofs of `LHL.Holds S P` (`LHL/Core.lean:609`) from the trusted big-step semantics alone, through a small library of derived rules over `LHL.Safe` (`LHL/Core.lean:587`) proved by inversion of `LHL.BigStep` (`LHL/Core.lean:430`), with no `WpD`, no `HoareP` and nothing outside the opsem arm's scope.

## Requirements

### Requirement: lh_opsem proves LHL.Holds
`theorem x_ok : LHL.Holds S P := by lh_opsem cert:=x.cert` SHALL close the goal with a term built in ELPI from the rules of `LambdaHoare.Opsem.Rules`, using the same certificate as `lh_wp`, `lh_hoare` and `lh_vcgen`. Statements SHALL mention only `LHL.*` and the program and spec under test.

#### Scenario: The four programs in opsem
- **WHEN** `lh_opsem` proves `LHL.Holds` for `arrayMax`/`arrayMaxSpec`, `factProg`/`factMainSpec`, `clampProg`/`clampMainSpec` and `searchProg`/`searchSpec`
- **THEN** all four elaborate with no error and no `sorry`

#### Scenario: Opsem theorems are axiom-clean
- **WHEN** `#print axioms` runs on the four `_opsem_ok` theorems
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them

### Requirement: Safe rules by BigStep inversion
`LambdaHoare/Opsem/Rules.lean` SHALL state the derived rules as the constructors of `LambdaHoare.Opsem.SafeD` (`WpD`'s rules over the opsem scope) and prove their soundness `safe_of` (to `LHL.Safe`) by induction on `LHL.BigStep`, one case per constructor headed `-- BigStep.<ctor> — Core.lean:L<n>`. The headers SHALL cover the 39 constructors exactly once, checked by `python3 scripts/check-mirror.py --opsem`.

#### Scenario: Opsem coverage passes
- **WHEN** `python3 scripts/check-mirror.py --opsem` runs
- **THEN** it reports `BigStep 39/39 inverted` and exits 0

#### Scenario: BigStep wins on disagreement
- **WHEN** a rule's statement disagrees with `BigStep` (for example `SafeD.store` omits the bound `i.toNat < (σ.glob.arrs ga).length` that `BigStep.store_oob` makes a fault)
- **THEN** `safe_of` fails to check, the rule is fixed to match `LHL/Core.lean`, never the reverse, and a regression test is added to `tests/Opsem.lean` (`store_oob_unsafe`: such a store is not `Safe`)

### Requirement: Opsem proofs stay inside the opsem scope
Every constant that an `lh_opsem` theorem or `LambdaHoare.Opsem.Rules` reaches SHALL lie in the import closure of `LHL.Opsem.Scope` (`LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound`, `LHL.Lib.Data`) or be a `LambdaHoare.Opsem.*` constant; in particular no `LHL.WP.*`, `LHL.Hoare.*`, `LHL.Vcgen.*`, `LHL.Lib.Eval.*` or `LHL.Interp.Complete.*` constant. `arms/opsem.json` lists no forbidden constant, so the scope is the check.

#### Scenario: Opsem arm check
- **WHEN** `#lh_arm_check opsem arrayMax_opsem_ok` runs
- **THEN** it prints `ok opsem arrayMax_opsem_ok`

#### Scenario: Rule library imports only the scope
- **WHEN** `LambdaHoare/Opsem/Rules.lean` is checked with `lake env lean`
- **THEN** its only import is `LHL.Opsem.Scope`, enforced by a `#guard_msgs` test on its import list

### Requirement: Opsem sequence and loop rules
`SafeD.seq (M)` SHALL take `WpD.seq`'s shape, with `M` solved by unification as in M3 (clauses shared with `lh_wp`, its rules read over `SafeD` by the table of `elpi/lh_opsem.elpi`). `SafeD.whileDo (I)` SHALL derive `SafeD F Γ (.whileDo b c) Q σ` from the framed certificate invariant `I`, its guard definedness, the body restoring `I`, and the exit; its soundness is the `BigStep.while_*` cases of `safe_of`, by induction on the `BigStep` derivation.

#### Scenario: arrayMax loop in opsem
- **WHEN** `lh_opsem` derives `arrayMax`'s `WHILE` with `maxInv`
- **THEN** the term applies `LambdaHoare.Opsem.SafeD.whileDo` once and contains no `LHL.WP.WpD` constant

### Requirement: Recursive calls by contract in opsem
`SafeD.call` and `SafeD.lcall` (and their `returning`/`void` forms) SHALL use a certificate contract for the callee, and `LambdaHoare.Opsem.procHolds_of_bodies` SHALL derive `LHL.ProcHolds` for every certificate contract at once from the bodies' `Safe` proofs, each allowed to assume the contracts for nested calls, by induction on call depth over `BigStep`, with no new trusted relation.

#### Scenario: factProg in opsem
- **WHEN** `lh_opsem cert:=factProg.cert` proves `LHL.Holds factMainSpec factProg`
- **THEN** `fact`'s recursive call is justified by `factSpec` through `procHolds_of_bodies`, and the theorem passes `#lh_arm_check opsem`

### Requirement: Opsem rule library is small enough to inline
`LambdaHoare/Opsem/Rules.lean` SHALL stay one self-contained file of at most 600 lines, with every rule's proof free of `LambdaHoare` constants other than earlier rules. Its size SHALL be recorded in `bench/results/M4.json`. M5 does not grade opsem; this budget keeps an opsem submission possible later and has no other consumer.

#### Scenario: Rule library size recorded
- **WHEN** `python3 -I bench/run_m4.py` runs
- **THEN** `bench/results/M4.json` records `opsem_rules_lines` at most 600 and the rules each opsem theorem uses
