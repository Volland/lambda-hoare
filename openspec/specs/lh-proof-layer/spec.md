# lh-proof-layer Specification

## Purpose

The higher-order ELPI machinery shared by λHoare's proof methods: one clause per rule of a method's judgment, each emitting that rule's constructor term; assertions as ELPI functions over reflected states; intermediate assertions as logic variables solved by higher-order pattern unification under `pi`; residual goals handed to Lean; a check that every proof stays inside its LHL arm; and one structured error format.

## Requirements

### Requirement: Proof rule clauses mirror WpD and HoareP
λHoare SHALL have exactly one ELPI clause per constructor of `LHL.WP.WpD` (17, `LHL/WP/WP.lean:83`) and of `LHL.Hoare.HoareP` (15, `LHL/Hoare/Hoare.lean:79`), each headed `% <Ctor> — <File>.lean:L<n>` at the pinned commit and emitting that constructor or a helper named in the header. `python3 scripts/check-mirror.py --proof` SHALL fail on a constructor with no clause, two clauses, or a wrong line.

#### Scenario: Full coverage passes
- **WHEN** `python3 scripts/check-mirror.py --proof` runs on the M3 tree
- **THEN** it reports `WpD 17/17, HoareP 15/15` and exits 0

#### Scenario: Missing clause is named
- **WHEN** the clause headed `% WpD.assume_false — WP/WP.lean:L116` is deleted
- **THEN** the script exits non-zero and prints `missing: LHL.WP.WpD.assume_false (LHL/WP/WP.lean:116)`

#### Scenario: Kernel rejection means the clause is wrong
- **WHEN** a clause emits a term that `lean.infer` or the kernel rejects for some program from `LHL/Examples/Programs.lean`
- **THEN** the clause is fixed to match LHL's constructor, never the reverse, and a regression test with that program is added to `tests/WP.lean` or `tests/Hoare.lean`

### Requirement: Assertions are ELPI functions over states
The proof layer SHALL represent every assertion (`LHL.Assn`) as an ELPI term of type `term -> term` over a reflected `LHL.State`, and every exit postcondition (`Exit → Prop`) as `term -> term` over a reflected `LHL.Exit`, converting to a Lean `fun σ => …` only when it builds a constructor term. Universal premises (`∀ τ`, `∀ v`, `∀ e`) SHALL be proved under `pi` with the hypothesis assumed by `=>`; ELPI SHALL never evaluate an assertion except by reflection into decidable connectives.

#### Scenario: Havoc premise under pi
- **WHEN** `lh_wp` processes `HAVOC "x"` in `svSafe` (`LHL/Examples/Programs.lean:89`)
- **THEN** the `WpD.havocL` premise `∀ v, Q (.ok (σ.updLocal x v))` is built under `pi v\` and emitted as a Lean `fun v => …`

### Requirement: Intermediate assertions by higher-order unification
Every intermediate assertion (`WpD.seq`'s `M`, `HoareP.seq`'s `R`, the precondition `P` of a `HoareP` leaf rule) SHALL be a fresh ELPI logic variable of type `term -> term`, solved by higher-order pattern unification of the form `M s = t` with `s` a `pi`-bound state, and SHALL never be read from a certificate. Each tactic run SHALL report the number of assertions so solved, by rule.

#### Scenario: arrayMax sequence assertions inferred
- **WHEN** `lh_hoare cert:=arrayMax.cert` proves `LHL.Hoare.ProgramProvable arrayMaxSpec arrayMax`
- **THEN** the trace (`set_option trace.lh.proof true`) reports the `HoareP.seq` assertions of `main`'s body (after `"m" ::= A "a" 0`, `"i" ::= 1` and the loop) as inferred, three of them
- **AND** `#lh_cert_audit` reports no intermediate assertion in `arrayMax.cert`

### Requirement: ELPI builds the proof term
The tactics `lh_wp` and `lh_hoare` SHALL close their goal by assigning a term built in ELPI, checked with `lean.infer` against the goal type before it is returned. Lean tactics SHALL be applied only to the residual goals ELPI returns: evaluation facts that do not reduce by `rfl`, and arithmetic.

#### Scenario: Loop-free program leaves only arithmetic
- **WHEN** `lh_wp` proves `LHL.WP.ProgramProvable safetySpec svSafe`
- **THEN** the returned residual goals mention no `WpD`, `HoareP` or `Cmd` constant before the residual tactics run; a guard ELPI cannot decide (over a havocked value) stays an `evalBExpr` fact for `wp_eval`, and the `lh.proof` trace lists what the residual goals mention
- **AND** `set_option lh.print_term true` prints a term whose `main` body proof is headed `LHL.WP.WpD.seq`

#### Scenario: Built term is axiom-clean
- **WHEN** `#print axioms svSafe_wp_ok` runs
- **THEN** it lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them

### Requirement: Residual goals by method
Residual goals SHALL be closed by a tactic list fixed per method and inside that method's arm scope: for WP `first | wp_eval_omega | omega | simp_all`, for Hoare `first | hoare_simp_omega | hoare_arith | omega | simp_all`. A residual goal none of them closes SHALL fail the tactic with the structured error, never with `sorry`.

#### Scenario: Hoare residuals use no WP helper
- **WHEN** `#lh_arm_check hoare clampProg_hoare_ok` runs on the Hoare proof of `clampProg`
- **THEN** it reports no constant from `LHL.WP.WPHelpers`

### Requirement: Proofs stay inside their arm
`#lh_arm_check <arm> <theorem>` SHALL reimplement LHL's grader check C7 (`grade/LhlCheck.lean:40`, whose `lhl-check` is the reference) with the pinned `arms/<arm>.json`, treating `LambdaHoare.*` constants as the submission's own: every library constant reached lies in the arm's modules, and no own constant references a `proof_forbidden_constants` entry or a name it prefixes. It SHALL print `ok <arm> <theorem>` or each offending pair.

#### Scenario: WP proof of arrayMax is in the wp arm
- **WHEN** `#lh_arm_check wp arrayMax_wp_ok` runs
- **THEN** it prints `ok wp arrayMax_wp_ok`

#### Scenario: Use of Safe is caught
- **WHEN** a test theorem proves `LHL.WP.ProgramProvable` through `LHL.WP.programProvable_iff_holds` and a `LHL.Safe` lemma
- **THEN** `#lh_arm_check wp` reports `LHL.WP.WPSoundAndComplete` as out of scope and `LHL.Safe` as forbidden, under `#guard_msgs`

#### Scenario: lhl-check wins over the arm check
- **WHEN** `lhl-check` (built in M5) and `#lh_arm_check` give different verdicts on an exported theorem
- **THEN** `lhl-check`'s verdict stands, the constant walk in `#lh_arm_check` is fixed, and the theorem is added to `tests/ArmCheck.lean` as a regression

### Requirement: Structured proof-layer errors
Every failure of `lh_wp` or `lh_hoare` SHALL print, in order: the tactic; the rule (`<Ctor> — File.lean:L<n>`) and premise; the position (procedure and LHL marker such as `while1`); the certificate entry (`<cert>.<proc>.invs[k]`, `.spec` or `none`); the goal; the residual tactics tried; and a `docs/` pointer. With `set_option lh.errors.json true` the same fields SHALL be one JSON object.

#### Scenario: Too weak invariant for arrayMax
- **WHEN** `lh_hoare` runs on `arrayMax` with an invariant missing `σ.loc "m" ∈ σ₀.glob.arrs "a"` (inductive, but too weak for the exit)
- **THEN** the error names `HoareP.whileDo — Hoare/Hoare.lean:L133`, premise `exit`, position `main/while1`, entry `arrayMax.cert.main.invs[0]`, and `docs/proof-layer.md#loop-invariants`

### Requirement: Axiom-clean proof-layer theorems
Every theorem produced by `lh_wp` or `lh_hoare` SHALL depend only on `propext`, `Classical.choice` and `Quot.sound`, and SHALL appear in `tests/Axioms.lean` under `#guard_msgs`.

#### Scenario: Axioms of the M3 theorems
- **WHEN** `#print axioms` runs on `arrayMax_wp_ok`, `factProg_wp_ok`, `clampProg_wp_ok`, `searchProg_wp_ok` and their `_hoare_ok` twins
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them
