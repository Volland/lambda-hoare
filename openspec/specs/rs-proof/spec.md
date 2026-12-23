# rs-proof Specification

## Purpose

Proving Rust functions correct: a WP judgment over the exported LLBC semantics, proved sound in Lean, whose proof terms ELPI builds from a certificate of loop invariants and contracts, giving kernel-checked `LambdaHoare.Rust.FnHolds` theorems with assumed contracts as hypotheses.

## Requirements

### Requirement: WP rules over LLBC
`rust/LambdaHoareRust/Proof/Wp.lean` SHALL define `LambdaHoare.Rust.Proof.Wp` and `WpCases` with a constructor for each LLBC statement form of R1's signature. `Wp.seq` SHALL take the intermediate assertion `M` as `LHL.WP.WpD.seq` does, `Wp.loop` an invariant, `Wp.call` the callee's contract from `Γ`, and `Wp.call_rel` a call through the exported relation, opaque calls included. Premises SHALL be the exported relations.

#### Scenario: One rule per statement form
- **WHEN** `scripts/check-rs-mirror.py --proof` compares `Wp`/`WpCases` constructors with the statement forms of R1's `exec` clauses
- **THEN** every statement form has a `Wp` rule, or a listed reason why it has none (`s_panic`, `s_ub`, `s_nomatch`: they fault; `s_case`, `s_default`: only inside a switch, by `WpCases`)

### Requirement: Opaque-call rule
An opaque call SHALL be proved by `Wp.call_rel` with `TraceOk ext` among the hypotheses: `Q` holds after every answer that satisfies the `post` of the contract `ext` gives the callee, when its `pre` holds; an `r_panic` answer the `post` admits SHALL leave the proof open. `lh_rs_wp` SHALL refuse a callee without a contract. An unanswered call ends in `o_env` and owes nothing.

#### Scenario: No contract, no rule
- **WHEN** `lh_rs_wp` meets an opaque call to a function with no contract in `ext`
- **THEN** it fails naming the function, and builds no term

#### Scenario: A contract that admits panics blocks the proof
- **WHEN** `ext` holds a contract for an opaque function whose `post` admits `r_panic` and `lh_rs_wp` proves a function that calls it
- **THEN** it fails at `Wp.call_rel` with the open goal showing the panic case

### Requirement: Soundness against the export
The project SHALL prove `LambdaHoare.Rust.Proof.Wp.sound : Valid F Γ → (∀ fr n tr, st = .st_mk fr n tr → TraceOk ext tr) → Wp F Γ ext s Q st → LambdaHoare.Rust.Safe F s st Q`, with the same `Q : Llbc.Outcome → Prop` on both sides (R1's single form of `Safe`), its block form, and `fnProvable_holds : FnProvable ext prog f spec → LambdaHoare.Rust.FnHolds ext prog f spec`, by induction on `Llbc.Exec`, with no `sorry` and only the standard axioms.

#### Scenario: Soundness is axiom-clean
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Proof.fnProvable_holds` under `#guard_msgs`
- **THEN** the output lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Relational premises inverted symbolically
`Wp`'s leaf rules SHALL state their premises over the exported relations (`Eval_rv`, `Write`, `Callk`, …), as inversions of their `exec` clauses. `rs_inv` SHALL invert them on states whose payloads are free variables, never unfolding the bit-arithmetic judgments; their facts SHALL come from forward lemmas in `Proof/Arith.lean` and `Proof/Div.lean`. It SHALL use no well-founded recursion, `implemented_by` or `native_decide`.

#### Scenario: A symbolic addition is inverted
- **WHEN** `lh_rs_wp` proves `incr`, whose `*x + 1` is evaluated on a free `u32` payload
- **THEN** the `Iadd` premise is closed from `Proof/Arith.lean`'s facts, without unfolding `Iadd` bit by bit

#### Scenario: Arithmetic facts are axiom-clean
- **WHEN** `#print axioms` runs under `#guard_msgs` on the forward lemmas `lh_rs_wp` uses
- **THEN** each lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Rust certificates
`rust/LambdaHoareRust/Proof/Cert.lean` SHALL define `RsInv`, `FnAnn`, `RsAnnots` and `RsCandidates`, mirroring `LHL.Vcgen.ProcAnn` and `Annots`; the function's spec is the generated one, not a certificate field. Loops and switches SHALL be numbered in pre-order per function. Certificates SHALL be Lean files under `rust/certs/` and SHALL contain no intermediate assertion.

#### Scenario: Certificate types
- **WHEN** `Proof/Cert.lean` is read
- **THEN** `RsInv` is `List Arg → Llbc.St → Llbc.St → Prop` (arguments, entry state, state at the loop's head)
- **AND** `FnAnn` holds `invs` and an optional `contract` under which callers may call the function, with no cuts, as in Track A's `lh-certificates`
- **AND** `RsAnnots` is `List (Nat × FnAnn)`

#### Scenario: Certificate of sum_slice has one invariant
- **WHEN** `rust/certs/sum_slice.lean` is read for `fn sum_slice(xs: &[u32]) -> u32` (a `while i < xs.len()` loop accumulating `s += xs[i]`), with `#[lh::requires(forall(|j: usize| j < xs.len() ==> xs[j] < 1000))]` and `#[lh::requires(xs.len() < 1000)]`
- **THEN** it holds exactly one `RsInv`, stating `i ≤ len`, `s = Σ_{j<i} xs[j]` and `s ≤ 999 * i`

### Requirement: Proof plans built in ELPI
`rust/elpi/lh_rs_proof.elpi` SHALL have one clause per `Wp`/`WpCases` constructor, headed `% Wp.<rule> — Proof/Wp.lean:L<n>`, answering a plan: the rule for each statement, loops numbered in pre-order for their invariants. Lean SHALL run the plan; each `Wp.seq` assertion `M` SHALL be found by higher-order pattern unification when the rule is applied, and only the rules' premises SHALL go to Lean tactics.

#### Scenario: No intermediate assertion in any certificate
- **WHEN** `get`, `get_or_zero`, `incr`, `mid`, `sum_slice` and `max_index` are proved
- **THEN** their certificates hold only loop invariants (and callee contracts), and the report counts every `M` inferred by unification

#### Scenario: Clause coverage
- **WHEN** a `Wp` constructor has no clause in `lh_rs_proof.elpi`
- **THEN** the proof mirror check fails, naming the constructor

### Requirement: lh_rs_wp tactic
`lh_rs_wp cert := c` SHALL prove goals of the form `LambdaHoare.Rust.FnHolds ext prog f spec`, where `ext` is the table of assumed contracts. On failure it SHALL report the `Wp` rule, the open goal, the certificate entry involved and a doc anchor under `rust/docs/proof.md`. It SHALL never leave `sorry` or claim the function is incorrect.

#### Scenario: incr is proved
- **WHEN** `theorem incr_holds : LambdaHoare.Rust.FnHolds (fun _ => none) incr.table incr.id incr.spec := by lh_rs_wp` is checked, with `#[lh::requires(*x < 100)]` and `#[lh::ensures(*x == old(*x) + 1)]`
- **THEN** the theorem is accepted
- **AND** `#print axioms incr_holds` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Overflow is not provable away
- **WHEN** the same proof is tried with `incr`'s precondition removed
- **THEN** `lh_rs_wp` fails with rule `Wp.assert`, the unrefuted outcome `o_fault (f_panic fk_overflow)` and anchor `rust/docs/proof.md#assert`

#### Scenario: Six example functions are proved
- **WHEN** `rust/tests/Proof/Examples.lean` and `rust/tests/Proof/Loops.lean` (the functions with loops) are built
- **THEN** `get_holds`, `get_or_zero_holds`, `incr_holds`, `mid_holds`, `sum_slice_holds` and `max_index_holds` are accepted, each axiom-clean in `rust/tests/Axioms.lean`

### Requirement: Certificate search
When a certificate has candidate lists (`RsCandidates`), `lh_rs_wp` SHALL try the candidates in order by backtracking, within a depth and time budget that can be set per call. When none succeeds, it SHALL report each candidate tried with the rule and goal at which it failed, and the budget used. It SHALL NOT claim the function is incorrect.

#### Scenario: Second candidate invariant succeeds
- **WHEN** `max_index` is proved with candidates `[inv_weak, inv_ok]`, where `inv_weak` does not bound `m`
- **THEN** the proof succeeds with `inv_ok`, and the report lists `inv_weak` as failing at `Wp.assert` (the bounds check of `xs[m]`)

#### Scenario: No candidate works
- **WHEN** `sum_slice` is tried with the single candidate `i ≤ len` (no bound on `s`)
- **THEN** `lh_rs_wp` fails with a report that no candidate succeeded, the number tried and the budgets, that candidate 0 fails at `Wp.assert` with `fk_overflow`, and that this is not a claim that the function is incorrect
