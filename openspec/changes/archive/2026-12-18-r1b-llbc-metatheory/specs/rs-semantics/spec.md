## ADDED Requirements

### Requirement: Exec is deterministic and fuel-adequate
The project SHALL prove `Llbc.exec_deterministic : Exec F s st o₁ → Exec F s st o₂ → o₁ = o₂`. It SHALL define a fuel-indexed `exec? (fuel : Nat) F s st : Option Outcome` with `exec?_sound : exec? n F s st = some o → Exec F s st o`; the fuel bounds the nesting of statements, loop iterations and calls. Both theorems SHALL be axiom-clean. Totality of `exec?` on loop-free code is the subject of R1c.

#### Scenario: Unmatched break is a fault, not a missing derivation
- **WHEN** `exec? 10` runs a call of a function whose body is `s_break 3` inside a single loop
- **THEN** it returns `some (o_fault f_stuck)`, and `exec?_sound` gives the `Exec` derivation

#### Scenario: Determinism is axiom-clean
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Llbc.exec_deterministic` under `#guard_msgs`
- **THEN** it lists at most `propext`, `Classical.choice` and `Quot.sound`

## MODIFIED Requirements

### Requirement: Safe, TraceOk and FnHolds
`Safe F s st (Q : Llbc.Outcome → Prop)` SHALL be `∀ o, Llbc.Exec F s st o → o = .o_env ∨ (Q o ∧ ∀ f, o ≠ .o_fault f)`, the only form of `Safe`. `TraceOk ext tr` SHALL hold when every event whose function has a contract in `ext` and whose arguments satisfy its `pre` satisfies its `post`. `FnHolds ext prog f spec` SHALL state that for every `TraceOk ext` trace and entry admitted by `spec.pre` the call is `Safe` for the `Q` admitting `o_ret` exactly when `spec.post` holds (as `LHL.ProcHolds`).

#### Scenario: A returning function can be Safe
- **WHEN** `rust/tests/Semantics.lean` proves `Safe F get_body st Q` for the image of `get` on `xs = [1, 2]`, `i = 1`, with `Q o := ∃ st', o = .o_ret st' ∧ ret st' = .v_int .u32 2`
- **THEN** the theorem checks

#### Scenario: push2 holds under its contract for every trace
- **WHEN** `rust/tests/Semantics.lean` proves by hand `push2_holds : FnHolds [vecPushExt] push2Image push2Id push2Spec`, where `vecPushExt` is the hand-written test contract of `vec_push` (pre `True`; post: no panic and the exit view is the entry view with the argument appended) and `push2Spec` has pre "`v` is a `Vec<u32>`: its view is a list of `u32` values" and post "the exit view of `v` is the entry view with `2` appended"
- **THEN** the theorem checks, its proof covers the empty-trace and mismatched-trace cases through `o_env`, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`


#### Scenario: A panicking answer breaks FnHolds
- **WHEN** `rust/tests/Semantics.lean` proves `¬ FnHolds [] push2Image push2Id push2Spec` from the trace whose `vec_push` event returns `r_panic`
- **THEN** the theorem checks, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`
