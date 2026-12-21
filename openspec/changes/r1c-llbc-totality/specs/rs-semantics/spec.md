## ADDED Requirements

### Requirement: Exec is total on loop-free code
The project SHALL prove `exec?_loopfree_total`: for a statement with no `s_loop` and no `s_call`, `exec? n F s st` is `some o` for every `n` above a bound computed from the statement's depth and the state's size. Helper judgments SHALL run on the same fuel as `exec?`, not on a fixed constant. A missing `exec` rule then shows up as `none` on loop-free code. The theorem SHALL be axiom-clean.

#### Scenario: Loop-free totality is axiom-clean
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Llbc.exec?_loopfree_total` under `#guard_msgs`
- **THEN** it lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Totality of expression judgments
`eval_operand`, `eval_rvalue`, `read_place` and `write_place` SHALL each have a kernel-checked totality theorem: from lean-elpi's `#total` where its coverage checker accepts the family, otherwise proved by hand in `rust/LambdaHoareRust/Totality.lean`. No totality claim SHALL be added without a proof.

#### Scenario: Totality theorems exist and are axiom-clean
- **WHEN** the export and `Totality.lean` are built
- **THEN** `LambdaHoare.Rust.Llbc.eval_rvalue_total` exists
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Missing fault rule breaks totality
- **WHEN** the rule `binop_div_zero` is removed
- **THEN** either `#total` reports the uncovered case for `eval_rvalue` on `BinaryOp (Div _)`, or the proof of `eval_rvalue_total` fails to check
- **AND** CI fails, naming `eval_rvalue_total`
