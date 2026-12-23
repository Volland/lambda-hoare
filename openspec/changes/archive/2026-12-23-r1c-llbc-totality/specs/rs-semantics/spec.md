## ADDED Requirements

### Requirement: Exec is total on loop-free code
The project SHALL prove `exec?_loopfree_total`: for a well-formed statement with no `s_loop` and no `s_call` and a well-formed state, `exec? n F s st` is `some o` for every `n` above a bound computed from the statement's depth and the state's size. Well-formed: every integer has its type's width, every array body is a list, no value is lent to nobody. Helper judgments SHALL run on the fuel of `exec?`, not on a constant. The theorem SHALL be axiom-clean.

#### Scenario: Loop-free totality is axiom-clean
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Llbc.exec?_loopfree_total` under `#guard_msgs`
- **THEN** it lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: An ill-formed state has no outcome
- **WHEN** `exec?` runs `s_drop` on a local that holds a value lent to nobody
- **THEN** `strayLender_none` proves the result is `none` at every fuel

### Requirement: Totality of expression judgments
`eval_operand`, `eval_rvalue`, `read_place` and `write_place` SHALL each have a kernel-checked totality theorem over well-formed inputs: from lean-elpi's `#total` where its coverage checker accepts the family, otherwise proved by hand in `rust/LambdaHoareRust/Totality.lean`. No totality claim SHALL be added without a proof.

#### Scenario: Totality theorems exist and are axiom-clean
- **WHEN** the export and `Totality.lean` are built
- **THEN** `LambdaHoare.Rust.Llbc.eval_rvalue_total` exists
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Missing fault rule breaks totality
- **WHEN** the rule `binop_div_zero` is removed
- **THEN** either `#total` reports the uncovered case for `eval_rvalue` on `BinaryOp (Div _)`, or the proof of `eval_rvalue_total` fails to check
- **AND** CI fails, naming `eval_rvalue_total`
