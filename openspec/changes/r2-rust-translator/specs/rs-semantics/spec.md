## MODIFIED Requirements

### Requirement: Statement file
`rust/LambdaHoareRust/Statement.lean` SHALL define, in at most 150 lines, `LambdaHoare.Rust.Contract`, `ExtContract`, `EntryState`, `Safe`, `TraceOk` and `FnHolds`, and the numeric views contracts read (`Num.toNat`, `Bits.toNat`, `Bits.toInt`, `Val.len`, `Val.nth`), as the requirement `Safe, TraceOk and FnHolds` states. It SHALL import only `LambdaHoareRust.Llbc`. Track B theorem statements SHALL mention only these, the export and the program or spec under test.

#### Scenario: Statement file is small and self-contained
- **WHEN** CI checks `Statement.lean`
- **THEN** it has at most 150 lines, imports only `LambdaHoareRust.Llbc`, and `lake env lean rust/LambdaHoareRust/Statement.lean` succeeds

#### Scenario: Safe is not vacuous for a stuck image
- **WHEN** `rust/tests/Semantics.lean` proves `¬ LambdaHoare.Rust.Safe F s st (fun _ => True)` for the hand-built stuck image above, from its certified `Exec … (o_fault f_stuck)` derivation
- **THEN** the theorem checks
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Numeric views agree with Rust on boundaries
- **WHEN** `rust/tests/Semantics.lean` evaluates `Bits.toInt` on the `i32` patterns of `-2147483648`, `-1` and `2147483647`, and `Bits.toNat` on the `u32` pattern of `4294967295`
- **THEN** `#guard` confirms each value
