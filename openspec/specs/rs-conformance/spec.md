# rs-conformance Specification

## Purpose

Evidence that the trusted LLBC signature means what Rust means. This capability provides an ELPI interpreter that runs the signature's own clauses, certified runs that tie the interpreter to the Lean export, and differential tests against `rustc` and Miri, in which the reference wins.

## Requirements

### Requirement: Interpreter over the signature
The Lean command `#lh_rs_run <image> <fn> [args] (trace := …) (fuel := n)` SHALL run the `exec` clauses of `lh_rs_sig.elpi` as a query under their `#mode` declarations and print the outcome. The outcome is one of: `returned <val>`, `panicked <fault kind>`, `stuck <rule>`, or `out of fuel after <n> steps`. Fuel exhaustion SHALL be reported as such and SHALL NOT be read as divergence or safety. The command SHALL use only the signature's clauses; no other ELPI rule may decide an outcome.

#### Scenario: Run a loop over a slice
- **WHEN** `#lh_rs_run sum_slice.image sum_slice` runs, with its argument a shared borrow of `v_array [v_int u32 1, v_int u32 2, v_int u32 3]`,  the image of `fn sum_slice(xs: &[u32]) -> u32 { let mut s = 0; let mut i = 0; while i < xs.len() { s += xs[i]; i += 1; } s }`
- **THEN** it prints `returned v_int u32 6`

#### Scenario: Fuel runs out
- **WHEN** `#lh_rs_run spin.image spin [] (fuel := 1000)` runs the image of `fn spin() -> ! { loop {} }`
- **THEN** it prints `out of fuel after 1000 steps (domain: 1 input, fuel 1000); this is not a claim of divergence or safety`

### Requirement: Certified runs
For a run that returns or faults, `lf_certify llbc` SHALL build a theorem `LambdaHoare.Rust.Llbc.Exec F s st o` with `o` the printed outcome, and the Lean kernel SHALL check it. A run that the interpreter reports and the kernel rejects SHALL fail the build, naming the rule at which the certificate failed.

#### Scenario: Certified panic of get
- **WHEN** the run of `fn get(xs: &[u32], i: usize) -> u32 { xs[i] }` on `xs = [1, 2]`, `i = 2` is certified as `get_oob_run`
- **THEN** the theorem's type ends in `Llbc.Outcome.o_fault (Llbc.Fault.f_panic Llbc.FaultKind.fk_bounds)`
- **AND** `#print axioms get_oob_run` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Certified return of a match on an enum
- **WHEN** the run of `fn get_or_zero(o: Option<u32>) -> u32 { match o { Some(x) => x, None => 0 } }` on `Some(7)` is certified
- **THEN** the theorem's outcome returns `v_int u32 7` and the proof uses `Llbc.Exec.exec_switch_hit` on `SwitchScrutinee::Discriminant`

### Requirement: Differential conformance against rustc and Miri
`rust/tests/conformance/run.py` SHALL run each function listed in a crate's `lh.toml` natively (with `overflow-checks = true`), under `cargo miri test`, and through `#lh_rs_run`, on at least 200 seeded inputs (a range of `-3..3`, the type's boundaries and the function's constants). It SHALL compare return values, and panics with faults. On a disagreement the reference wins: the fix changes the signature and adds a regression input.

#### Scenario: All three S5 functions agree
- **WHEN** conformance runs on `sum_slice`, `get_or_zero` and `incr` with seed 0
- **THEN** every input gives the same outcome natively, under Miri and in `#lh_rs_run`, and the report lists 200 or more inputs per function

#### Scenario: Reference wins on a disagreement
- **WHEN** the clause `binop_add_unsigned_overflow` wrongly compares with `pow 2 (W - 1)` and conformance runs `incr` on `*x = 2147483648`
- **THEN** the run fails, printing the input, `rustc: returned` and `lh: panicked fk_overflow`
- **AND** the change that fixes it edits `lh_rs_sig.elpi` and adds `regressions/incr_2147483648.json`, leaving the native and Miri results untouched

#### Scenario: Nothing found is not adequacy
- **WHEN** conformance finds no disagreement for `div`
- **THEN** the report says `div: 214 inputs agreed (seed 0, domain -3..3 ∪ boundaries ∪ constants); no disagreement found; not a proof of adequacy`
