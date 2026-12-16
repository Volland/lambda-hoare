## Purpose

The trusted semantics of safe Rust for Track B: an LF signature over Charon's LLBC, written in ELPI and exported by lean-elpi to the Lean namespace `LambdaHoare.Rust.Llbc`, plus the reviewed statement file that defines `Safe`, `Contract` and `FnHolds` over it.

## ADDED Requirements

### Requirement: LLBC LF signature
`rust/elpi/lh_rs_sig.elpi` SHALL be an `#lf` file with one LF constant per semantic rule, each headed `% <rule> — <Charon constructor> (<file>:<line>)`, covering every LLBC constructor in the R1 design's table. `scripts/check-rs-mirror.py` SHALL fail when a covered constructor has no constant, or a constant names a constructor absent from the Charon pinned by S5.

#### Scenario: Mirror check passes on the pinned Charon
- **WHEN** `python3 -I scripts/check-rs-mirror.py` runs against the pinned Charon
- **THEN** it exits 0 and prints, for each covered constructor (for example `StatementKind::Assign`, `Operand::Move`, `Rvalue::Ref`, `ProjectionElem::Index`), the LF constants that give it meaning

#### Scenario: A constructor without a rule is reported
- **WHEN** the clause `exec_loop_continue` is deleted from `lh_rs_sig.elpi`
- **THEN** `check-rs-mirror.py` exits non-zero and names `StatementKind::Continue` as uncovered

### Requirement: Exported Lean semantics
`lf_export llbc` SHALL produce the `LambdaHoare.Rust.Llbc` declarations in `rust/LambdaHoareRust/Llbc.lean`: inductive types for the syntax families and inductive `Prop` families (`Exec`, `ExecBlock`, `EvalRvalue`, `ReadPlace`, `WritePlace`, `EndLoan`) for the judgments. The committed file SHALL equal a fresh export, and the export SHALL contain no `axiom`, `sorry` or `implemented_by`.

#### Scenario: Committed export is up to date
- **WHEN** CI runs `lf_export llbc` and diffs the output against `rust/LambdaHoareRust/Llbc.lean`
- **THEN** the diff is empty

#### Scenario: Export is axiom-free
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Llbc.Exec.exec_assign` under `#guard_msgs`
- **THEN** the output is `'LambdaHoare.Rust.Llbc.Exec.exec_assign' does not depend on any axioms`

### Requirement: Machine integers
The signature SHALL represent a value of a Rust integer type `T` of width `w` as `v_int T N`, with `N` its two's-complement bit pattern in `[0, 2^w)`, and SHALL compute only through `#bridge` to core `Nat` functions. `Add`, `Sub` and `Mul` in `OverflowMode::Panic` SHALL fault with `fk_overflow` exactly when the mathematical result leaves `T`'s range. `Wrap` SHALL reduce modulo `2^w`.

#### Scenario: Unsigned overflow panics
- **WHEN** `#lh_rs_run` evaluates the image of `fn incr(x: &mut u32) { *x += 1; }` with `*x = 4294967295`
- **THEN** the outcome is `o_fault (f_panic fk_overflow)`

#### Scenario: Signed division overflow panics
- **WHEN** `#lh_rs_run` evaluates the image of `fn div(a: i32, b: i32) -> i32 { a / b }` with `a = -2147483648` (bit pattern `2147483648`) and `b = -1`
- **THEN** the outcome is `o_fault (f_panic fk_overflow)`
- **AND** with `b = 0` the outcome is `o_fault (f_panic fk_div_zero)`

#### Scenario: Wrapping add does not fault
- **WHEN** `#lh_rs_run` evaluates `rv_binop (bo_add om_wrap) (op_const (v_int u8 100)) (op_const (v_int u8 200))`, the form Charon emits for `BinOp::Add(OverflowMode::Wrap)`
- **THEN** the result is `v_int u8 44`

### Requirement: Loans and borrows
The signature SHALL model memory as Aeneas's LLBC values, with no heap. A mutable borrow SHALL move the value out, leave `v_mloan L` and yield `v_mborrow L v`. A shared borrow SHALL add `L` to a `v_sloan` and yield `v_sborrow L`. Accessing a place that holds a loan SHALL first end that loan, and `Box` values SHALL be `v_box v`, owned in place.

#### Scenario: Mutable borrow round trip
- **WHEN** `#lh_rs_run` runs the image of `fn bump() -> u32 { let mut a = 1u32; { let r = &mut a; *r += 2; } a }`
- **THEN** the run returns `v_int u32 3`
- **AND** the trace of states shows `v_mloan 0` at `a` while `r` holds `v_mborrow 0 (v_int u32 1)`

#### Scenario: Box is owned in place
- **WHEN** `#lh_rs_run` runs the image of `fn unbox(b: Box<(u8, u8)>) -> u8 { b.0 + b.1 }` with `Box::new((3, 4))`
- **THEN** the run returns `v_int u8 7`

### Requirement: Panics and stuck states are faults
A failed Charon `Assert`, or a `Panic` statement, SHALL yield `o_fault (f_panic K)`, where `K` is derived from its `BuiltinAssertKind` (`BoundsCheck` → `fk_bounds`, `Overflow` → `fk_overflow`, `DivisionByZero` → `fk_div_zero`, none → `fk_explicit`). Reading `v_bot`, reading through a loan, a projection that does not fit, `UndefinedBehavior`, and a call to an unknown function SHALL yield `o_fault f_stuck`.

#### Scenario: Out-of-bounds index is a bounds fault
- **WHEN** `#lh_rs_run` runs the image of `fn get(xs: &[u32], i: usize) -> u32 { xs[i] }` with `xs = [1, 2]` and `i = 2`
- **THEN** the outcome is `o_fault (f_panic fk_bounds)`

#### Scenario: Reading a moved value is stuck, not undefined
- **WHEN** an image is hand-built that moves local 1 and then copies it
- **THEN** `#lh_rs_run` reports `o_fault f_stuck` with rule `read_place_bot`

### Requirement: Opaque calls read a trace
A `Call` to a function that the function table marks opaque SHALL consume the first event `ev F Args Ret Outs` of the state's trace. It SHALL return `Ret`, or fault with `fk_explicit` when `Ret` is `r_panic`, and write `Outs` behind the call's `&mut` arguments. An event naming another function or other arguments SHALL yield `o_fault f_stuck`.

#### Scenario: Vec::push through the trace
- **WHEN** the image of `fn push2(v: &mut Vec<u32>) { v.push(2); }` runs with the trace `[ev vec_push [v_mborrow 0 (v_array [1]), v_int u32 2] (v_adt 0 []) [v_array [1, 2]]]`
- **THEN** the run ends `o_ok` with the loan at `v` restored to `v_array [1, 2]`

#### Scenario: Mismatched trace event is stuck
- **WHEN** the same image runs with a trace whose first event names `vec_pop`
- **THEN** the outcome is `o_fault f_stuck` with rule `call_opaque_mismatch`

### Requirement: Structural core builtins
The signature SHALL give rules, not trace events, to the few core functions whose meaning is structural and which Charon leaves as calls (as S5 shows): `core::slice::<impl [T]>::len`, `alloc::boxed::Box::new` and `core::num::<impl uN/iN>::wrapping_{add,sub,mul}`. The translator SHALL map exactly these paths to `builtin_*` calls.

#### Scenario: Slice length is a builtin
- **WHEN** `#lh_rs_run` runs the image of `fn n(xs: &[u32]) -> usize { xs.len() }` on a borrow of `v_array [1, 2, 3]` with an empty trace
- **THEN** it returns `v_int usize 3`, consuming no trace event

#### Scenario: wrapping_add is a builtin
- **WHEN** `#lh_rs_run` runs the image of `fn w(a: u8) -> u8 { a.wrapping_add(200) }` with `a = 100` and an empty trace
- **THEN** it returns `v_int u8 44`

### Requirement: Statement file
`rust/LambdaHoareRust/Statement.lean` SHALL define `LambdaHoare.Rust.Contract`, `ExtContract`, `Safe` (`∀ o, Llbc.Exec F s st o → ∃ st', o = .o_ok st' ∧ Q st'`), `EntryState`, `TraceOk ext tr` and `FnHolds ext prog f spec`, which quantifies over every trace with `TraceOk ext` (modelled on `LHL.ProcHolds`, `LHL/Core.lean:632`) in at most 120 lines. It SHALL import only `LambdaHoareRust.Llbc`. Track B theorem statements SHALL mention only these, the export and the program or spec under test.

#### Scenario: Statement file is small and self-contained
- **WHEN** CI checks `Statement.lean`
- **THEN** it has at most 120 lines, imports only `LambdaHoareRust.Llbc`, and `lake env lean rust/LambdaHoareRust/Statement.lean` succeeds

#### Scenario: Safe is not vacuous for a stuck image
- **WHEN** `rust/tests/Semantics.lean` proves `¬ LambdaHoare.Rust.Safe F s st (fun _ => True)` for the hand-built stuck image above, from its certified `Exec … (o_fault f_stuck)` derivation
- **THEN** the theorem checks
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Totality of expression judgments
Every judgment SHALL have a `#mode`. `eval_operand`, `eval_rvalue`, `read_place` and `write_place` SHALL each have a kernel-checked totality theorem: from lean-elpi's `#total` where its coverage checker accepts the family, otherwise proved by hand in `rust/LambdaHoareRust/Totality.lean`. No totality claim SHALL be added without a proof.

#### Scenario: Totality theorems exist and are axiom-clean
- **WHEN** the export and `Totality.lean` are built
- **THEN** `LambdaHoare.Rust.Llbc.eval_rvalue_total` exists
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Missing fault rule breaks totality
- **WHEN** the rule `binop_div_zero` is removed
- **THEN** either `#total` reports the uncovered case for `eval_rvalue` on `BinaryOp (Div _)`, or the proof of `eval_rvalue_total` fails to check
- **AND** CI fails, naming `eval_rvalue_total`
