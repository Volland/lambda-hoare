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
The signature SHALL represent a value of an integer type `T` of width `w` as `v_int T N`, `N` its two's-complement bit pattern in `[0, 2^w)`, computed only through `#bridge` to core `Nat` functions. In `OverflowMode::Panic` an operation SHALL fault with `fk_overflow` exactly where `rustc` with overflow checks panics: `Add`, `Sub`, `Mul`, `Neg`, `Div`/`Rem` of the signed minimum by `-1`, a shift by at least `w`. Division by zero SHALL fault with `fk_div_zero`; `Wrap` SHALL reduce modulo `2^w`.

#### Scenario: Unsigned overflow panics
- **WHEN** `#lh_rs_run` evaluates the image of `fn incr(x: &mut u32) { *x += 1; }` with `*x = 4294967295`
- **THEN** the outcome is `o_fault (f_panic fk_overflow)`

#### Scenario: Signed division overflow panics
- **WHEN** `#lh_rs_run` evaluates the image of `fn div(a: i32, b: i32) -> i32 { a / b }` with `a = -2147483648` (bit pattern `2147483648`) and `b = -1`
- **THEN** the outcome is `o_fault (f_panic fk_overflow)`
- **AND** with `b = 0` the outcome is `o_fault (f_panic fk_div_zero)`

#### Scenario: Oversized shift and negated minimum panic
- **WHEN** `#lh_rs_run` evaluates the image of `fn sh(a: u32, b: u32) -> u32 { a << b }` with `a = 1`, `b = 32`, and the image of `fn neg(a: i32) -> i32 { -a }` with `a = -2147483648`
- **THEN** both outcomes are `o_fault (f_panic fk_overflow)`, as `rustc` with `overflow-checks = true` panics on both

#### Scenario: Wrapping add does not fault
- **WHEN** `#lh_rs_run` evaluates `rv_binop (bo_add om_wrap) (op_const (v_int u8 100)) (op_const (v_int u8 200))`, the form Charon emits for `BinOp::Add(OverflowMode::Wrap)`
- **THEN** the result is `v_int u8 44`

### Requirement: Loans and borrows
Memory SHALL be Aeneas's LLBC values, with no heap. A mutable borrow SHALL move the value out, leave `v_mloan L` and yield `v_mborrow L v`; a shared borrow SHALL add `L` to a `v_sloan` and yield `v_sborrow L`. Accessing a place that holds a loan SHALL first end it by `end_loan` (innermost frame first, left to right); only a loan that no live borrow carries makes the access stuck. `Box` values SHALL be `v_box v`, owned in place.

#### Scenario: Mutable borrow round trip
- **WHEN** `#lh_rs_run` runs the image of `fn bump() -> u32 { let mut a = 1u32; { let r = &mut a; *r += 2; } a }`
- **THEN** the run returns `v_int u32 3`
- **AND** the trace of states shows `v_mloan 0` at `a` while `r` holds `v_mborrow 0 (v_int u32 1)`
- **AND** the final read of `a` ends loan `0` by `end_loan` and is not a fault

#### Scenario: Box is owned in place
- **WHEN** `#lh_rs_run` runs the image of `fn unbox(b: Box<(u8, u8)>) -> u8 { b.0 + b.1 }` with `Box::new((3, 4))`
- **THEN** the run returns `v_int u8 7`

### Requirement: Panics and stuck states are faults
A failed Charon `Assert`, or a `Panic` statement, SHALL yield `o_fault (f_panic K)`, where `K` is derived from its `BuiltinAssertKind` (`BoundsCheck` → `fk_bounds`, `Overflow` → `fk_overflow`, `DivisionByZero` → `fk_div_zero`, none → `fk_explicit`). Reading `v_bot`, accessing a place whose loan cannot be ended, a projection that does not fit, `UndefinedBehavior`, and a call to an unknown function SHALL yield `o_fault f_stuck`.

#### Scenario: Out-of-bounds index is a bounds fault
- **WHEN** `#lh_rs_run` runs the image of `fn get(xs: &[u32], i: usize) -> u32 { xs[i] }` with `xs = [1, 2]` and `i = 2`
- **THEN** the outcome is `o_fault (f_panic fk_bounds)`

#### Scenario: Reading a moved value is stuck, not undefined
- **WHEN** an image is hand-built that moves local 1 and then copies it
- **THEN** `#lh_rs_run` reports `o_fault f_stuck` with rule `read_place_bot`

### Requirement: Opaque calls read a trace
A `Call` to a function the table marks opaque SHALL consume the trace's head event `ev F Args Ret Outs` when `F` and `Args` match the call's target and argument views, return `Ret` (or fault with `fk_explicit` on `r_panic`) and write `Outs` behind the `&mut` arguments. An empty trace, or a head that does not match, SHALL give the outcome `o_env` by rule `call_opaque_env`: the environment gave no answer, which is distinct from every fault.

#### Scenario: Vec::push through the trace
- **WHEN** the image of `fn push2(v: &mut Vec<u32>) { v.push(2); }` runs with the trace `[ev vec_push [v_mborrow 0 (v_array [1]), v_int u32 2] (v_adt 0 []) [v_array [1, 2]]]`
- **THEN** the run ends `o_ok` with the loan at `v` restored to `v_array [1, 2]`

#### Scenario: Unanswered call is an environment outcome
- **WHEN** the same image runs with a trace whose first event names `vec_pop`, and again with the empty trace
- **THEN** both outcomes are `o_env` with rule `call_opaque_env`, and neither is an `o_fault`

### Requirement: Environment outcomes end their block
Block and loop rules SHALL propagate `o_env` from a statement or a loop body without running the rest of the block or another iteration, as they propagate `o_fault`.

#### Scenario: Code after an unanswered call does not run
- **WHEN** the image of `fn p(v: &mut Vec<u32>, a: [u32; 2], i: usize) -> u32 { v.push(2); a[i] }` runs with `i = 5` and the empty trace
- **THEN** the outcome is `o_env`, not `o_fault (f_panic fk_bounds)`

#### Scenario: A loop stops on an unanswered call
- **WHEN** the image of `fn q(v: &mut Vec<u32>) { loop { v.push(1); } }` runs with a trace of one `vec_push` event
- **THEN** the outcome is `o_env` after the second iteration's call

### Requirement: Structural core builtins
The signature SHALL give rules, not trace events, to the few core functions whose meaning is structural and which Charon leaves as calls (as S5 shows): `core::slice::<impl [T]>::len`, `alloc::boxed::Box::new` and `core::num::<impl uN/iN>::wrapping_{add,sub,mul}`. The translator SHALL map exactly these paths to `builtin_*` calls.

#### Scenario: Slice length is a builtin
- **WHEN** `#lh_rs_run` runs the image of `fn n(xs: &[u32]) -> usize { xs.len() }` on a borrow of `v_array [1, 2, 3]` with an empty trace
- **THEN** it returns `v_int usize 3`, consuming no trace event

#### Scenario: wrapping_add is a builtin
- **WHEN** `#lh_rs_run` runs the image of `fn w(a: u8) -> u8 { a.wrapping_add(200) }` with `a = 100` and an empty trace
- **THEN** it returns `v_int u8 44`

### Requirement: Statement file
`rust/LambdaHoareRust/Statement.lean` SHALL define, in at most 120 lines, `LambdaHoare.Rust.Contract`, `ExtContract`, `ExtContracts`, `EntryState`, `Safe`, `TraceOk` and `FnHolds`, as the requirement `Safe, TraceOk and FnHolds` states. It SHALL import only `LambdaHoareRust.Llbc`. Track B theorem statements SHALL mention only these, the export and the program or spec under test.

#### Scenario: Statement file is small and self-contained
- **WHEN** CI checks `Statement.lean`
- **THEN** it has at most 120 lines, imports only `LambdaHoareRust.Llbc`, and `lake env lean rust/LambdaHoareRust/Statement.lean` succeeds

### Requirement: Contract signatures
`Contract.post` SHALL take `(args : List Val) (ret : Val) (outs : List Val)`: a function's own contract describes a return. `ExtContract.post` SHALL take `(args : List Val) (ret : RRes) (outs : List Val)`, so a trace event may answer with a panic. `ExtContracts` SHALL be `List (Nat × ExtContract)`, keyed by the function id that trace events carry; `TraceOk` and `FnHolds` take it as `ext`.

#### Scenario: A contract may admit a panicking answer
- **WHEN** `rust/tests/Statement.lean` checks `example : ExtContract := { pre := fun _ => True, post := fun _ r _ => r ≠ .r_panic }`
- **THEN** it elaborates, and the same `post` given to a `Contract` is a type error caught by `#guard_msgs`

#### Scenario: Safe is not vacuous for a stuck image
- **WHEN** `rust/tests/Semantics.lean` proves `¬ LambdaHoare.Rust.Safe F s st (fun _ => True)` for the hand-built stuck image above, from its certified `Exec … (o_fault f_stuck)` derivation
- **THEN** the theorem checks
- **AND** `#print axioms` on it lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Safe, TraceOk and FnHolds
`Safe F s st (Q : Llbc.Outcome → Prop)` SHALL be `∀ o, Llbc.Exec F s st o → o = .o_env ∨ (Q o ∧ ∀ f, o ≠ .o_fault f)`, the only form of `Safe`. `TraceOk ext tr` SHALL hold when every event whose function has a contract in `ext` and whose arguments satisfy its `pre` satisfies its `post`. `FnHolds ext prog f spec` SHALL state that for every `TraceOk ext` trace and entry admitted by `spec.pre` the call is `Safe` for the `Q` admitting `o_ret` exactly when `spec.post` holds (as `LHL.ProcHolds`).

#### Scenario: A returning function can be Safe
- **WHEN** `rust/tests/Semantics.lean` proves `Safe F get_body st Q` for the image of `get` on `xs = [1, 2]`, `i = 1`, with `Q o := ∃ st', o = .o_ret st' ∧ ret st' = .v_int .u32 2`
- **THEN** the theorem checks

#### Scenario: push2 holds under its contract for every trace
- **WHEN** `rust/tests/Semantics.lean` proves by hand `push2_holds : FnHolds [vecPushExt] push2Image push2Id push2Spec`, where `vecPushExt` pairs the id of `vec_push` with its hand-written test contract (pre `True`; post: no panic and the exit view is the entry view with the argument appended) and `push2Spec` has pre `True` and post "the exit view of `v` is the entry view with `2` appended"
- **THEN** the theorem checks, its proof covers the empty-trace and mismatched-trace cases through `o_env`, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A panicking answer breaks FnHolds
- **WHEN** `rust/tests/Semantics.lean` proves `¬ FnHolds [] push2Image push2Id push2Spec` from the trace whose `vec_push` event returns `r_panic`
- **THEN** the theorem checks, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Exec is deterministic and fuel-adequate
The project SHALL prove `Llbc.exec_deterministic : Exec F s st o₁ → Exec F s st o₂ → o₁ = o₂`. It SHALL define a structural `exec? (fuel : Nat) F s st : Option Outcome` with `exec?_sound : exec? n F s st = some o → Exec F s st o`, and `exec?_loopfree_total`: a statement with no `Loop` and no call to a function with a body reaches `some o` at a fuel bounded by its depth; opaque calls and builtins count. A missing rule then shows as `none`. All three theorems SHALL be axiom-clean.

#### Scenario: Unmatched break is a fault, not a missing derivation
- **WHEN** `exec? 10` runs an image containing `s_break 3` inside a single loop
- **THEN** it returns `some (o_fault f_stuck)`, and `exec?_sound` gives the `Exec` derivation

#### Scenario: Determinism is axiom-clean
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms LambdaHoare.Rust.Llbc.exec_deterministic` under `#guard_msgs`
- **THEN** it lists at most `propext`, `Classical.choice` and `Quot.sound`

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
