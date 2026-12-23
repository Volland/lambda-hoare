# rs-std-contracts Specification

## Purpose

Assumed contracts for the parts of `std` that Track B does not verify: a reviewed library of `ExtContract` values, mapped from Charon paths, shown satisfiable, tested against the real `std`, and listed in every result. Also the case studies that verify real safe crates end to end with them.

## Requirements

### Requirement: Assumed contract library
`rust/LambdaHoareRust/Std/` SHALL define one `LambdaHoare.Rust.ExtContract` per `std` function that a verified function calls through an opaque call. Each SHALL have a docstring giving the Rust path, the pinned toolchain and its conformance file, a Boolean `check` on events, and a lemma `check_iff` relating `check` to `pre → post`.

#### Scenario: Vec::push contract
- **WHEN** `rust/LambdaHoareRust/Std/Vec.lean` is built
- **THEN** it defines `LambdaHoare.Rust.Std.Vec.push`, whose `post` gives `es'.toList = es.toList ++ [x]` for the `&mut self` exit view and the unit result, together with `Vec.push.check` and `Vec.push.check_iff`

#### Scenario: Option::unwrap contract
- **WHEN** `rust/LambdaHoareRust/Std/Option.lean` is built
- **THEN** `LambdaHoare.Rust.Std.Option.unwrap.pre` holds exactly for argument `.v_adt 1 [v]` (`Some v`), and `post` returns `v`

### Requirement: Contracts are hypotheses, never axioms
Assumed contracts SHALL enter theorems only through the `ext` argument of `LambdaHoare.Rust.FnHolds ext prog f spec`. No file under `rust/` SHALL declare an `axiom`, and every case-study theorem SHALL show only the standard axioms.

#### Scenario: Axiom audit of a case-study theorem
- **WHEN** `rust/tests/Axioms.lean` runs `#print axioms` under `#guard_msgs` on `push2_holds` (`fn push2(v: &mut Vec<u32>) { v.push(2); }`, `ext = [Std.Vec.push]`)
- **THEN** the output lists at most `propext`, `Classical.choice` and `Quot.sound`
- **AND** an environment walk over every module under `rust/` (`rust/tests/NoAxioms.lean`) finds no `axiom` declaration outside Lean core, including `private` and indented ones

### Requirement: Contracts are satisfiable
Every contract `c` SHALL have a theorem `c_sat : ∀ a, c.pre a → ∃ r o, c.post a r o`, so that no call allowed by `pre` is left with no allowed outcome. A contract without `_sat` SHALL not be usable in `ext`.

#### Scenario: push is satisfiable
- **WHEN** `LambdaHoare.Rust.Std.Vec.push_sat` is checked
- **THEN** it is accepted with witness `o = [.v_array (Vals.ofList (es.toList ++ [x]))]`, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Unsatisfiable contract is rejected
- **WHEN** a draft contract `Vec.pop_bad` has `post := fun _ _ _ => False`
- **THEN** the `ext` builder, given `Vec.pop_bad` with no `Vec.pop_bad_sat` declaration, refuses it at elaboration with `contract Vec.pop_bad has no _sat theorem`, under `#guard_msgs`

### Requirement: Path mapping
`rust/elpi/lh_rs_std.elpi` SHALL map each Charon item path of an opaque `std` function to its contract, one clause per contract headed by the Rust path. An opaque call with no mapping SHALL stop the proof with an error naming the path, the caller and the span.

#### Scenario: Missing contract is reported
- **WHEN** `lh_rs_wp` meets a call to `core::option::Option::<T>::expect`, which has no contract
- **THEN** it fails with `no assumed contract for core::option::Option::<T>::expect`, naming the calling function, the span and `rust/docs/std.md#adding`

### Requirement: Conformance against real std
For each contract, `rust/tests/std-conformance/` SHALL call the `std` function on at least 200 seeded inputs, natively and under `cargo miri test`, record the events as JSON, and check every event with `#lh_rs_check_events`. On a failed event the real `std` wins: the contract is fixed, and the event is kept as a regression.

#### Scenario: Vec::pop events pass
- **WHEN** conformance runs `Vec::<u32>::pop` on 200 seeded vectors (lengths 0 to 4, values `0..3` and the `u32` boundaries)
- **THEN** every event satisfies `Std.Vec.pop.check`, the report gives the count, and it does not claim the contract is complete

#### Scenario: Real std wins over a wrong contract
- **WHEN** a draft `Vec.pop` contract says the result is always `Some _`
- **THEN** the event for the empty vector fails with `std conformance: Std.Vec.pop fails on event #0 … the real std wins; fix the contract`
- **AND** the fix changes `Std/Vec.lean`, not the harness, and keeps `events/regressions/vec_pop_empty.json`

### Requirement: Assumption report
The command `#lh_rs_assumptions <theorem>` SHALL print the contracts in the theorem's `ext`, with Rust paths and toolchain. Every case-study `REPORT.md` and the R4 `CHANGELOG.md` entry SHALL include this list. Reports SHALL state that theorems are about the Rust image under λHoare's semantics, conformance-tested against `rustc` and Miri.

#### Scenario: Assumptions of push2
- **WHEN** `#lh_rs_assumptions push2_holds` runs under `#guard_msgs`
- **THEN** it prints `assumed: LambdaHoare.Rust.Std.Vec.push u32 (alloc::vec::Vec::<u32>::push, rustc <pinned>)` and nothing else

### Requirement: Crate case studies
The project SHALL verify two or three published crates that meet the selection criteria of the R4 design. For each `pub` function it SHALL record `FnHolds` with its contracts and `ext`, or a reason why the function is not done. The results SHALL be in `rust/case-studies/<crate>/REPORT.md` and `bench/results/R4.json`.

#### Scenario: adler32 update is panic-free and computes one Adler-32 step
- **WHEN** `RollingAdler32::update(byte)` of `adler32` 1.2.0 is given a contract for a state with `a, b < 65521`: `a' = (a + byte) mod 65521` and `b' = (b + a') mod 65521`
- **THEN** `update_holds : FnHolds ext … update.spec` is accepted, with `ext` holding only the `<u32 as From<u8>>::from` contract
- **AND** `#print axioms update_holds` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Unsupported function is reported, not hidden
- **WHEN** a case-study `pub` function takes `&dyn Hasher`
- **THEN** `REPORT.md` lists it as `not done: FnOperand::Dynamic is outside R1`, and the crate's function counts include it

### Requirement: Contracts on shared references
The contract library SHALL cover `Vec::len`, `Vec::is_empty`, `Option::is_some`, `Option::is_none`, `Result::is_ok` and `Result::is_err`, each stating its result from the value behind the `&` argument, with the same `_sat`, `check`, `check_iff`, path clause and conformance test as the other contracts.

#### Scenario: is_some in a proof
- **WHEN** `lh_rs_wp` is run on `fn has(o: &Option<u32>) -> bool { o.is_some() }` with a contract that the result is `true` exactly for `Some _`, and `ext` built by `std_ext%`
- **THEN** the theorem is accepted, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Events of Vec::len pass
- **WHEN** `scripts/run-std-conformance.py` records `Vec::<u32>::len` on 200 seeded vectors, natively and under Miri
- **THEN** every event satisfies `Std.Vec.len.check`, and an event with the length changed by one does not
