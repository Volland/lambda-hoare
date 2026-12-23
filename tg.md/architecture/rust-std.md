---
type: Concept
openspec: [rs-std-contracts]
---
# Rust std contracts

How a proof about a crate's code uses `std`: a library of assumed contracts, a map from Rust paths to them, tests against the real `std`, and the case studies built on it.

## Contract library

`rust/LambdaHoareRust/Std/` holds 25 contracts for `Vec`, `Option`, `Result`, integers and `cmp`. Each is a function from arguments to answer, with `_sat`, `check` and `check_iff`.

- defines:: [[openspec:rs-std-contracts#Assumed contract library]]
- defines:: [[openspec:rs-std-contracts#Contracts are satisfiable]]
- defines:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms]]

The shape is [[decisions#Contracts are data over trace events]]. `rust/tests/NoAxioms.lean` walks the environment and finds no axiom in the sub-package. `rust/docs/std.md` lists the contracts, how to add one, and the review checklist, which only a person ticks: so far only the agent has reviewed them.

## Path mapping

`cargo lh translate` records each opaque call with its path, caller and span. `lh_rs_std.elpi` has one clause per contract, and `std_ext%` builds a theorem's `ext` from them.

- defines:: [[openspec:rs-std-contracts#Path mapping]]
- defines:: [[openspec:rs-std-contracts#Assumption report]]

The map is untrusted: a wrong clause changes the `ext` in the theorem's statement, which `#lh_rs_assumptions` prints.

## Functions without a contract

A `std` function that returns a borrow has no contract: slice iterators, range indexing, `Deref::deref`. A trace event has no form for a borrow into an argument.

Giving it one means changing the trusted signature again: [[decisions#Contracts for functions on shared references wait]]. Until then the main loop of `adler32` stays out of reach. The loop of `adler2` is refused earlier, by the translator.

## Contracts on shared arguments

`Vec::len`, `Vec::is_empty`, `Option::is_some`, `is_none`, `Result::is_ok` and `is_err` state their answer from the value behind `&self`.

- defines:: [[openspec:rs-std-contracts#Contracts on shared references]]
- defines:: [[openspec:rs-semantics#Argument views of opaque calls]]

This rests on [[decisions#Event arguments show the value behind a shared borrow]]. `rust/tests/StdLib/Shared.lean` uses all six in proofs.

## Std conformance

`scripts/run-std-conformance.py` records 200 seeded calls per contract and type, natively and under Miri, and Lean decides each event.

- defines:: [[openspec:rs-std-contracts#Conformance against real std]]

The reasons are in [[decisions#std conformance by recorded events]]. Passing is evidence on those inputs, not a proof that a contract is right or complete.

## Case studies

`rust/case-studies/` holds `adler32` and `adler2`, unchanged, with one `REPORT.md` each that lists every public function as proved or not done.

- defines:: [[openspec:rs-std-contracts#Crate case studies]]

The choice is [[decisions#Case studies are adler2 and adler32]]. 8 of 14 public functions are proved. The proof of `remove` needed a bound that shows a bug in the published `adler32`.
