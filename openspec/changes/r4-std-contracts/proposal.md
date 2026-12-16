## Why

Real crates call `std`: `Vec::push`, indexing through `Index`, `Option::unwrap`, `checked_add`, slice iterators. Their bodies use `unsafe` or intrinsics, so Track B does not verify them. [[decisions#Safe Rust with std as contract hypotheses]] makes them *assumed contracts*: hypotheses in the theorem statement, never axioms. A wrong assumed contract makes a theorem vacuous or misleading. R4 therefore builds one reviewed library of them, tests each against the real `std`, shows each is satisfiable, and lists them in every report. It then verifies two or three real safe crates end to end.

Track B, milestone **R4**. Depends on `r3-rust-proof-rules` (the `Wp.opaque` rule and `lh_rs_wp`), `r2-rust-translator` (images, names and specs) and `r1-llbc-semantics` (the trace, `ExtContract`, `TraceOk` and `FnHolds ext`). Spike S5 decides which `std` paths Charon leaves as opaque calls. Trust base touched: none. Assumed contracts are part of each theorem's statement and do not extend the trusted semantics. They are reviewed because they shape what a theorem means.

## What Changes

- `rust/LambdaHoareRust/Std/{Vec,Slice,Option,Result,Int,Cmp,Iter}.lean`: one `ExtContract` per `std` function used. Each has a docstring naming the Rust path, the toolchain version it was checked against, and the conformance file that tests it. Each comes with a satisfiability theorem built from a recorded real event.
- `rust/elpi/lh_rs_std.elpi`: one clause per contract mapping a Charon `item_meta.name` path to its Lean constant. A call to an opaque function with no contract stops with an error naming the path.
- `#lh_rs_assumptions <theorem>`: prints the assumed contracts a theorem's `ext` table holds, with their Rust paths. Reports and `CHANGELOG.md` include this list.
- `rust/tests/std-conformance/`: a Rust harness (stable, `#![forbid(unsafe_code)]`, standard library only, seeded generator) that calls each `std` function on generated inputs natively and under Miri. It records events as JSON. A Lean checker evaluates each contract on every event, and the real `std` wins on disagreement.
- Case studies: two or three published crates that declare `#![forbid(unsafe_code)]` and depend only on `std`, with every `pub` function given a contract and proved (`FnHolds`), or listed as not done with the reason. Results go to `rust/case-studies/<crate>/REPORT.md` and `bench/results/R4.json`.

## Capabilities

### New Capabilities
- `rs-std-contracts`: the assumed-contract library, path mapping, satisfiability, conformance against real `std`, assumption reports and case studies.

## Decisions

- [[decisions#Safe Rust with std as contract hypotheses]]
- [[decisions#Rust scope is real crates]]
- [[decisions#Prusti-style contracts with a Lean escape hatch]]
- [[constraints#Rust semantics is the exported signature]]

design.md proposes three decisions: contracts as data over trace events, with satisfiability witnesses; conformance by recorded events; and case-study selection criteria. Verifying safe `std` bodies instead of assuming them stays deferred.

## Impact

- tg.md: `changes#R4 — std contracts and case studies`, `glossary#Assumed contract`, `decisions#Safe Rust with std as contract hypotheses` (its risk consequence gets the mitigations).
- Requirements added: [[openspec:rs-std-contracts#Assumed contract library]], [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms]], [[openspec:rs-std-contracts#Contracts are satisfiable]], [[openspec:rs-std-contracts#Path mapping]], [[openspec:rs-std-contracts#Conformance against real std]], [[openspec:rs-std-contracts#Assumption report]], [[openspec:rs-std-contracts#Crate case studies]].
- Code: `rust/LambdaHoareRust/Std/`, `rust/elpi/lh_rs_std.elpi`, `rust/tests/std-conformance/`, `rust/case-studies/`.

## Out of scope

Verifying `std` itself, `unsafe` dependencies other than through contracts, trait objects, concurrency (`std::sync`, `std::thread`), I/O, allocation failure (`Vec::push` is assumed not to abort), floats, and strings beyond byte slices. Paper P2 is written after this change, not in it.
