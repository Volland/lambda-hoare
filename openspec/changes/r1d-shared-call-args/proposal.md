## Why

A contract for a `std` function that takes `&` cannot say anything today. An opaque call matches the trace event against the raw argument `v_sborrow L P`, a loan and a path, and `Statement.lean`'s `Contract` sees only that. So `Vec::is_empty`, `Option::is_some` and others have no contract, and R4 moved them here ([[decisions#Contracts for functions on shared references wait]]).

Track B, after R4. **Trust base touched: yes.** It changes one rule of `rust/elpi/lh_rs_sig.elpi` and adds one helper judgment, so the export `Llbc.lean` changes. It needs the owner's review before any task starts. `Statement.lean` does not change.

## What Changes

- `fcall_opaque` matches the event against the arguments' *views*: a top-level `&` argument is replaced by the value it points to. Other arguments are unchanged.
- A new judgment `cargs As S R` computes the views, or the fault of reading through a `&` whose value is gone.
- Contracts for `Vec::len`, `Vec::is_empty`, `Option::is_some`, `Option::is_none`, `Result::is_ok` and `Result::is_err`, with conformance.
- `rs-conformance` runs again on every image, since the trusted semantics changed.

## Capabilities

### Modified Capabilities
- `rs-semantics`: adds "Argument views of opaque calls". It defines the views that "Opaque calls read a trace" already names.
- `rs-std-contracts`: adds "Contracts on shared references".

## Decisions

- [[decisions#Contracts for functions on shared references wait]]
- [[decisions#Calls without a body read an external trace]]
- [[decisions#Safe Rust with std as contract hypotheses]]

design.md proposes one decision: event arguments show the value behind a `&`.

## Impact

- Requirements added: [[openspec:rs-semantics#Argument views of opaque calls]] and [[openspec:rs-std-contracts#Contracts on shared references]].
- Code: `rust/elpi/lh_rs_sig.elpi`, the export `rust/LambdaHoareRust/Llbc.lean`, the generated `ExecFacts.lean`, `ExecFn.lean`, `Totality.lean`, `Proof/`, `Std/`, `rust/elpi/lh_rs_std.elpi`, `rust/tests/std-conformance/`.
- Existing theorems: the 19 contracts take no `&`, so their events do not change. Every proof is rebuilt.

## Out of scope

Functions that *return* a borrow: `Index::index` (by position or range), `Deref::deref`, `slice::iter`, `Iterator::next`. An event has no form for a borrow into an argument, and a range needs a new path step. **So this change does not verify `adler32`'s main loop**; that needs a second change after this one.
