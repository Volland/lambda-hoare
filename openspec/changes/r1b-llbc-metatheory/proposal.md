## Why

R1 built the executable LLBC semantics, its Lean export and the statement file. Five of its spec
scenarios need proofs over the 218-family export rather than certified runs:

- determinism of `Exec`;
- a fuel-indexed `exec?` that is sound, and total on loop-free code;
- totality of the expression judgments;
- `Safe` for a returning function;
- `push2_holds` for every trace.

The owner chose (2026-12-17) to split them into this change so R1 could be archived and R2 could
start. R2 needs only the executable semantics. R3's proof rules need these facts: a rule that
concludes `Safe` must rule out every other outcome.

Track B, after R1, before R3. This change adds no trusted code: every result here is a theorem
over the exported `LambdaHoare.Rust.Llbc` and `Statement.lean`.

## What Changes

- `rust/LambdaHoareRust/ExecFacts.lean` (untrusted, proved): `exec_deterministic`, `exec?`,
  `exec?_sound` and `exec?_loopfree_total`.
- `rust/LambdaHoareRust/Totality.lean`: totality of `eval_operand`, `eval_rvalue`, `read_place` and
  `write_place`. Each comes from lean-elpi's `#total` where its coverage checker accepts the
  family, and is proved by hand otherwise.
- `rust/tests/Semantics.lean`: `Safe` for `get` on `[1, 2]` with `i = 1`, and `push2_holds` under
  the test contract of `vec_push`.
- `rust/tests/Axioms.lean`: an entry for each new theorem.

## Capabilities

### Modified Capabilities
- `rs-semantics`: adds "Exec is deterministic and fuel-adequate" and "Totality of expression
  judgments". It also adds two scenarios to "Safe, TraceOk and FnHolds".

## Decisions

- [[decisions#Stuck states are faults]]: a missing derivation must never stand for a failure,
  and these theorems check that.
- [[decisions#LF premises are written in search order]]: the signature has no `#mode`, so
  determinism is a Lean theorem, not a mode check.

## Impact

- Requirements added: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]] and
  [[openspec:rs-semantics#Totality of expression judgments]].
- Requirement modified: [[openspec:rs-semantics#Safe, TraceOk and FnHolds]] (two scenarios).
- Code: `rust/LambdaHoareRust/ExecFacts.lean`, `rust/LambdaHoareRust/Totality.lean` and
  `rust/tests/`.
