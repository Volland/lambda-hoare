## Why

R1b proved determinism of `Exec` and gave a sound, proof-carrying `exec?`. The owner chose
(2026-12-18) to move totality out of R1b into this change. Totality is what turns a missing
derivation into a visible failure: without it, a missing `exec` clause or fault rule is silent.
That is the point of [[decisions#Stuck states are faults]].

Track B, after R1b. It can run after R3 and R4, or straight after R1b. It adds no trusted code.

## What Changes

- `exec?_loopfree_total` in `rust/LambdaHoareRust/ExecFacts.lean`: a statement with no loop and
  no call reaches `some o` at a fuel bounded by its depth.
- `rust/LambdaHoareRust/Totality.lean`: totality of `eval_operand`, `eval_rvalue`, `read_place`
  and `write_place`. Each comes from lean-elpi's `#total` where its coverage checker accepts the
  family without a change to the trusted export, and is proved by hand otherwise.
- A mutation test: removing a fault rule breaks a totality theorem.

## Capabilities

### Modified Capabilities
- `rs-semantics`: adds "Exec is total on loop-free code" and "Totality of expression judgments".

## Decisions

- [[decisions#Stuck states are faults]]: totality is how a missing rule is caught.

## Impact

- Requirements added: [[openspec:rs-semantics#Exec is total on loop-free code]] and
  [[openspec:rs-semantics#Totality of expression judgments]].
- Code: `rust/LambdaHoareRust/ExecFacts.lean`, `rust/LambdaHoareRust/Totality.lean`,
  `scripts/test-check-rs-mirror.py` and `rust/tests/Axioms.lean`.
