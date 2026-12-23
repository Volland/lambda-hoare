## 1. Loop-free totality

- [x] 1.1 `exec?_loopfree_total` in `rust/LambdaHoareRust/Totality.lean` (planned for `ExecFacts.lean`; it rests on the expression theorems there). Annotate `-- @tg: implements:: [[openspec:rs-semantics#Exec is total on loop-free code]]`

## 2. Expression totality

- [x] 2.1 Try `#total` on `eval_op`, `eval_rv`, `locate`/`acc` and `write` without changing the trusted export; record which ones lean-elpi accepts
- [x] 2.2 `rust/LambdaHoareRust/Totality.lean`: hand proofs for the rest, among them `eval_rvalue_total`. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]`

## 3. Tests and docs

- [x] 3.1 Missing-fault-rule mutation test in `scripts/test-check-rs-mirror.py`, with `# @tg: verifies::` on it
- [x] 3.2 `rust/tests/Axioms.lean` entries for every new theorem, with `-- @tg: verifies::` lines
- [x] 3.3 `tg.md/changes.md` R1c section, `CHANGELOG.md`
- [x] 3.4 `lake build && lake test` in `rust/`, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace rs-semantics --gaps`
