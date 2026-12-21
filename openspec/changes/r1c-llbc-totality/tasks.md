## 1. Loop-free totality

- [ ] 1.1 `exec?_loopfree_total` in `rust/LambdaHoareRust/ExecFacts.lean`. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Exec is total on loop-free code]]`

## 2. Expression totality

- [ ] 2.1 Try `#total` on `eval_op`, `eval_rv`, `locate`/`acc` and `write` without changing the trusted export; record which ones lean-elpi accepts
- [ ] 2.2 `rust/LambdaHoareRust/Totality.lean`: hand proofs for the rest, among them `eval_rvalue_total`. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]`

## 3. Tests and docs

- [ ] 3.1 Missing-fault-rule mutation test in `scripts/test-check-rs-mirror.py`, with `# @tg: verifies::` on it
- [ ] 3.2 `rust/tests/Axioms.lean` entries for every new theorem, with `-- @tg: verifies::` lines
- [ ] 3.3 `tg.md/changes.md` R1c section, `CHANGELOG.md`
- [ ] 3.4 `lake build && lake test` in `rust/`, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace rs-semantics --gaps`
