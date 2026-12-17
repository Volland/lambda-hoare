## 1. Determinism and exec?

- [ ] 1.1 `scripts/gen-exec-facts.py`: per judgment family, the input and output positions from the clauses, and the uniqueness statements
- [ ] 1.2 `rust/LambdaHoareRust/ExecFacts.lean`: `exec_deterministic` and the uniqueness lemmas it uses, axiom-clean. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]`
- [ ] 1.3 `exec?`, `exec?_sound` and `exec?_loopfree_total`

## 2. Totality

- [ ] 2.1 Try `#total` on `eval_op`, `eval_rv`, `locate`/`acc` and `write`; record which ones lean-elpi accepts
- [ ] 2.2 `rust/LambdaHoareRust/Totality.lean`: hand proofs for the rest, among them `eval_rvalue_total`. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]`

## 3. Statement theorems

- [ ] 3.1 `Safe` for `get` on `[1, 2]` with `i = 1`, from `exec_deterministic` and the certified run
- [ ] 3.2 `push2_holds : FnHolds vecPushExt push2 0 push2Spec`, covering the empty and mismatched traces through `o_env`

## 4. Tests and docs

- [ ] 4.1 `-- @tg: verifies::` lines for each scenario: unmatched break, determinism axioms, totality axioms, missing fault rule (a mutation test in `scripts/test-check-rs-mirror.py`), `Safe` for `get`, and `push2_holds`
- [ ] 4.2 `rust/tests/Axioms.lean` entries for every new theorem
- [ ] 4.3 `tg.md/changes.md` R1b section, `CHANGELOG.md`, `bench/results/R1b.json` (elaboration time per group)
- [ ] 4.4 `lake build && lake test` in `rust/`, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace rs-semantics --gaps`
