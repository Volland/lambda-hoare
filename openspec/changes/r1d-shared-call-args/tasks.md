## 1. Before code

- [ ] 1.1 The owner decides the open question of the design: this change alone, or together with returned borrows
- [ ] 1.2 Record D-R1d.1 as a `type: Decision` section in `tg.md/decisions.md` with `motivated_by::` edges

## 2. Trusted rules (stop for review)

- [ ] 2.1 `cargs` and the changed `fcall_opaque` in `rust/elpi/lh_rs_sig.elpi`, one clause per rule with its header; `% @tg: implements:: [[openspec:rs-semantics#Argument views of opaque calls]]`
- [ ] 2.2 Regenerate the export `rust/LambdaHoareRust/Llbc.lean`; show the diff of both files to the owner
- [ ] 2.3 The owner's review of that diff. Nothing below starts before it

## 3. Repair and extend

- [ ] 3.1 `scripts/gen-exec-facts.py`, `ExecFn.lean` and `Totality.lean` for `cargs`; `exec?` stays sound and fuel-adequate
- [ ] 3.2 `Proof/`: the opaque-call lemmas and `lh_rs_wp` evaluate `cargs` on the symbolic state
- [ ] 3.3 Contracts in `Std/Vec.lean`, `Std/Option.lean`, `Std/Result.lean` with `_sat`, `check` and `check_iff`; clauses in `lh_rs_std.elpi`; `-- @tg: implements:: [[openspec:rs-std-contracts#Contracts on shared references]]`

## 4. Tests

- [ ] 4.1 `-- @tg: verifies:: [[openspec:rs-semantics#Argument views of opaque calls#A shared argument shows its value]]`, with the mismatching event
- [ ] 4.2 `-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts on shared references#is_some in a proof]]`, with a fixture in `rust/tests/fixtures/r4`
- [ ] 4.3 `// @tg: verifies:: [[openspec:rs-std-contracts#Contracts on shared references#Events of Vec::len pass]]`, with the changed event as a refuted draft
- [ ] 4.4 `rust/tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for every new theorem
- [ ] 4.5 R1, R2 and case-study conformance again (rustc and Miri): no disagreement

## 5. Docs and validation

- [ ] 5.1 `rust/docs/semantics.md`, `rust/docs/std.md` (library, limits, review checklist), `tg.md/architecture/rust-std.md`, `tg.md/changes.md`
- [ ] 5.2 Proof times of `update`, `remove`, `push2`, `sum_slice` and `max_index` before and after, in `bench/results/R1d.json`
- [ ] 5.3 `lake build`, `lake test`, cargo gates, `python3 scripts/check-mirror.py`, `python3 -I scripts/check-rs-mirror.py`, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace --gaps`; `CHANGELOG.md`
