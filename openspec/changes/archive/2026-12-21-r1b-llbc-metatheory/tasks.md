## 1. Determinism and exec?

- [x] 1.1 `scripts/gen-exec-facts.py`: per judgment family, the input and output positions from the clauses, and the uniqueness statements
- [x] 1.2 `rust/LambdaHoareRust/ExecFacts.lean`: `exec_deterministic` and the uniqueness lemmas it uses, axiom-clean. Annotate `-- @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]`
- [x] 1.3 `exec?` (from the generated proof-carrying interpreter `ExecFn.lean`) and `exec?_sound`

## 2. Totality

- [x] 2.1 Moved to R1c (owner, 2026-12-18): `exec?_loopfree_total`, totality of the expression judgments, the missing-fault-rule mutation test

## 3. Statement theorems

- [x] 3.1 `Safe` for `get` on `[1, 2]` with `i = 1`, from `exec_deterministic` and the certified run
- [x] 3.2 `push2_holds : FnHolds vecPushExt push2 0 push2Spec` with the `Vec<u32>` precondition (owner, 2026-12-18), covering the empty and mismatched traces through `o_env`

## 4. Tests and docs

- [x] 4.1 `-- @tg: verifies::` lines for each scenario: unmatched break, determinism axioms, `Safe` for `get`, and `push2_holds`
- [x] 4.2 `rust/tests/Axioms.lean` entries for every new theorem
- [x] 4.3 `tg.md/changes.md` R1b section, `CHANGELOG.md`, `bench/results/R1b.json` (elaboration time of `Det.lean` and `ExecFn.lean`)
- [x] 4.4 `lake build && lake test` in `rust/`, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace rs-semantics --gaps`

Completion note (2026-12-18): modes from a groundness analysis (224 judgments, 203 with outputs);
uniqueness by the export's recursors (`det_rec`) and `det_tac`, not structural recursion (which
failed in the kernel). `exec?` is a generated proof-carrying interpreter (`ExecFn.lean`), so
`exec?_sound` is immediate. Totality moved to R1c and push2's precondition was narrowed to
`Vec<u32>`, both by the owner's decision; the counterexample is a regression note in
`rust/tests/Semantics.lean`.
