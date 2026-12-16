## 1. Before code

- [ ] 1.1 Read S5's list of `std` paths that Charon leaves as opaque calls, and the printed form of Charon `Name`s; fix the path strings in the design
- [ ] 1.2 Record D-R4.1 to D-R4.3 as `type: Decision` sections in `tg.md/decisions.md` with `motivated_by::` edges as in the design; add the mitigations to the risk consequence of [[decisions#Safe Rust with std as contract hypotheses]]
- [ ] 1.3 Apply the case-study criteria: inspect `fnv`, a checksum crate such as `adler2`, and one more candidate; record the chosen crates, versions and reasons in `tg.md` before verification starts

## 2. Contract library (Lean)

- [ ] 2.1 `rust/LambdaHoareRust/Std/Model.lean`: `Vals.toList`, `Vals.ofList` and their lemmas, structural
- [ ] 2.2 `Std/Vec.lean`: `new`, `with_capacity`, `push`, `pop`, `len`, `is_empty`, `Index::index`, `IndexMut::index_mut`, `Deref::deref` to slice, each with `check`, `check_iff`, `_sat`; `-- @tg: implements:: [[openspec:rs-std-contracts#Assumed contract library]]`
- [ ] 2.3 `Std/Option.lean`, `Std/Result.lean`: `unwrap`, `is_some`, `is_none`, `unwrap_or`, `ok_or`
- [ ] 2.4 `Std/Int.lean`, `Std/Cmp.lean`: `checked_{add,sub,mul}`, `saturating_{add,sub}`, `abs`, `cmp::{min,max}`
- [ ] 2.5 `Std/Iter.lean`: `slice::Iter::next` and `Range<usize>::next`, over the views the case studies need
- [ ] 2.6 The `ext` builder (`ExtTable.ofList`) that requires a `_sat` theorem for each entry; `-- @tg: implements:: [[openspec:rs-std-contracts#Contracts are satisfiable]]`; `-- @tg: implements:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms]]` on the `FnHolds ext` usage helper
- [ ] 2.7 Human review of every contract (a checklist in `rust/docs/std.md`)

## 3. ELPI and commands

- [ ] 3.1 `rust/elpi/lh_rs_std.elpi`: one clause per contract, headed by the Rust path; missing-contract error; `% @tg: implements:: [[openspec:rs-std-contracts#Path mapping]]`
- [ ] 3.2 Wire `lh_rs_std.elpi` into R3's `Wp.opaque` clause
- [ ] 3.3 `#lh_rs_assumptions <theorem>` in `rust/LambdaHoareRust/Std/Report.lean`; `-- @tg: implements:: [[openspec:rs-std-contracts#Assumption report]]`
- [ ] 3.4 `#lh_rs_check_events <contract> "<file>"` deciding `check` on every recorded event

## 4. Conformance against real std (Rust)

- [ ] 4.1 `rust/tests/std-conformance/` crate: stable, edition 2024, `#![forbid(unsafe_code)]`, standard library only, own seeded generator, sorted-key JSON writer; clippy clean
- [ ] 4.2 One test per contract writing `events/<c>.json`, run natively and with `cargo miri test`; `// @tg: implements:: [[openspec:rs-std-contracts#Conformance against real std]]`
- [ ] 4.3 `scripts/run-std-conformance.py` (stdlib, `python3 -I`) running the harness and the Lean checker, writing `bench/results/R4-std.json`

## 5. Case studies

- [ ] 5.1 Vendor each chosen crate at its pinned version under `rust/case-studies/<crate>/` with `lh.toml` and specs on its `pub` functions (`lh::requires`/`ensures`, `ensures_lean` for folds)
- [ ] 5.2 First crate: certificates and `FnHolds` theorems per function; refusals recorded with reasons; `-- @tg: implements:: [[openspec:rs-std-contracts#Crate case studies]] {confidence: partial}`
- [ ] 5.3 Second crate: as 5.2
- [ ] 5.4 Third crate (if chosen): as 5.2
- [ ] 5.5 R1/R2 conformance on every case-study function (native, Miri, `#lh_rs_run`)
- [ ] 5.6 `REPORT.md` per crate: functions proved and refused, assumed contracts (from `#lh_rs_assumptions`), the semantics and conformance caveat, and measurements

## 6. Tests

- [ ] 6.1 `rust/tests/Std/Contracts.lean`: `-- @tg: verifies:: [[openspec:rs-std-contracts#Assumed contract library#Vec::push contract]]`, `-- @tg: verifies:: [[openspec:rs-std-contracts#Assumed contract library#Option::unwrap contract]]`
- [ ] 6.2 `-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms#Axiom audit of a case-study theorem]]` (plus `rust/tests/NoAxioms.lean`, an environment walk for `axiom` declarations)
- [ ] 6.3 `-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are satisfiable#push is satisfiable]]`, `-- @tg: verifies:: [[openspec:rs-std-contracts#Contracts are satisfiable#Unsatisfiable contract is rejected]]` (`#guard_msgs` on the builder error)
- [ ] 6.4 `-- @tg: verifies:: [[openspec:rs-std-contracts#Path mapping#Missing contract is reported]]`
- [ ] 6.5 `// @tg: verifies:: [[openspec:rs-std-contracts#Conformance against real std#Vec::pop events pass]]`, `// @tg: verifies:: [[openspec:rs-std-contracts#Conformance against real std#Real std wins over a wrong contract]]` (draft-contract fixture)
- [ ] 6.6 `-- @tg: verifies:: [[openspec:rs-std-contracts#Assumption report#Assumptions of push2]]`
- [ ] 6.7 `-- @tg: verifies:: [[openspec:rs-std-contracts#Crate case studies#fnv write is panic-free and computes FNV-1a]]` (or the equivalent function of the crate chosen in 1.3), `-- @tg: verifies:: [[openspec:rs-std-contracts#Crate case studies#Unsupported function is reported, not hidden]]`
- [ ] 6.8 `rust/tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for every `_sat`, `check_iff` and case-study theorem

## 7. Docs and graph

- [ ] 7.1 `rust/docs/std.md`: how to add a contract (path, model, `check`, `_sat`, conformance test, review), with error anchors (`#adding`)
- [ ] 7.2 Add a `tg.md/rust-std.md` section explaining `rs-std-contracts` and listing the contract library, with `openspec: [rs-std-contracts]` in its frontmatter
- [ ] 7.3 Update `changes#R4 — std contracts and case studies` in `tg.md/changes.md`: status `applied`, `cites::` edges for the decisions realized, including D-R4.x
- [ ] 7.4 Record the measurements in `bench/results/R4.json`

## 8. Validation

- [ ] 8.1 `lake build` and `lake test` in `rust/` and at the root; `lake env lean` on each contract file alone, in seconds
- [ ] 8.2 `cargo fmt --check`, `cargo clippy -- -D warnings`, `cargo test`, `cargo miri test` in `rust/tests/std-conformance` and each case-study crate; `python3 -I scripts/run-std-conformance.py --seed 0`
- [ ] 8.3 `openspec validate r4-std-contracts --strict`, `tg check`, `tg ontology check`, `tg trace rs-std-contracts --gaps`; close every gap
- [ ] 8.4 `CHANGELOG.md` entry: contracts added (with `#lh_rs_assumptions` lists), conformance counts, case-study results and refusals, and the axiom audit output
