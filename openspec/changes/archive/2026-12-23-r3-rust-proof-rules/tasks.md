## 1. Before code

- [x] 1.1 Read M3's shared proof machinery (side-condition collection, candidate backtracking, residual tactic) and S3's kernel timings; reuse its ELPI modules rather than copying them
- [x] 1.2 Record D-R3.1, D-R3.3 and the route's amended D-R3.2 and D-R3.4 as `type: Decision` sections in `tg.md/decisions.md` with `motivated_by::` edges as in the design, and the owner's decision *Generated preconditions carry the argument types*. Add to [[decisions#Certificates are LHL Annots in Lean files]] a note on the Track B type `RsAnnots`.
- [x] 1.3 Port the first R3 run's work in progress (`06f98c8`..`7e49f77` on main); amend the design, the delta specs (`rs-proof`, `rs-semantics` *Statement file*, `rs-contracts`) and these tasks to its route, by the owner's decision of 2026-12-21

## 2. Lean: rules and soundness

- [x] 2.1 `Statement.lean`: `Ty`, `ArgTy`, `Val.HasTy`, `ArgsTy`, `Bits.len`, `Ity.width`, `Val.sumNat` (owner-reviewed trust-base extension, at most 220 lines); the translator writes `ArgsTy` into every generated `pre`
- [x] 2.2 `rust/LambdaHoareRust/Proof/Wp.lean`: `Good`, `onOk`, `onLoop`, `CallSpec`, `Contracts`, `Valid`, `Wp`, `WpCases`, premises over the exported relations; `-- @tg: implements:: [[openspec:rs-proof#WP rules over LLBC]]`
- [x] 2.3 `Proof/WpSound.lean`: `Wp.sound` for every rule (loop by induction on `Exec`, call with `Valid`, `call_rel` with `TraceOk`), `FnProvable`, `fnProvable_holds`; `-- @tg: implements:: [[openspec:rs-proof#Soundness against the export]]`
- [x] 2.4 `Proof/Inv.lean` (`rs_inv`), `Proof/Arith.lean`, `Proof/Div.lean`, `Proof/ArithTac.lean` (`rs_arith`), `Proof/Index.lean`: symbolic inversion with the bit-arithmetic judgments kept and their forward facts; `-- @tg: implements:: [[openspec:rs-proof#Relational premises inverted symbolically]]`
- [x] 2.5 `rust/LambdaHoareRust/Proof/Cert.lean`: `RsInv`, `FnAnn`, `RsAnnots`, `RsCandidates`, view helpers, pre-order numbering; `-- @tg: implements:: [[openspec:rs-proof#Rust certificates]]`

## 3. ELPI planner

- [x] 3.1 `rust/elpi/lh_rs_proof.elpi`: one clause per `Wp`/`WpCases` constructor answering a plan, loops numbered in pre-order; `% @tg: implements:: [[openspec:rs-proof#Proof plans built in ELPI]]`
- [x] 3.2 Opaque-call tests: `-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#No contract, no rule]]`, `-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#A contract that admits panics blocks the proof]]`
- [x] 3.3 Candidate backtracking with depth and time budget, and failure reports; `% @tg: implements:: [[openspec:rs-proof#Certificate search]]`

## 4. Tactic

- [x] 4.1 `Proof/Tactic.lean`, `Proof/Plan.lean`: `lh_rs_wp` runs the plan, `M` by unification at `Wp.seq`, premises by `rs_inv`/`rs_arith`, typed argument splits, outcomes judged by the spec; `-- @tg: implements:: [[openspec:rs-proof#lh_rs_wp tactic]]`
- [x] 4.2 `Wp.loop` in the tactic: the invariant from the certificate by pre-order index; `lh_rs_wp cert := c`; structured errors naming the rule, the statement and the certificate entry (done 2026-12-23: the invariant is framed by a dry run of the body, its leaves closed by `rs_arith`, `rs_inst` and the view helpers' step lemmas, proofs sealed as auxiliary theorems per statement)
- [x] 4.3 `scripts/check-rs-mirror.py --proof`: `Wp` constructors against `exec`'s statement forms and against `lh_rs_proof.elpi` headers

## 5. Certificates and examples

- [x] 5.1 Add `mid` and `max_index` (with specs) to `rust/examples/s5`; regenerate images with `cargo lh translate`
- [x] 5.2 `rust/certs/{sum_slice,max_index}.lean` (loop invariants); candidate file for `max_index` (`sum_slice` and `max_index` done 2026-12-22, library `RustCerts`; the candidates are `max_index.candidates` in the same file, 2026-12-23)

## 6. Tests

- [x] 6.1 `incr`, `get_or_zero`, `mid` proved by `lh_rs_wp` (`rust/tests/Proof/Examples.lean`)
- [x] 6.2 `get` (done 2026-12-21, after the owner's slice-length bound in `Val.HasTy`), `sum_slice` and `max_index` (done 2026-12-22, `rust/tests/Proof/Loops.lean`) proved; `-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Six example functions are proved]]`
- [x] 6.3 `-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Overflow is not provable away]]` (`#guard_msgs` on the error)
- [x] 6.4 `# @tg: verifies:: [[openspec:rs-proof#WP rules over LLBC#One rule per statement form]]` (mirror script test); `# @tg: verifies:: [[openspec:rs-proof#Proof plans built in ELPI#Clause coverage]]`
- [x] 6.5 `-- @tg: verifies:: [[openspec:rs-proof#Relational premises inverted symbolically#A symbolic addition is inverted]]`, `-- @tg: verifies:: [[openspec:rs-proof#Relational premises inverted symbolically#Arithmetic facts are axiom-clean]]` (`rust/tests/Proof/Facts.lean`, `rust/tests/Axioms.lean`; done 2026-12-23)
- [x] 6.6 `-- @tg: verifies:: [[openspec:rs-proof#Rust certificates#Certificate of sum_slice has one invariant]]`, `-- @tg: verifies:: [[openspec:rs-proof#Proof plans built in ELPI#No intermediate assertion in any certificate]]`
- [x] 6.7 `-- @tg: verifies:: [[openspec:rs-proof#Certificate search#Second candidate invariant succeeds]]`, `-- @tg: verifies:: [[openspec:rs-proof#Certificate search#No candidate works]]`
- [x] 6.8 `rust/tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for `Wp.sound`, `fnProvable_holds`, the arithmetic facts and the six `*_holds` theorems; `-- @tg: verifies:: [[openspec:rs-proof#Soundness against the export#Soundness is axiom-clean]]`

## 7. Docs and graph

- [x] 7.1 `rust/docs/proof.md`: rules, the plan, the certificate format, view helpers, a worked `sum_slice` invariant, and error anchors
- [x] 7.2 Add a `tg.md/architecture/rust-proof.md` section explaining `rs-proof`, with `openspec: [rs-proof]` in its frontmatter
- [x] 7.3 Update `changes#R3 — Rust proof rules` in `tg.md/changes.md` with `cites::` edges for the decisions realized
- [x] 7.4 Record the measurements in `bench/results/R3.json`

## 8. Validation

- [x] 8.1 `lake build` and `lake test` in `rust/` and at the root
- [x] 8.2 `python3 -I scripts/check-rs-mirror.py --proof`; `cargo test` and `cargo clippy -- -D warnings` in `rust/`
- [x] 8.3 `openspec validate r3-rust-proof-rules --strict`, `tg check`, `tg ontology check`, `tg trace rs-proof --gaps`; close every gap
- [x] 8.4 `CHANGELOG.md` entry: rules, soundness, the six theorems with the axiom audit output, and measurements
