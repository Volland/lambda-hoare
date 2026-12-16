## 1. Before code

- [ ] 1.1 Read M3's shared proof machinery (side-condition collection, candidate backtracking, residual tactic) and S3's kernel timings; reuse its ELPI modules rather than copying them
- [ ] 1.2 Record D-R3.1 to D-R3.4 as `type: Decision` sections in `tg.md/decisions.md` with `motivated_by::` edges as in the design. Add to [[decisions#Certificates are LHL Annots in Lean files]] a note on the Track B type `RsAnnots`.

## 2. Lean: evaluators and rules

- [ ] 2.1 `rust/LambdaHoareRust/Proof/Eval.lean`: `readPlace?`, `writePlace?`, `endLoan?`, `evalOperand?`, `evalRvalue?` by structural recursion; `-- @tg: implements:: [[openspec:rs-proof#Evaluators agree with the relations]]`
- [ ] 2.2 Iff lemmas against `Llbc.ReadPlace`, `WritePlace`, `EndLoan`, `EvalRvalue` (half a day each for the last two)
- [ ] 2.3 `rust/LambdaHoareRust/Proof/Wp.lean`: `onOk`, `onLoop`, `Contracts`, `Valid`, `FnProvable`, `Wp`, `WpBlock`; `-- @tg: implements:: [[openspec:rs-proof#WP rules over LLBC]]`
- [ ] 2.4 `Proof/WpSound.lean`: inversion lemmas for `Exec`; soundness of `assign`, `assert_ok`, `nop`/`storage`/`drop`, `cons`
- [ ] 2.5 Soundness of `switch_hit`, `switch_fallback`, `break`, `continue`, `ret`
- [ ] 2.6 Soundness of `loop` (by induction on the `Exec` derivation of the loop)
- [ ] 2.7 Soundness of `call` (with `Valid`, recursion) and `opaque` (with `TraceOk`); `fnProvable_holds`; `-- @tg: implements:: [[openspec:rs-proof#Soundness against the export]]`
- [ ] 2.8 `rust/LambdaHoareRust/Cert.lean`: `RsInv`, `FnAnn`, `RsAnnots`, `RsCandidates`, view helpers `LocalIs`, `DerefIs`, `ArrayAt`, and pre-order numbering; `-- @tg: implements:: [[openspec:rs-proof#Rust certificates]]`

## 3. ELPI proof builder

- [ ] 3.1 `rust/elpi/lh_rs_proof.elpi`: `pred` declarations; eigenstate construction from R2 images (concrete shape, symbolic payloads)
- [ ] 3.2 Clauses for `WpBlock.cons`/`nil`, `Wp.assign`, `Wp.assert_ok`, `Wp.nop`/`storage`/`drop`, with `M` by pattern unification; `% @tg: implements:: [[openspec:rs-proof#Proof terms built in ELPI]]`
- [ ] 3.3 Clauses for `switch_*`, `loop` (invariant from the certificate by pre-order index), `break`, `continue`, `ret`
- [ ] 3.4 Clauses for `call` (contract from `Γ`, fresh exit views) and `opaque` (the callee's contract in `ext`; no premise for `o_env`)
- [ ] 3.4a Opaque-call tests: `-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#No contract, no rule]]`, `-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#A contract that admits panics blocks the proof]]`
- [ ] 3.5 Candidate backtracking with depth and time budget, and failure reports; `% @tg: implements:: [[openspec:rs-proof#Certificate search]]`

## 4. Tactic

- [ ] 4.1 `rust/LambdaHoareRust/Proof/Tactic.lean`: `lh_rs_wp cert := c`, residual goals `all_goals (first | omega | simp_all | decide)`, structured errors `{rule, goal, cert_entry, doc}`; `-- @tg: implements:: [[openspec:rs-proof#lh_rs_wp tactic]]`
- [ ] 4.2 `scripts/check-rs-mirror.py --proof`: `Wp` constructors against R1 statement forms and against `lh_rs_proof.elpi` headers

## 5. Certificates and examples

- [ ] 5.1 Add `mid` and `max_index` (with specs) to `rust/examples/s5`; regenerate images with `cargo lh translate`
- [ ] 5.2 `rust/certs/{get,get_or_zero,incr,mid,sum_slice,max_index}.lean`; candidate file for `max_index`

## 6. Tests

- [ ] 6.1 `# @tg: verifies:: [[openspec:rs-proof#WP rules over LLBC#One rule per statement form]]` (mirror script test)
- [ ] 6.2 `-- @tg: verifies:: [[openspec:rs-proof#Soundness against the export#Soundness is axiom-clean]]`
- [ ] 6.3 `rust/tests/Proof/Eval.lean`: `-- @tg: verifies:: [[openspec:rs-proof#Evaluators agree with the relations#Evaluation fact closes by rfl]]`, `-- @tg: verifies:: [[openspec:rs-proof#Evaluators agree with the relations#Evaluator lemmas are axiom-clean]]`
- [ ] 6.4 `-- @tg: verifies:: [[openspec:rs-proof#Rust certificates#Certificate of sum_slice has one invariant]]`
- [ ] 6.5 `-- @tg: verifies:: [[openspec:rs-proof#Proof terms built in ELPI#No intermediate assertion in any certificate]]`, `# @tg: verifies:: [[openspec:rs-proof#Proof terms built in ELPI#Clause coverage]]`
- [ ] 6.6 `rust/tests/Proof/Examples.lean`: `-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#incr is proved]]`, `-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Overflow is not provable away]]` (`#guard_msgs` on the error), `-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Six example functions are proved]]`
- [ ] 6.7 `-- @tg: verifies:: [[openspec:rs-proof#Certificate search#Second candidate invariant succeeds]]`, `-- @tg: verifies:: [[openspec:rs-proof#Certificate search#No candidate works]]`
- [ ] 6.8 `rust/tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for `Wp.sound`, `WpBlock.sound`, `fnProvable_holds`, every evaluator iff lemma and the six `*_holds` theorems

## 7. Docs and graph

- [ ] 7.1 `rust/docs/proof.md`: rules, the certificate format, view helpers, a worked `sum_slice` invariant, and error anchors (`#assert`, `#loop-guard`, `#call-pre`)
- [ ] 7.2 Add a `tg.md/rust-proof.md` section explaining `rs-proof`, with `openspec: [rs-proof]` in its frontmatter
- [ ] 7.3 Update `changes#R3 — Rust proof rules` in `tg.md/changes.md`: status `applied`, `cites::` edges for the decisions realized, including D-R3.x
- [ ] 7.4 Record the measurements in `bench/results/R3.json`

## 8. Validation

- [ ] 8.1 `lake build` and `lake test` in `rust/` and at the root; `lake env lean` on each new file alone, in seconds
- [ ] 8.2 `python3 -I scripts/check-rs-mirror.py --proof`; `cargo test` and `cargo clippy -- -D warnings` in `rust/crates`
- [ ] 8.3 `openspec validate r3-rust-proof-rules --strict`, `tg check`, `tg ontology check`, `tg trace rs-proof --gaps`; close every gap
- [ ] 8.4 `CHANGELOG.md` entry: rules, soundness, the six theorems with the axiom audit output, and measurements
