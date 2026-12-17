## 1. Decisions and setup

- [ ] 1.1 Record *RG certificates as a λHoare Lean structure* and *Atomic bodies proved by the WP proof layer* in tg.md/decisions.md (`type: Decision`, `<option>` elements, `motivated_by::` edges as in design.md)
- [x] 1.2 Import `LHLConc.RG`, `LHLConc.Scope.RG` and `LHLConc.Programs.ParallelQuickSortRG` in one scratch file; list the `Triple.*` rules with file and line

## 2. Certificates and proof terms

- [x] 2.1 `LambdaHoare/Conc/Cert.lean`: `RGCert` structure and its reflection; annotate with `-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee certificate]]`
- [ ] 2.2 `elpi/lh_conc_rg.elpi`: one clause per `Triple.*` rule (`RG/Rules.lean`, `RG/Par.lean`, `RG/Call.lean`), headed with file and line; `seq`'s `M` as a unification variable with certificate cuts
- [ ] 2.3 Atomic bodies: `AtomicPost.of_wp` with `lh_wp` derivations of the body
- [ ] 2.4 Residual goals: `Stable.*` and `Guar.*` lemmas, `omega`, `simp only`, certificate hint lemmas; never unfold `Triple`, `SafeN`, `StepSafe`
- [x] 2.5 `lh_rg` tactic in `LambdaHoare/Conc/RG.lean` with structured errors (rule, goal, certificate field, doc); annotate with `-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee proof terms]]`

Progress note (2.2): clauses exist for `seq` (cut, loop invariant, or weakest precondition fixed by
unification), `ite`, `whileDo`, `par`, `atomic`, `await` and every basic command; `Triple.call`,
`lcall` and non-empty contract tables are still to do. Finding: for `Locked` the weakest
precondition of the rest of a thread is not stable (with `holder = none` the other thread may take
the lock), so `tests/ConcRG.lean` proves `Locked` with the two lock-holding cuts per thread that
LHL's `thread_rg` also writes; the scenario *Lock with a ghost* stays open, pending the human.

Progress note (3.1, 3.3): `parallelQuickSort_rg` is proved by `lh_rg` (axioms: propext,
Classical.choice, Quot.sound). The certificate's library is Meta's reference lines 17–1021
(procedure bodies, threads, `Γ_valid`, `join`); `lh_rg` applies `main`'s `ite` and `seq` rules and
closes `Valid` and the entry, and the certificate's `uses` give the partition call, the fork and
the `n ≤ 1` branch. `lh_rg_export` (`LambdaHoare/Conc/Export.lean`) exports it; LHL's grader
returns `pass` with every check (compiled, theorem, kernel, statement, axioms, clean, layer,
comparator).

## 3. Targets

- [x] 3.1 `certs/conc/parallelQuickSort.lean` from `Programs/ParallelQuickSortRG.lean`'s `Γ`, `lPre`, `lPost`, `rPre`, `rPost`, `rRely`, `mPre`, `mPart`, `mFork`; prove `parallelQuickSort_rg` by `lh_rg`
- [ ] 3.2 `certs/conc/gcCoarse/*.lean` (mutator, marking, appending) from `Programs/OnTheFlyGC/CoarseRG*.lean`; prove `gcCoarse_rg` by `lh_rg`
- [ ] 3.3 Export both with `lh_export` into `tasks/blogpost/conc-rg/` templates; grade with `bench/run_lhl_tasks.py --family blogpost --arm conc-rg`; annotate with `# @tg: implements:: [[openspec:lh-conc#Concurrent benchmark proofs]]`
- [ ] 3.4 Write `bench/results/M6b.json` (certificate sizes against `refs/blogpost/conc-rg/*.lean`, heartbeats, `lhl-check` verdicts)

## 4. Tests

- [ ] 4.1 `tests/ConcRG.lean`: `#Certificate for parallelQuickSort`, `#Wrong number of thread specs` of [[openspec:lh-conc#Rely-guarantee certificate]]; `#Disjoint footprints`, `#Lock with a ghost`, `#Unstable intermediate assertion` of [[openspec:lh-conc#Rely-guarantee proof terms]]; `-- @tg: verifies::` above each
- [ ] 4.2 `bench/tests/test_conc_grade.py`: `#parallelQuickSort graded in conc-rg`, `#gcCoarse graded in conc-rg`, `#Checker wins over λHoare` of [[openspec:lh-conc#Concurrent benchmark proofs]], with `# @tg: verifies::` above each
- [ ] 4.3 Add `parallelQuickSort_rg`, `gcCoarse_rg` and the re-elaborated exported `parallelQuickSort_ok`, `gcCoarse_ok` to `tests/Axioms.lean` under `#guard_msgs`, annotated with `-- @tg: verifies::` for `#RG proofs are axiom-clean` and `#Exported conc-rg regions are axiom-clean`

## 5. Docs and tg.md

- [ ] 5.1 `docs/lh/conc-rg.md`: the page the structured errors point to; how to write an `RGCert`
- [ ] 5.2 Extend `tg.md/concurrency.md` with RG proof terms; update [[glossary#Method]] for conc-rg
- [ ] 5.3 Update [[changes#M6b — Rely-guarantee proofs]]: status, `cites::` edges to the decisions realized
- [ ] 5.4 README: the rely-guarantee part of the concurrency section

## 6. Validation

- [ ] 6.1 `lake build` and `lake test`; `python3 scripts/check-mirror.py` in every mode
- [ ] 6.2 `openspec validate m6b-conc-rg --strict`
- [ ] 6.3 `tg check`, `tg ontology check`, `tg trace lh-conc --gaps`; close every gap
- [ ] 6.4 CHANGELOG.md entry: proved targets, certificate sizes, axiom audit output
