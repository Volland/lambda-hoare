## 1. Decisions, constraint and setup

- [ ] 1.1 Record *Preemption-bounded interleaving search*, *Concurrency witnesses replayed as Reach derivations*, *RG certificates as a λHoare Lean structure* and *Atomic bodies proved by the WP proof layer* in tg.md/decisions.md (`type: Decision`, `<option>` elements, `motivated_by::` edges as in design.md)
- [ ] 1.2 Amend [[constraints#LHL is the only trusted semantics]] to name `concurrency/LHLConc/Syntax.lean` and `Semantics.lean` beside `Core.lean` for `LHL.Conc.*` statements (source: LHL `concurrency/README.md`); ask the human before recording
- [ ] 1.3 Build `LHLConc` from the pinned LHL dependency (`lake build LHLConc`); import `LHLConc.Refute`, `LHLConc.RG` and `LHLConc.Bench.*` in one scratch file
- [ ] 1.4 Confirm the test mutant `pqsOverlap` is refutable (first search run, or a hand-written `Reach` chain); if not, choose another test-only mutant and update the scenario

## 2. ELPI: interleaving mirror and search

- [ ] 2.1 `elpi/lh_conc.elpi`: AST for `BCmd`, `CCmd`, `Rt`, `StepRes`; reflection of `CProgram` and `CSpec` (reuse M1's `lh_reflect`)
- [ ] 2.2 One clause per `CStep` constructor, basic commands (24 clauses), headed `% CStep.<ctor> — Semantics.lean:L<n>`
- [ ] 2.3 Clauses for sequence, conditional, loop, `par`, `atomic`, `await` and contexts (20 clauses); `atomic`/`await` bodies through M1's `lh.bigstep`
- [ ] 2.4 Annotate the clause block with `% @tg: implements:: [[openspec:lh-conc#Interleaving step mirror]]`
- [ ] 2.5 `lh.conc.search`: entry states and havoc from M2's domain, iterative deepening on preemptions, shared-access scheduling points, visited map, fuel and wall-clock limits; annotate with `% @tg: implements:: [[openspec:lh-conc#Bounded interleaving search]]`
- [ ] 2.6 Extend `scripts/check-mirror.py` to `CStep` (44 constructors)

## 3. Lean: refutation tactic

- [ ] 3.1 `LambdaHoare/Conc/Run.lean`: `#lh_conc_run prog [inputs] [schedule]`
- [ ] 3.2 `LambdaHoare/Conc/Refute.lean`: `lh_conc_refute` emitting `not_cholds_of_fault_mkCEntry` / `not_cholds_of_post_mkCEntry` with an explicit `Reach` chain; `hpre` by `decide` or `omega` case split; `hsz` by `rfl`
- [ ] 3.3 Structured messages: found witness (schedule, entry state), not refuted (domain, fuel, preemption bound, schedules), undecidable precondition
- [ ] 3.4 Annotate `lh_conc_refute` with `-- @tg: implements:: [[openspec:lh-conc#Concurrent refutation]]`; annotate the differential harness with `-- @tg: implements:: [[openspec:lh-conc#Mirror agrees with the sequential reference]]`

## 4. RG certificates and proof terms

- [ ] 4.1 `LambdaHoare/Conc/Cert.lean`: `RGCert` structure and its reflection; annotate with `-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee certificate]]`
- [ ] 4.2 `elpi/lh_conc_rg.elpi`: one clause per `Triple.*` rule (`RG/Rules.lean`, `RG/Par.lean`, `RG/Call.lean`), headed with file and line; `seq`'s `M` as a unification variable with certificate cuts
- [ ] 4.3 Atomic bodies: `AtomicPost.of_wp` with `lh_wp` derivations of the body
- [ ] 4.4 Residual goals: `Stable.*` and `Guar.*` lemmas, `omega`, `simp only`, certificate hint lemmas; never unfold `Triple`, `SafeN`, `StepSafe`
- [ ] 4.5 `lh_rg` tactic in `LambdaHoare/Conc/RG.lean` with structured errors (rule, goal, certificate field, doc); annotate with `-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee proof terms]]`

## 5. Targets

- [ ] 5.1 `certs/conc/parallelQuickSort.lean` from `Programs/ParallelQuickSortRG.lean`'s `Γ`, `lPre`, `lPost`, `rPre`, `rPost`, `rRely`, `mPre`, `mPart`, `mFork`; prove `parallelQuickSort_rg` by `lh_rg`
- [ ] 5.2 `certs/conc/gcCoarse/*.lean` (mutator, marking, appending) from `Programs/OnTheFlyGC/CoarseRG*.lean`; prove `gcCoarse_rg` by `lh_rg`
- [ ] 5.3 Export both with `lh_export` into `tasks/blogpost/conc-rg/` templates; grade with `bench/run_lhl_tasks.py --family blogpost --arm conc-rg`; annotate with `# @tg: implements:: [[openspec:lh-conc#Concurrent benchmark proofs]]`
- [ ] 5.4 Refute `RacyCounter`, `gcNoShade`, `gcSW`, `pqsOverlap`; run the bounded search on `gcCoarse` and `parallelQuickSort`
- [ ] 5.5 Write `bench/results/M6.json` (search statistics, witness lengths, kernel times, heartbeats, certificate sizes against `refs/blogpost/conc-rg/*.lean`, `lhl-check` verdicts)

## 6. Tests

- [ ] 6.1 `tests/ConcMirror.lean`: `#Mirror coverage` (golden output of the coverage script) and `#Fork and join of RacyCounter`, each with `-- @tg: verifies::` on [[openspec:lh-conc#Interleaving step mirror]] directly above
- [ ] 6.2 `tests/ConcDifferential.lean`: `#Differential on LHL examples` and `#Reference wins on disagreement` of [[openspec:lh-conc#Mirror agrees with the sequential reference]], with `-- @tg: verifies::` above each
- [ ] 6.3 `tests/ConcRefute.lean`: `#Lost update in RacyCounter`, `#GC mutator that never shades`, `#Stenning and Woodger's split`, `#Quicksort with overlapping ranges` of [[openspec:lh-conc#Concurrent refutation]]; `#Nothing found for gcCoarse`, `#Nothing found for parallelQuickSort`, `#Undecidable precondition refused` (`#guard_msgs` on the messages) of [[openspec:lh-conc#Bounded interleaving search]]; `-- @tg: verifies::` above each
- [ ] 6.4 `tests/ConcRG.lean`: `#Certificate for parallelQuickSort`, `#Wrong number of thread specs` of [[openspec:lh-conc#Rely-guarantee certificate]]; `#Disjoint footprints`, `#Lock with a ghost`, `#Unstable intermediate assertion` of [[openspec:lh-conc#Rely-guarantee proof terms]]; `-- @tg: verifies::` above each
- [ ] 6.5 `bench/tests/test_conc_grade.py`: `#parallelQuickSort graded in conc-rg`, `#gcCoarse graded in conc-rg`, `#Checker wins over λHoare` of [[openspec:lh-conc#Concurrent benchmark proofs]], with `# @tg: verifies::` above each
- [ ] 6.6 Add `racy`, `gcNoShade_not_ok`, `gcSW_not_ok`, `pqsOverlap_not_ok`, `parallelQuickSort_rg`, `gcCoarse_rg` and the re-elaborated exported `parallelQuickSort_ok`, `gcCoarse_ok` to `tests/Axioms.lean` under `#guard_msgs`, annotated with `-- @tg: verifies::` for `#Concurrent refutations are axiom-clean`, `#RG proofs are axiom-clean` and `#Exported conc-rg regions are axiom-clean`

## 7. Docs and tg.md

- [ ] 7.1 `docs/lh/conc-opsem.md` and `docs/lh/conc-rg.md`: the pages the structured errors point to; how to write an `RGCert`
- [ ] 7.2 Write `tg.md/concurrency.md` (`type: Concept`, frontmatter `openspec: [lh-conc]`) explaining the interleaving search and RG proof terms, with typed edges allowed by `tg ontology`
- [ ] 7.3 Update [[glossary#Refutation]] and [[glossary#Method]] for `¬ CHolds` and the conc methods
- [ ] 7.4 Update [[changes#M6 — Concurrency]] in tg.md/changes.md: status, and `cites::` edges to the decisions realized (the four new ones and [[decisions#Refutation search with harvested constants]])
- [ ] 7.5 README: concurrency section, stating that "not refuted" is bounded and never means correct

## 8. Validation

- [ ] 8.1 `lake build` (including `LHLConc`) and `lake test`
- [ ] 8.2 `python3 scripts/check-mirror.py` (BigStep, WpD, HoareP and CStep)
- [ ] 8.3 `openspec validate m6-concurrency --strict`
- [ ] 8.4 `tg check`, `tg ontology check`, `tg trace lh-conc --gaps`; close every gap
- [ ] 8.5 CHANGELOG.md entry: refuted programs, proved targets, search bounds, axiom audit output
