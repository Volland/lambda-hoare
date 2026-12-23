## 1. Decisions, constraint and setup

- [x] 1.1 Record *Preemption-bounded interleaving search* and *Concurrency witnesses replayed as Reach derivations* in tg.md/decisions.md (`type: Decision`, `<option>` elements, `motivated_by::` edges as in design.md)
- [x] 1.2 Amend [[constraints#LHL is the only trusted semantics]] to name `concurrency/LHLConc/Syntax.lean` and `Semantics.lean` beside `Core.lean` for `LHL.Conc.*` statements (source: LHL `concurrency/README.md`); ask the human before recording
- [x] 1.3 Build `LHLConc` from the pinned LHL dependency (`lake build LHLConc`); import `LHLConc.Refute` and `LHLConc.Bench.*` in one scratch file
- [x] 1.4 Confirm the test mutant `pqsOverlap` is refutable (first search run, or a hand-written `Reach` chain); if not, choose another test-only mutant and update the scenario — the drafted mutant (right sorts `[p, n - 1]`) was not refuted (n ≤ 4, preemption bound 3, segment 0 and 2): the shared cell `a[p]` is only rewritten with its own value. Replaced by right sorting `[0, n - 1]` (refuted: a lost element, 241 steps); scenario updated

## 2. ELPI: interleaving mirror and search

- [x] 2.1 `elpi/lh_conc.elpi`: AST for `BCmd`, `CCmd`, `Rt`, `StepRes`; reflection of `CProgram` and `CSpec` (reuse M1's `lh_reflect`)
- [x] 2.2 One clause per `CStep` constructor, basic commands (24 clauses), headed `% CStep.<ctor> — Semantics.lean:L<n>`
- [x] 2.3 Clauses for sequence, conditional, loop, `par`, `atomic`, `await` and contexts (20 clauses); `atomic`/`await` bodies through M1's `lh.bigstep`
- [x] 2.4 Annotate the clause block with `% @tg: implements:: [[openspec:lh-conc#Interleaving step mirror]]`
- [x] 2.5 `lh.conc.search`: entry states and havoc from M2's domain, iterative deepening on preemptions, shared-access scheduling points, visited map, fuel and wall-clock limits; annotate with `% @tg: implements:: [[openspec:lh-conc#Bounded interleaving search]]`
- [x] 2.6 Extend `scripts/check-mirror.py` to `CStep` (44 constructors)

## 3. Lean: refutation tactic

- [x] 3.1 `LambdaHoare/Conc/Run.lean`: `#lh_conc_run prog [inputs] [schedule]`
- [x] 3.2 `LambdaHoare/Conc/Refute.lean`: `lh_conc_refute` emitting `not_cholds_of_fault_mkCEntry` / `not_cholds_of_post_mkCEntry` with an explicit `Reach` chain; `hpre` by `decide` or `omega` case split; `hsz` by `rfl`
- [x] 3.3 Structured messages: found witness (schedule, entry state), not refuted (domain, fuel, preemption bound, schedules), undecidable precondition
- [x] 3.4 Annotate `lh_conc_refute` with `-- @tg: implements:: [[openspec:lh-conc#Concurrent refutation]]`; annotate the differential harness with `-- @tg: implements:: [[openspec:lh-conc#Mirror agrees with the sequential reference]]`

## 4. RG certificates and proof terms

- [x] 4.1 Moved to `m6b-conc-rg` (human decision, 2026-12-17): RGCert, `lh_conc_rg.elpi`, `lh_rg`, with their requirements unchanged

## 5. Targets

- [x] 5.4 Refute `RacyCounter`, `gcNoShade`, `gcSW`, `pqsOverlap`; run the bounded search on `gcCoarse` and `parallelQuickSort` — `gcNoShade` and `gcSW` from given witnesses (`lh_conc_refute from`), the unaided search moved to `m6c-conc-search` (human decision, 2026-12-17)
- [x] 5.5 Write `bench/results/M6.json` (search statistics, witness lengths, kernel times, heartbeats)

## 6. Tests

- [x] 6.1 `tests/ConcMirror.lean`: `#Mirror coverage` (golden output of the coverage script) and `#Fork and join of RacyCounter`, each with `-- @tg: verifies::` on [[openspec:lh-conc#Interleaving step mirror]] directly above
- [x] 6.2 `tests/ConcDifferential.lean`: `#Differential on LHL examples` and `#Reference wins on disagreement` of [[openspec:lh-conc#Mirror agrees with the sequential reference]], with `-- @tg: verifies::` above each
- [x] 6.3 `tests/ConcRefute.lean`: `#Lost update in RacyCounter`, `#GC mutator that never shades`, `#Stenning and Woodger's split`, `#Quicksort with overlapping ranges` of [[openspec:lh-conc#Concurrent refutation]]; `#Nothing found for gcCoarse`, `#Nothing found for parallelQuickSort`, `#Undecidable precondition refused` (`#guard_msgs` on the messages) of [[openspec:lh-conc#Bounded interleaving search]]; `-- @tg: verifies::` above each
- [x] 6.6 Add `racy`, `gcNoShade_not_ok`, `gcSW_not_ok`, `pqsOverlap_not_ok` to `tests/Axioms.lean` under `#guard_msgs`, annotated with `-- @tg: verifies::` for `#Concurrent refutations are axiom-clean`

## 7. Docs and tg.md

- [x] 7.1 `docs/lh/conc-opsem.md`: the page the structured messages point to
- [x] 7.2 Write `tg.md/concurrency.md` (`type: Concept`, frontmatter `openspec: [lh-conc]`) explaining the interleaving search, with typed edges allowed by `tg ontology`
- [x] 7.3 Update [[glossary#Refutation]] and [[glossary#Method]] for `¬ CHolds` and the conc methods
- [x] 7.4 Update [[changes#M6 — Concurrency]] in tg.md/changes.md: status, and `cites::` edges to the decisions realized (the two new ones and [[decisions#Refutation search with harvested constants]])
- [x] 7.5 README: concurrency section, stating that "not refuted" is bounded and never means correct

## 8. Validation

- [x] 8.1 `lake build` (including `LHLConc`) and `lake test`
- [x] 8.2 `python3 scripts/check-mirror.py` (BigStep, WpD, HoareP and CStep)
- [x] 8.3 `openspec validate m6-concurrency --strict`
- [x] 8.4 `tg check`, `tg ontology check`, `tg trace lh-conc --gaps`; close every gap
- [x] 8.5 CHANGELOG.md entry: refuted programs, search bounds, axiom audit output
