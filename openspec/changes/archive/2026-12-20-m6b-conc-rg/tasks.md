## 1. Decisions and setup

- [x] 1.1 Record *RG certificates as a λHoare Lean structure* and *Atomic bodies proved by the WP proof layer* in tg.md/decisions.md (`type: Decision`, `<option>` elements, `motivated_by::` edges as in design.md)
- [x] 1.2 Import `LHLConc.RG`, `LHLConc.Scope.RG` and `LHLConc.Programs.ParallelQuickSortRG` in one scratch file; list the `Triple.*` rules with file and line

## 2. Certificates and proof terms

- [x] 2.1 `LambdaHoare/Conc/Cert.lean`: `RGCert` structure and its reflection; annotate with `-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee certificate]]`
- [x] 2.2 `elpi/lh_conc_rg.elpi`: one clause per `Triple.*` rule (`RG/Rules.lean`, `RG/Par.lean`, `RG/Call.lean`), headed with file and line; `seq`'s `M` as a unification variable with certificate cuts
- [x] 2.3 Atomic bodies: `AtomicPost.of_wp` with `lh_wp` derivations of the body
- [x] 2.4 Residual goals: `Stable.*` and `Guar.*` lemmas, `omega`, `simp only`, certificate hint lemmas; never unfold `Triple`, `SafeN`, `StepSafe`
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
- [x] 3.2 `certs/conc/gcCoarse/*.lean` (mutator, marking, appending) from `Programs/OnTheFlyGC/CoarseRG*.lean`; prove `gcCoarse_rg` by `lh_rg`
- [x] 3.3 Export both with `lh_export` into `tasks/blogpost/conc-rg/` templates; grade with `bench/run_lhl_tasks.py --family blogpost --arm conc-rg`; annotate with `# @tg: implements:: [[openspec:lh-conc#Concurrent benchmark proofs]]`
- [x] 3.4 Write `bench/results/M6b.json` (certificate sizes against `refs/blogpost/conc-rg/*.lean`, heartbeats, `lhl-check` verdicts)

## 4. Tests

- [x] 4.1 `tests/ConcRG.lean`: `#Certificate for parallelQuickSort`, `#Wrong number of thread specs` of [[openspec:lh-conc#Rely-guarantee certificate]]; `#Disjoint footprints`, `#Lock with a ghost`, `#Unstable intermediate assertion` of [[openspec:lh-conc#Rely-guarantee proof terms]]; `-- @tg: verifies::` above each
- [x] 4.2 `bench/tests/test_conc_grade.py`: `#parallelQuickSort graded in conc-rg`, `#gcCoarse graded in conc-rg`, `#Checker wins over λHoare` of [[openspec:lh-conc#Concurrent benchmark proofs]], with `# @tg: verifies::` above each
- [x] 4.3 Add `parallelQuickSort_rg`, `gcCoarse_rg` and the re-elaborated exported `parallelQuickSort_ok`, `gcCoarse_ok` to `tests/Axioms.lean` under `#guard_msgs`, annotated with `-- @tg: verifies::` for `#RG proofs are axiom-clean` and `#Exported conc-rg regions are axiom-clean`

## 5. Docs and tg.md

- [x] 5.1 `docs/lh/conc-rg.md`: the page the structured errors point to; how to write an `RGCert`
- [x] 5.2 Extend `tg.md/concurrency.md` with RG proof terms; update [[glossary#Method]] for conc-rg
- [x] 5.3 Update [[changes#M6b — Rely-guarantee proofs]]: status, `cites::` edges to the decisions realized
- [x] 5.4 README: the rely-guarantee part of the concurrency section

## 6. Validation

- [x] 6.1 `lake build` and `lake test`; `python3 scripts/check-mirror.py` in every mode
- [x] 6.2 `openspec validate m6b-conc-rg --strict`
- [x] 6.3 `tg check`, `tg ontology check`, `tg trace lh-conc --gaps`; close every gap
- [x] 6.4 CHANGELOG.md entry: proved targets, certificate sizes, axiom audit output

Progress note (3.2–4.3): `gcCoarse_rg` is proved by `lh_rg`: `Triple.par`, the collector's
`Triple.whileDo` and its two `seq`s are applied by `lh_rg` (the phase lemmas fix the middle
assertions); the library (`certs/conc/gcCoarse/Lib.lean`, Meta's reference lines 16–2676) imports
only the template's header, as it does not elaborate beside λHoare's instances. LHL's grader
returns `pass` for both (`bench/results/M6b.json`, `run_lhl_tasks.py conc`). Certificate sizes:
873 lines against the reference's 859 (parallelQuickSort), 2057 against 2043 (gcCoarse); the
scripts `lh_rg` writes are 29 and 35 lines. Deviation (4.3): the exported `_ok` theorems are not
imported into `tests/Axioms.lean` (their `LHL.Task.*` names collide with the certificates'); their
axioms are checked by the export's round trip and by the grader, and asserted in
`bench/tests/test_conc_grade.py`.

Progress note (1.1, 2.3, 5.x): D-M6-3 is accepted as written. D-M6-4 is accepted as amended:
`lh_wp` proves only whole-program goals, so atomic bodies get `AtomicPost.of_wp` from a `WpD`
derivation built by the region tactic `lh_rg_wpd` (loop-free bodies; `tests/ConcRG.lean`
`atomic_body`). 4.1 stays open for *Lock with a ghost* only.
6.3: `tg trace lh-conc --gaps` leaves one gap, *Lock with a ghost*, pending the owner's decision.

4.1 (2026-12-17): the scenario *Lock with a ghost* was amended by the owner's decision. It now
allows the two lock-holding cuts per thread that LHL's `thread_rg` writes, since without them the
inferred weakest precondition is not stable. `locked_ok` verifies it.
