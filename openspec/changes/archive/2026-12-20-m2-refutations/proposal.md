## Why

λHoare's second claim is "search it". The clauses that run a program also search for an input or havoc choice that makes it fault or break its postcondition, and each find becomes a kernel-checked `¬ LHL.Holds spec prog`. LHL's benchmarks make this concrete: 23 of the 84 Textbook tasks and 20 of the 100 SVD tasks are refutations (`refs/textbook/expected.json`, `refs/svd/expected.json`). Meta's reference refutations give the counterexample by hand. `lh_refute` finds it, and the kernel replays it.

Track A. Milestone **M2**. Depends on `m0-spikes` and `m1-execution-layer`. Relies on S3 (the kernel's `decide` on `LHL.Interp.run` is fast enough, D5) and S2/S4 (reflection). **Trust base:** none is touched. ELPI only proposes a counterexample. The proof is LHL's own lemma `LHL.Interp.not_holds_of_runRefutes` (`LHL/Interp/Sound.lean:345`), and the kernel checks the run by `decide`.

## What Changes

- `elpi/lh_search.elpi`: the search domain of [[decisions#Refutation search with harvested constants]]: integers `-3..3`; every integer constant in the program and spec, and that constant ±1; for each BitVec width `w` used: `0`, `±1`, `2^(w-1)-1`, `-2^(w-1)`, `2^w-1`; array lengths `0..4`. Candidates (global inputs, array contents, havoc choices) are enumerated in order of total absolute value. Fuel deepens up to 10,000 under a 10-second wall-clock limit per goal, and both limits are configurable per call.
- Precondition filtering: `pre` is evaluated in ELPI when it reflects into decidable connectives over evaluated expressions. Otherwise Lean `decide`s it. Otherwise `lh_refute` stops and says the precondition is not decidable.
- `LambdaHoare/Refute.lean`: the tactic `lh_refute (fuel := …) (timeout := …)` on goals `¬ LHL.Holds S P`. It closes them with `LHL.Interp.not_holds_of_runRefutes (n := …) (hs := …) (σ₀ := …) (bad := …)`, with an explicit entry state, an `IsEntryState` proof, and `decide` on the run.
- Failure messages report the domain, the number of candidates and the fuel searched, and never claim correctness.
- `tests/Refute.lean`: `arrayMaxBuggy`, `svBug`, `divProg`, `noValProg` and all 23 negative Textbook-83 tasks refuted, axiom-clean. `bench/results/M2.json` holds the counts, plus the 20 SVD negatives as a measurement.

## Capabilities

### New Capabilities
- `lh-refute`: counterexample search over harvested constants and the `lh_refute` tactic that turns a find into a kernel-checked `¬ LHL.Holds`.

## Decisions

- [[decisions#Refutation search with harvested constants]]: realized as written. The design proposes an amendment for two points it leaves open (tie order, sizes fixed by the program).
- [[decisions#Two layers in ELPI over the LHL kernel]]: the search runs on the execution layer.
- [[constraints#LHL is the only trusted semantics]]: the proof goes through LHL's interpreter lemma only.
- [[constraints#Results stay comparable with Meta's]]: the term uses only constants in every arm's scope (`LHL.Core`, `LHL.Interp.Sound`), so it splices into any arm's `_not_ok` template.

## Impact

- tg.md sections: `changes#M2 — Refutations`, `glossary#Refutation`, and a new `tg.md/architecture/refutations.md` (frontmatter `openspec: [lh-refute]`). Decisions to record from design.md: *Refutation terms with an explicit entry state*, *Postcondition witness by decided negation*, and an amendment to [[decisions#Refutation search with harvested constants]].
- Requirements added: [[openspec:lh-refute#Search domain with harvested constants]], [[openspec:lh-refute#Minimal-first candidate order and fuel deepening]], [[openspec:lh-refute#Precondition filtering]], [[openspec:lh-refute#Refutation through the verified interpreter]], [[openspec:lh-refute#Postcondition witness]], [[openspec:lh-refute#Refutations stay in every arm's scope]], [[openspec:lh-refute#Honest failure reports]], [[openspec:lh-refute#Kernel replay is the reference]], [[openspec:lh-refute#Benchmark refutations]].
- Files: `elpi/lh_search.elpi`, `LambdaHoare/Refute.lean`, `elpi/lh_assn.elpi`, `tests/Refute.lean`, `tests/RefuteDomain.lean`, `tests/RefuteFailures.lean`, `tests/RefuteScope.lean`, `tests/RefuteTextbook/*.lean`, `tests/Axioms.lean`, `bench/refute_tasks.py`, `bench/results/M2.json`.

## Out of scope

- Proofs of `Holds` or of any method's `ProgramProvable` (M3, M4). Refuting `ProcHolds` (`LHL.Interp.not_procHolds_of_runRefutes` exists, but no task needs it yet).
- Splicing into LHL task templates and running `lhl-check` (M5). M2 states each theorem with the template's exact statement.
- Concurrent refutations (M6). SVD negatives are measured, not required.
- Treating an exhausted search as evidence: "not refuted" never means "correct".
