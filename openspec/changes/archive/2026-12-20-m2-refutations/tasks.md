## 1. Search (ELPI)

- [x] 1.1 `elpi/lh_search.elpi`: `lh.search.domain`. Integers `-3..3`; program constants (from the reflected AST) and spec constants (from the unfolded `pre`/`post`), each ±1; BitVec boundaries per width used; array lengths `0..4` where free; trace of harvested constants
- [x] 1.2 Candidate enumeration by total absolute value with the tie order of design.md; budgeted havoc oracles (amended: explicit oracle lists replayed by M1's oracle-mode `run` instead of a `pi … =>` hook, see [[decisions#Refutation search details]]); global inputs restricted so free array sizes land in `0..4`
- [x] 1.3 Fuel deepening `100 → 1,000 → 10,000` per candidate (configurable); wall-clock limit (default 10 s, configurable); counters for tried, filtered by pre, blocked, out of fuel
- [x] 1.4 Precondition filter: reflect the unfolded `pre` into decidable connectives over `σ.gv`/`σ.lv`/`σ.arr`/literals and evaluate in ELPI; otherwise call Lean `decide` through `lean.elab`; otherwise return `pre_undecidable`

## 2. Tactic (Lean)

- [x] 2.1 `LambdaHoare/Refute.lean`: `lh_refute (fuel := N) (timeout := S) (trace := b)` and `lh_refute using tac` on goals `¬ LHL.Holds S P`; reject other goal shapes with a structured error
- [x] 2.2 Term construction: σ₀ as explicit `upd` chains; `hmain := rfl`; `hentry` as `⟨_, _, rfl, fun ga => …⟩` with one case per declared array; `hpre` by `decide` on the unfolded `pre`; `h` by `decide +kernel`; checked by elaboration in Lean (amended: `lean.elab` inside ELPI does not fail on errors, see [[decisions#Refutation terms elaborated from source, checked in Lean]])
- [x] 2.3 Postcondition witness tiers 1–3 (`of_decide_eq_false`; observation form with `simp`/`omega`; open goal plus `using`); `bad := fun _ => false` for faults
- [x] 2.4 Error formats of design.md (`no counterexample found`, `precondition is not decidable`, `postcondition witness needs a proof`, `mirror disagreement`, `timeout`), each ending with the doc pointer; the failure text always ends with "This does not mean the program is correct."
- [x] 2.5 `lh_refute?`: print the built term as Lean text (for M5 splicing)

## 3. Tests

- [x] 3.1 `tests/Refute.lean`: `svBug_not_ok`, `divProg_not_ok`, `noValProg_not_ok`, `arrayMaxBuggy_not_ok` by `lh_refute`; golden test of the `svBug` term (oracle `[99]`) and of `arrayMaxBuggy`'s entry (`n = 1`, `a = [-1]`)
- [x] 3.2 `tests/RefuteDomain.lean`: domain golden tests (`svBug`, a width-8/width-32 BitVec program, `ArrayMaxA` spec constants)
- [x] 3.3 `tests/RefuteFailures.lean`: `svSafe` nothing-found message; `arrayMaxBuggy` with `(fuel := 3)`; undecidable pre on `divProg`; timeout on `ArrayMaxB`; a simulated mirror disagreement with a deliberately wrong clause file loaded only in this test
- [x] 3.4 `tests/RefuteScope.lean`: collect constants of every refutation's value transitively, and fail on any outside `Init`, `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound` and the program module; splice `ArrayMaxA`'s printed proof into a copy of `tasks/textbook/wp/arrayMaxA.lean` and check it
- [x] 3.5 `tests/RefuteTextbook/*.lean` (at most six tasks per file): the 23 `not_ok` Textbook-83 theorems stated as their templates' `_not_ok`; tier-3 tasks keep a short `using` tactic
- [x] 3.6 `tests/Axioms.lean`: `#print axioms` under `#guard_msgs` for all 27 refutation theorems

## 4. Bench scripts

- [x] 4.1 `bench/refute_tasks.py` (standard library, `python3 -I`, sorted keys): read `refs/textbook/expected.json` and `refs/svd/expected.json`, run the `not_ok` tasks, write `bench/results/M2.json` (per task: counterexample, total absolute value, candidates, fuel, witness tier, search and kernel times, heartbeats; totals)
- [x] 4.2 SVD-100 measurement run (`--family svd`); unrefuted tasks reported as "not refuted" with their failure report

## 5. Annotations

- [x] 5.1 `% @tg: implements:: [[openspec:lh-refute#Search domain with harvested constants]]` above `lh.search.domain`
- [x] 5.2 `% @tg: implements:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening]]` above the enumeration and deepening clauses
- [x] 5.3 `% @tg: implements:: [[openspec:lh-refute#Precondition filtering]]` above the pre filter (and `--` on its Lean `decide` fallback)
- [x] 5.4 `-- @tg: implements:: [[openspec:lh-refute#Refutation through the verified interpreter]]` above the term builder in `LambdaHoare/Refute.lean`
- [x] 5.5 `-- @tg: implements:: [[openspec:lh-refute#Postcondition witness]]` above the witness tiers
- [x] 5.6 `-- @tg: implements:: [[openspec:lh-refute#Refutations stay in every arm's scope]]` above the term builder and in `tests/RefuteScope.lean`'s checker
- [x] 5.7 `-- @tg: implements:: [[openspec:lh-refute#Honest failure reports]]` above the error formatter
- [x] 5.8 `-- @tg: implements:: [[openspec:lh-refute#Kernel replay is the reference]]` above the kernel replay check
- [x] 5.9 `# @tg: implements:: [[openspec:lh-refute#Benchmark refutations]] {confidence: partial}` in `bench/refute_tasks.py` (full when 23/23 land)
- [x] 5.10 `@tg: verifies::` above each test, one per scenario of `Search domain with harvested constants`: `#svBug's domain holds the program's constants`, `#BitVec boundaries are added per width`, `#Spec constants are harvested`
- [x] 5.11 `@tg: verifies::` for `Minimal-first candidate order and fuel deepening`: `#svBug's minimal havoc choice`, `#arrayMaxBuggy's minimal entry`, `#Limits are configurable`
- [x] 5.12 `@tg: verifies::` for `Precondition filtering`: `#Pre filters arrayMaxBuggy's candidates in ELPI`, `#Undecidable precondition is refused`
- [x] 5.13 `@tg: verifies::` for `Refutation through the verified interpreter`: `#svBug refuted`, `#divProg and noValProg refuted by a fault`, `#Refutation theorems are axiom-clean`
- [x] 5.14 `@tg: verifies::` for `Postcondition witness`: `#Decidable postcondition`, `#Undecidable postcondition asks for a witness proof`
- [x] 5.15 `@tg: verifies::` for `Refutations stay in every arm's scope`: `#Constants of a refutation are audited`, `#A refutation splices into a WP task template`
- [x] 5.16 `@tg: verifies::` for `Honest failure reports`: `#Nothing found for svSafe`, `#Timeout reports what was covered`
- [x] 5.17 `@tg: verifies::` for `Kernel replay is the reference`: `#The kernel wins a disagreement`
- [x] 5.18 `@tg: verifies::` for `Benchmark refutations`: `#The 23 Textbook negatives are the expected set`, `#All 23 Textbook negatives refuted`, `#Benchmark refutations are axiom-clean`, `#SVD negatives are measured, not required`

## 6. tg.md and docs

- [x] 6.1 Record in `tg.md/decisions.md` as typed `Decision` sections: "Refutation terms with an explicit entry state" (`motivated_by::` [[constraints#Results stay comparable with Meta's]]), "Postcondition witness by decided negation", and the amendment of [[decisions#Refutation search with harvested constants]] (ties, fixed sizes, fuel as `run`'s `n`, spec constants after unfolding); only edge names from `tg ontology`
- [x] 6.2 Record the constraint "benchmark refutations use only the arm scope's import closure" as a `Constraint` section (`source: LHL docs/arms/*.md`) with `constrains::` to the entry-state decision, unless M0 already recorded it
- [x] 6.3 New `tg.md/architecture/refutations.md` (frontmatter `openspec: [lh-refute]`): domain, order, fuel, witness tiers, error formats, "Reading a failed search"; link [[glossary#Refutation]]
- [x] 6.4 Update `tg.md/changes.md#M2 — Refutations`: status `applied`, decisions realized

## 7. Validation

- [x] 7.1 `lake build` and `lake test`
- [x] 7.2 `python3 -I scripts/check-mirror.py` (M1 clauses unchanged or extended with headers)
- [x] 7.3 `openspec validate m2-refutations --strict`
- [x] 7.4 `tg check` and `tg ontology check`
- [x] 7.5 `tg trace lh-refute --gaps`; close every gap
- [x] 7.6 `CHANGELOG.md` entry: theorems added (27), witness tiers used, SVD measurement, and that unrefuted tasks are "not refuted", not correct
