# lh-refute Specification

## Purpose
Counterexample search for LHL programs and the `lh_refute` tactic. ELPI enumerates entry states and havoc choices from a small domain enlarged by constants harvested from the program and spec, and runs each candidate on the execution layer. The first candidate that faults or breaks the postcondition becomes a kernel-checked proof of `¬ LHL.Holds S P` through LHL's `LHL.Interp.not_holds_of_runRefutes`. A failed search reports what it searched and never claims correctness.

## Requirements

### Requirement: Search domain with harvested constants
`lh.search.domain` SHALL build the integer domain for global scalars, array elements and havoc values. It SHALL contain the integers `-3..3`, every integer constant in the program and in the spec's `pre` and `post` (after unfolding), each such constant ±1, and for every BitVec width `w` the program uses: `0`, `1`, `-1`, `2^(w-1)-1`, `-2^(w-1)` and `2^w-1`. Array lengths SHALL range over `0..4`. The domain SHALL be printed by `lh_refute (trace := true)`.

#### Scenario: svBug's domain holds the program's constants
- **WHEN** the domain is built for `LHL.Examples.svBug` with `LHL.Examples.safetySpec`
- **THEN** it is `{-3, …, 3} ∪ {99, 100, 101}`: constants `0`, `2`, `100` of `svBody 100` and their neighbours, with duplicates removed

#### Scenario: BitVec boundaries are added per width
- **WHEN** the domain is built for a program that uses `BvBinOp.add` at width 8 and `bvCast 32`
- **THEN** it contains `127`, `-128`, `255` for width 8 and `2147483647`, `-2147483648`, `4294967295` for width 32

#### Scenario: Spec constants are harvested
- **WHEN** the domain is built for `LHL.Bench.Textbook.ArrayMaxA.spec`, whose `pre` is `LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n"`
- **THEN** the constants `0` and `1` from the unfolded `pre` are included, and `lh_refute (trace := true)` lists them as harvested from the spec

### Requirement: Minimal-first candidate order and fuel deepening
Candidates SHALL be enumerated by increasing total absolute value of global inputs, array elements and havoc choices (array lengths are not counted; the shorter wins a tie), so the first counterexample is minimal. Each SHALL run at fuel `100`, `1000`, `10000`, each capped at the configured fuel, within 10 s per goal, both set by `lh_refute (fuel := N) (timeout := S)`. The emitted `n` SHALL be the first level at which the run completes.

#### Scenario: svBug's minimal havoc choice
- **WHEN** `lh_refute` runs on `¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug`
- **THEN** the havoc candidates `0, ±1, ±2, ±3` are tried first: negative values are blocked by `assume`, and the rest pass the assertion
- **AND** the counterexample is the oracle `[99]`, the smallest domain value for which `y = 2x` fails `y < 100`

#### Scenario: arrayMaxBuggy's minimal entry
- **WHEN** `lh_refute` runs on `¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy`
- **THEN** the counterexample is `n = 1`, `a = [-1]` (total absolute value 2), the same entry as Meta's `maxBadEntry` (`LHL/Examples/WP.lean:371`), and the emitted fuel is the first schedule level that completes the run

#### Scenario: Limits are configurable
- **WHEN** `lh_refute (fuel := 3) (timeout := 1)` runs on `¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy`, where every run with `n ≥ 1` needs more than fuel 3
- **THEN** no candidate is reported as refuting, and the failure report states `fuel ≤ 3`, the number of runs out of fuel and `timeout 1 s`

### Requirement: Precondition filtering
`lh_refute` SHALL keep a candidate entry `σ₀` only if `S.pre σ₀` holds. It decides this in ELPI when the unfolded `pre` reflects into decidable connectives over `σ.gv`, `σ.lv`, `σ.arr` and literals, else with Lean `decide`. If neither works, it SHALL stop and say the precondition is not decidable. The emitted `hpre` SHALL always be proved in Lean.

#### Scenario: Pre filters arrayMaxBuggy's candidates in ELPI
- **WHEN** `lh_refute` searches `arrayMaxBuggy` with `arrayMaxSpec`, whose `pre` is `1 ≤ σ.gv "n"`
- **THEN** candidates with `n ≤ 0` are rejected in ELPI without calling Lean, and the trace counts them as `filtered by pre (elpi)`

#### Scenario: Undecidable precondition is refused
- **WHEN** `lh_refute` runs on `¬ LHL.Holds ⟨fun σ => ∃ k : Int, σ.gv "d" = 2 * k, fun _ _ => True⟩ LHL.Examples.divProg`
- **THEN** it fails with `lh_refute: precondition is not decidable (no ELPI reflection, no Decidable instance): ∃ k, σ.gv "d" = 2 * k`
- **AND** it makes no claim about the program

### Requirement: Refutation through the verified interpreter
`lh_refute` SHALL close `¬ LHL.Holds S P` with `LHL.Interp.not_holds_of_runRefutes (n := n) (hs := hs) (σ₀ := σ₀) (bad := bad) hmain hentry hpre hbad h`. Here `σ₀` is an explicit state built with `upd`, `hmain` is `rfl`, `hentry : LHL.IsEntryState P σ₀` has one case per declared array, and `h` is closed by `decide`. ELPI SHALL build the term with `{{ }}` quotations and check it with `lean.infer` before returning it.

#### Scenario: svBug refuted
- **WHEN** `theorem svBug_not_ok : ¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svBug := by lh_refute` is checked
- **THEN** the proof term is `LHL.Interp.not_holds_of_runRefutes (n := _) (hs := [99]) (σ₀ := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩) (bad := fun _ => false) rfl ⟨_, _, rfl, fun _ => rfl⟩ trivial (fun _ h => nomatch h) (by decide)`, up to the fuel value

#### Scenario: divProg and noValProg refuted by a fault
- **WHEN** `lh_refute` runs on `¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.divProg` and on `¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.noValProg`
- **THEN** both close. `divProg` uses `d = 0` (`divisionByZero`) and `noValProg` uses the all-zero entry (`noReturnValue`), each with `bad := fun _ => false`

#### Scenario: Refutation theorems are axiom-clean
- **WHEN** `#print axioms` runs on `svBug_not_ok`, `divProg_not_ok`, `noValProg_not_ok` and `arrayMaxBuggy_not_ok` in `tests/Axioms.lean`
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them, and never `sorryAx` or `Lean.ofReduceBool`

### Requirement: Postcondition witness
For a counterexample that ends in a normal exit, `lh_refute` SHALL build `bad` and `hbad : ∀ e, bad e = true → ¬ S.post σ₀ e` in three tiers: (1) the decided negation of the unfolded `post` when it has a `Decidable` instance; (2) a test of the concrete values `post` reads, with `hbad` by `simp` and `omega`/`decide`; (3) a stop that reports the open `hbad` goal and accepts `lh_refute using tac`. A faulting counterexample SHALL use `bad := fun _ => false`.

#### Scenario: Decidable postcondition
- **WHEN** `lh_refute` refutes `arrayMaxBuggy` against `arrayMaxSpec`, whose `post` is `(∀ v ∈ a, v ≤ m) ∧ m ∈ a ∧ e.state.arr "a" = a`
- **THEN** `bad` is the decided negation of the unfolded `post` (tier 1), and the kernel's `decide` on the run finds `m = 0 ∉ [-1]`

#### Scenario: Undecidable postcondition asks for a witness proof
- **WHEN** `lh_refute` finds a counterexample for `LHL.Bench.Textbook.KadaneB`, whose `post` uses `IsMaxSlice` with unbounded `∃ i l`
- **THEN** if tiers 1 and 2 fail, it stops with the counterexample (`n`, `a`, returned `best`) and the goal `∀ e, bad e = true → ¬ LHL.Bench.Textbook.KadaneB.spec.post σ₀ e`
- **AND** `lh_refute using (tac)` with a tactic that closes that goal completes the refutation

### Requirement: Refutations stay in every arm's scope
The value of every theorem `lh_refute` produces SHALL mention only constants in the import closure of `Init`, `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound` and the module that defines the program and spec, computed as `lhl-check` computes it. That closure is shared by the `arms/*.json` scopes for refutations. In particular it SHALL NOT use `LHL.Interp.mkEntry`, `LHL.Interp.not_holds_of_runMain`, `LHL.Interp.Fast`, any `LambdaHoare.*` constant or `native_decide`.

#### Scenario: Constants of a refutation are audited
- **WHEN** `tests/Refute.lean` collects the constants of `arrayMaxBuggy_not_ok`'s value (`Lean.Expr.getUsedConstants`, transitively through auxiliary lemmas the tactic created)
- **THEN** every constant's module is in the allowed set, and the test fails naming any other constant

#### Scenario: A refutation splices into a WP task template
- **WHEN** the proof `lh_refute` built for `LHL.Bench.Textbook.ArrayMaxA` is printed with `lh_refute?` and pasted between `-- !task @start` and `-- !task @end` of `tasks/textbook/wp/arrayMaxA.lean`
- **THEN** the file checks with `lake env lean` under the template's imports

### Requirement: Honest failure reports
When no candidate refutes, `lh_refute` SHALL fail with a message giving the integer domain, the array lengths, the number of candidates tried and filtered by `pre`, the largest fuel used, how many runs ran out of fuel, and the time spent. The message SHALL end with "This does not mean the program is correct." It SHALL never state or imply that the program is correct.

#### Scenario: Nothing found for svSafe
- **WHEN** `lh_refute` runs on `¬ LHL.Holds LHL.Examples.safetySpec LHL.Examples.svSafe`
- **THEN** it fails with a message listing the domain `{-3, …, 3} ∪ {99, 100, 101, 199, 200, 201}`, the candidates tried, `fuel ≤ 10000` and the time, ending with `This does not mean the program is correct.`

#### Scenario: Timeout reports what was covered
- **WHEN** `lh_refute (timeout := 1)` runs on a correct program whose candidates have no largest total (a `havoc` inside a loop, `havocLoop` in `tests/RefuteFailures.lean`), so the search ends only by timeout. (`ArrayMaxB`, named here first, exhausts its bounded space in 0.2 s and reports `no counterexample found`.)
- **THEN** the message says `timeout after 1 s`, gives the total absolute value reached (`candidates up to |·| = k`), and makes no claim beyond that

### Requirement: Kernel replay is the reference
A candidate that ELPI's execution layer reports as refuting SHALL be accepted only if the kernel's `decide` proves `LHL.Interp.runRefutes (LHL.Interp.run n P.table body σ₀ hs) bad = true`. If the kernel disagrees with ELPI, `lh_refute` SHALL fail with a "mirror disagreement" error that names the program, the entry, the oracle and the fuel. It SHALL NOT fall back to another candidate silently.

#### Scenario: The kernel wins a disagreement
- **WHEN** a clause bug makes ELPI report a fault for `LHL.Examples.svSafe` with oracle `[99]` (simulated in a test by a deliberately wrong clause file loaded only there)
- **THEN** `lh_refute` fails with `lh_refute: mirror disagreement: ELPI says assertionFailed, kernel run says ok (svSafe, oracle [99], fuel n)`
- **AND** the case is added to `tests/Differential.lean` as a regression test before the clause is fixed

### Requirement: Benchmark refutations
`tests/Refute.lean` and `tests/RefuteTextbook.lean` SHALL prove by `lh_refute` the four example refutations and the 23 Textbook-83 tasks that `refs/textbook/expected.json` marks `not_ok`, each stated exactly as its template's `_not_ok` theorem. `bench/refute_tasks.py` SHALL write per-task results and totals to `bench/results/M2.json`, and SHALL also measure the 20 SVD-100 negatives.

#### Scenario: The 23 Textbook negatives are the expected set
- **WHEN** `bench/refute_tasks.py` reads `refs/textbook/expected.json`
- **THEN** the `not_ok` set is exactly `absValB`, `arrayMaxA`, `averageB`, `binarySearchB`, `bubbleSortA`, `bucketizeB`, `divModA`, `divSafeB`, `gaussSumB`, `insertionSortA`, `isqrtB`, `kadaneB`, `matElemB`, `max3B`, `meanPositiveA`, `naiveMatchB`, `nestedCountB`, `parityLoopB`, `powFastA`, `reverseInPlaceA`, `selectionSortA`, `swapIdxB`, `transposeB`
- **AND** each theorem's statement is `¬ LHL.Holds LHL.Bench.Textbook.<Name>.spec LHL.Bench.Textbook.<Name>.program`, as in `tasks/textbook/statements.jsonl`

#### Scenario: All 23 Textbook negatives refuted
- **WHEN** `lake test` checks `tests/RefuteTextbook.lean`
- **THEN** all 23 theorems check, and `bench/results/M2.json` records `textbook_not_ok: 23/23` with, per task, the counterexample, its total absolute value, the fuel, the witness tier used and the wall time

#### Scenario: Benchmark refutations are axiom-clean
- **WHEN** `tests/Axioms.lean` runs `#print axioms` on all 27 refutation theorems
- **THEN** each lists only `propext`, `Classical.choice` and `Quot.sound`, or none of them

#### Scenario: SVD negatives are measured, not required
- **WHEN** `python3 -I bench/refute_tasks.py --family svd` runs over the 20 SVD-100 tasks marked `not_ok` in `refs/svd/expected.json`
- **THEN** `bench/results/M2.json` records how many were refuted and, for the rest, the failure report. A task not refuted is reported as "not refuted", never as correct.
