---
type: Concept
openspec: [lh-refute]
---
# Refutations

`lh_refute` closes `¬ LHL.Holds S P` with a counterexample: ELPI searches entry states and havoc choices smallest first, Lean decides and cross-checks, and the kernel replays one run through LHL's `not_holds_of_runRefutes`.

A refutation is a [[glossary#Refutation]]. The search and the driver are untrusted: only the kernel's check of the built term makes the theorem. A failed search proves nothing and claims nothing.

## Search domain

Integers `-3..3`, every integer constant of the program and of the spec with its neighbours, and the BitVec boundaries of every width the program uses.

- defines:: [[openspec:lh-refute#Search domain with harvested constants]]

Program constants come from the reflected AST (`lh.search.prog.consts`): `Expr.lit`, the values of `bvLit`, and the widths of BitVec operators. Spec constants come from `pre` and `post` after unfolding the definitions of the spec's own namespace (`lh.search.spec.consts`), so `LenIs` and `IsMax` contribute and LHL's notation does not. `lh_refute (trace := true)` prints the domain and both harvests. Decisions: [[decisions#Refutation search with harvested constants]], [[decisions#Refutation search details]].

## Candidate order and fuel

Candidates are ordered by total absolute value over globals, array cells and havoc choices, then by fuel cost and a fixed key, so the first counterexample is a minimal one.

- defines:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening]]

Arrays sized by a literal keep their size (a program with one over 1024 cells is not searched, and the report says so); arrays sized by a global get lengths `0..4`, and the global follows. Havoc choices come from a `srch` oracle that fills M1's `lh.havoc.choose` from the domain within the remaining budget. Each candidate runs at fuel `100`, `1000`, `10000` (capped by `(fuel := N)`) until it no longer runs out of fuel. The wall-clock limit (`(timeout := S)`, default 10 s) is checked between candidates by the Lean driver, which reads ELPI's solutions lazily.

## Precondition filter

`pre` is reflected into decidable formulas over `σ.gv`, `σ.lv`, `σ.arr`, lengths and literals and evaluated in ELPI; otherwise Lean decides it with a compiled `Decidable` instance; otherwise `lh_refute` refuses.

- defines:: [[openspec:lh-refute#Precondition filtering]]

ELPI reads `pre` applied to an opaque marker state (`LambdaHoare.Refute.entryMark`), unfolding definitions one head at a time so instances such as `LE.le` stay readable. Candidates the filter rejects are counted as `filtered by pre (elpi)` or `(lean)`.

## Proof term

The term is `LHL.Interp.not_holds_of_runRefutes` with the fuel, the oracle, an explicit entry state, `bad`, `rfl`, the entry-state proof, the precondition proof, the witness and `by decide`.

- defines:: [[openspec:lh-refute#Refutation through the verified interpreter]]
- defines:: [[openspec:lh-refute#Refutations stay in every arm's scope]]

ELPI writes the term as Lean source (`lh.refute.term`) and elaborates it; the tactic elaborates the same source against the goal. The term uses only `Init`, `LHL.Core`, `LHL.Notation`, `LHL.Interp.Sound` and the program's module, so `lh_refute?`'s output pastes into a benchmark template ([[decisions#Refutation terms with an explicit entry state]]).

## Postcondition witness

A fault needs no witness (`bad := fun _ => false`); otherwise tier 1 decides `¬ post`, tier 2 fixes the observed exit values and closes the goal with `simp`/`omega`, tier 3 runs the `using` tactic.

- defines:: [[openspec:lh-refute#Postcondition witness]]

Each candidate is tried at every tier available before the next one; a candidate no tier closes is kept as the first undecided one for the report. See [[decisions#Postcondition witness by decided negation]].

## Kernel replay

Every run ELPI reports is run again by LHL's compiled interpreter, the function the kernel's `decide` evaluates; a different outcome stops the tactic with a mirror disagreement.

- defines:: [[openspec:lh-refute#Kernel replay is the reference]]

The report names the program, the entry, the oracle and the fuel. The case goes to `tests/Differential.lean` before the clause is fixed, as `svSafe/oracle-99` did for the wrong-clause test.

## Reading a failed search

A failure says what was searched, never that the program is correct: the domain, the array lengths, the candidates up to which total, how many were filtered, blocked by `assume` or out of fuel, the fuel bound and the time.

- defines:: [[openspec:lh-refute#Honest failure reports]]

| Report | What it means | What to try |
|---|---|---|
| `no counterexample found` | every candidate of the domain was run | a larger domain is a new decision, not a flag |
| `timeout after S s` | the search stopped at the total shown | `(timeout := S)` |
| many `out of fuel` | runs needed more than the fuel bound | `(fuel := N)` |
| `precondition is not decidable` | neither ELPI nor Lean can evaluate `pre` | a decidable restatement, reviewed |
| `postcondition witness needs a proof (tier 3)` | counterexamples run, but `post` was not refuted on them | `lh_refute using tac`, with the open goal printed |
| `mirror disagreement` | an ELPI clause is wrong | add the regression, fix the clause |

## Benchmarks

`bench/refute_tasks.py` runs `lh_refute` on the `not_ok` tasks of LHL's Textbook-83 and SVD-100 and writes `bench/results/M2.json`.

- defines:: [[openspec:lh-refute#Benchmark refutations]]

All 23 Textbook negatives are theorems in `tests/RefuteTextbook/`. SVD tasks are measured, not required; a task not refuted is reported as "not refuted" with its report. Every refutation is about the program under LHL's semantics.
