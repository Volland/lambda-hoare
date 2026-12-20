---
type: Concept
openspec: [lh-refute]
---
# Refutations

`lh_refute` searches for a run of the program that faults or breaks the postcondition, and turns it into a kernel-checked proof of `¬ LHL.Holds S P`. See [[glossary#Refutation]].

The search (`elpi/lh_search.elpi`, `elpi/lh_assn.elpi`) is untrusted: it only proposes a candidate. The tactic (`LambdaHoare/Refute.lean`) elaborates the proof term in Lean, and the kernel replays the run.

- defines:: [[openspec:lh-refute#Refutation through the verified interpreter]]

## Domain

The integer domain is `-3..3`, the integer constants of the program and of the unfolded `pre`/`post` with their neighbours ±1, and the BitVec boundaries of each width the program uses.

- defines:: [[openspec:lh-refute#Search domain with harvested constants]]

Array lengths range over `0..4` where a size reads a global, and declared constant sizes are kept. The trace (`lh_refute (trace := true)`) prints the domain as `{-3, …, 3} ∪ {…}` and lists what was harvested from the program and from the spec. For `svBug` the domain is `{-3, …, 3} ∪ {99, 100, 101}`; a width-8 and width-32 program adds `127, -128, 255` and `2147483647, -2147483648, 4294967295`.

## Order and fuel

Candidates are enumerated by total absolute value of global inputs, array cells and havoc choices, smallest first, so the first counterexample is a minimal one.

- defines:: [[openspec:lh-refute#Minimal-first candidate order and fuel deepening]]

A level that yields no candidate jumps to the next total any value can reach. Havoc oracles are explicit lists, at most one entry per havoc command when no havoc sits in a loop or a callee, else at most 4. Each candidate runs on the M1 mirror at fuel 100, 1,000 and 10,000, capped by `(fuel := N)`. The first fuel whose run ends is `run`'s `n` in the proof. The wall clock (`(timeout := S)`, default 10 s) is checked while a level is enumerated, between runs and between fuel levels; a single run is bounded by its fuel only, so one run over thousands of array cells (SVD's 2,048-element arrays) can overrun it. A candidate is dropped when `assume` blocks it, when it runs out of fuel at the cap, or when it leaves oracle entries unused (a shorter oracle already covers it).

## Precondition filter

`pre` is reflected into decidable connectives over `σ.gv`, `σ.lv`, `σ.arr`, lengths and literals and evaluated in ELPI. If that fails, a Lean `decide` of the unfolded `pre` is used. If neither is possible, the search stops.

- defines:: [[openspec:lh-refute#Precondition filtering]]

The trace counts candidates filtered in ELPI and in Lean separately. The `hpre` of the proof is always proved in Lean, never taken from ELPI.

## Witness tiers

A fault needs no witness (tier 0, `bad := fun _ => false`). A normal exit needs `hbad : ∀ e, bad e = true → ¬ S.post σ₀ e`, tried in three tiers.

- defines:: [[openspec:lh-refute#Postcondition witness]]

Tier 1 decides the negated post, tier 2 tests the concrete values the post reads and closes `hbad` with `simp`, `omega` or `decide`, and tier 3 hands the open goal to `lh_refute using tac`. A post without a `Decidable` instance is checked during the search by a bounded guess (`BDec`), which never enters the proof. Before any witness, `decide +kernel` must prove the run's `runRefutes`; if it does not, the tactic reports a mirror disagreement and stops.

- defines:: [[openspec:lh-refute#Kernel replay is the reference]]

## Error formats

Every failure starts with `lh_refute:` and names what happened. A search that found nothing ends with "This does not mean the program is correct."

- defines:: [[openspec:lh-refute#Honest failure reports]]

| Message | Meaning |
| --- | --- |
| `no counterexample found` | the domain was exhausted |
| `timeout after S s` | the wall clock stopped the search; `candidates up to \|·\| = k` says how far it got |
| `precondition is not decidable (…): P` | `pre` neither reflects nor has a `Decidable` instance |
| `postcondition witness needs a proof (tier 3)` | a counterexample was found; tiers 1 and 2 failed; the message gives the counterexample and the goal for `using` |
| `mirror disagreement: ELPI says X, kernel run says Y (P, oracle hs, fuel n)` | the M1 mirror and `LHL.Interp.run` differ: a mirror bug, to be fixed with a regression case in `tests/Differential.lean` |
| `the goal is not of the form ¬ LHL.Holds S P` | wrong goal shape |

## Reading a failed search

A failed search says what was searched, not that the program is correct. Read the report's lines in order to decide what to try next.

`domain` and `harvest` show which values were tried. A bug that needs a value outside them, such as a large loop bound or an overflow at a width the program does not name, cannot be found. `searched` gives the counters. Many `blocked by assume` mean the havoc values rarely satisfy the program's assumptions. Many `out of fuel` mean the loops need more than the fuel cap, so raise `(fuel := N)`. A `filtered by pre` count close to the number tried means the precondition rejects almost every small input. `exits unchecked` means the post had no decider and the search could only find faults. A timeout reports the total absolute value it reached, so `(timeout := S)` with a larger `S` searches further. None of these outcomes is evidence of correctness: such a task stays "not refuted".

## Benchmarks

`tests/RefuteTextbook/*.lean` proves the 23 Textbook-83 negatives, and `bench/refute_tasks.py` writes `bench/results/M2.json` with each task's counterexample, total absolute value, fuel, tier and times.

- defines:: [[openspec:lh-refute#Benchmark refutations]]

The SVD-100 negatives are measured but not required. A task the search does not refute is reported as "not refuted", never as correct.
