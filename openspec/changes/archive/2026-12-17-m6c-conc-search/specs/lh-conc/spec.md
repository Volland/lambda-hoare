## ADDED Requirements

### Requirement: Measured interleaving search
The interleaving search's cost per configuration SHALL be profiled by phase and recorded in `bench/results/M6c.json`, with the bounded result of a search from the known `gcNoShade` entry. The visited key SHALL compute each `while tt` loop's live-in set once per search, leaving the search's results unchanged. The GC mutants stay refuted from given witnesses.

#### Scenario: Baseline recorded
- **WHEN** `bench/results/M6c.json` is read
- **THEN** it gives the milliseconds per configuration of each phase before and after the `while tt` memo, and the configurations expanded per preemption bound from the known `gcNoShade` entry, with `found: false` stated as bounded

#### Scenario: Memoised liveness keeps the search's results
- **WHEN** `tests/ConcRefute.lean` is elaborated with the memoised live sets
- **THEN** the RacyCounter and overlapping-quicksort refutations are found as before, and the bounded searches on `parallelQuickSort` and `gcCoarse` report the same outcome
