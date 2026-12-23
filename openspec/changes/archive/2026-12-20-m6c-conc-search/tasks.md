## 1. Measure

- [x] 1.1 Profile the search on the `gcNoShade` entry state: time per configuration by phase (successors, key, map)
- [x] 1.2 Record the baseline in `bench/results/M6c.json`

## 2. Search

- [x] 2.1 Choose and record the strategy in tg.md/decisions.md
- [x] 2.2 Implement it in `elpi/lh_conc_search.elpi`, keeping the bounded report

## 3. Tests

- [x] 3.1 `tests/ConcRefute.lean` passes with the memoised live sets (*Memoised liveness keeps the search's results*)
- [x] 3.2 `bench/tests/test_m6c.py` checks `bench/results/M6c.json` (*Baseline recorded*)

## 4. Close

- [x] 4.1 CHANGELOG, tg.md/changes.md, validation, archive

Progress note (1.1, 1.2): the visited key's liveness canonicalisation took 70 ms of about 100 ms per
configuration along the gcNoShade witness. It recomputed the fixpoint of each `while tt` body; that
live-in set is now computed once per loop at setup (20.7 ms). From the known entry state, the
depth-first search still expands about one configuration per 1.4 s and does not reach the witness
in 900 s (`bench/results/M6c.json`).

2.1 (2026-12-17): by the owner's decision, the scenarios were amended to the measured speedup, and
unaided discovery of the GC mutants is deferred.
