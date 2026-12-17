## 1. Measure

- [ ] 1.1 Profile the search on the `gcNoShade` entry state: time per configuration by phase (successors, key, map)
- [ ] 1.2 Record the baseline in `bench/results/M6c.json`

## 2. Search

- [ ] 2.1 Choose and record the strategy in tg.md/decisions.md
- [ ] 2.2 Implement it in `elpi/lh_conc_search.elpi`, keeping the bounded report

## 3. Tests

- [ ] 3.1 `gcNoShade_not_ok` and `gcSW_not_ok` by plain `lh_conc_refute` in `tests/ConcRefute.lean`
- [ ] 3.2 Axiom audit entries in `tests/Axioms.lean`

## 4. Close

- [ ] 4.1 CHANGELOG, tg.md/changes.md, validation, archive
