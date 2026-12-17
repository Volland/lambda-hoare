## Why

`m6-concurrency` asked `lh_conc_refute` to find the two unsafe on-the-fly GC mutators unaided. Its search, run by lean-elpi at about 19 ms per configuration, does not: the `gcNoShade` execution needs an entry state of size 7 (92,868 candidates at that level alone), and from that entry state 60,000 configurations (22 minutes) at preemption bound 1 or 2 did not reach it. On 2026-12-17 the human chose to refute both mutators from given witnesses in M6 (`lh_conc_refute from`) and to move the unaided scenarios here unchanged.

**Track** A. **Milestone** M6c. **Depends on** `m6-concurrency` (`lh_conc_search.elpi`, `lh_conc_refute`, `lh_conc_refute from`).

**Amended 2026-12-17 (owner's decision):** the measured search from the known entry state is three to four orders of magnitude short of the unaided scenarios. M6c records the measured speedup and the baseline, and unaided discovery of the GC mutants is deferred.

## What Changes

- A faster or better-guided schedule search, for example a seeded, reproducible random-schedule phase before the exhaustive one, shortest-first fuel deepening, or a native ELPI engine once lean-elpi offers one.
- `gcNoShade_not_ok` and `gcSW_not_ok` closed by plain `lh_conc_refute`, under the default bounds or bounds the scenario states.
- `bench/results/M6c.json`: entry states, configurations and time to the first witness.

## Capabilities

### Modified Capabilities
- `lh-conc`: adds the measured interleaving search.

## Decisions

- [[decisions#Preemption-bounded interleaving search]]
- [[decisions#Concurrency witnesses replayed as Reach derivations]]

## Impact

- tg.md sections: [[changes#M6c — Faster interleaving search]].
- Requirements added: [[openspec:lh-conc#Measured interleaving search]].
