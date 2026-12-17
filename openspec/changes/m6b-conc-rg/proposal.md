## Why

`m6-concurrency` planned two halves: bug finding over interleavings, and rely-guarantee proof terms. The second is far larger than the first (Meta's reference RG proofs are 1,118 lines for `parallelQuickSort` and 2,727 for `gcCoarse`, over about 5,600 lines of lemmas), so on 2026-12-17 the human chose to split it into this change rather than weaken a requirement. Requirements, scenarios and decisions move here unchanged.

**Track** A. **Milestone** M6b. **Depends on** `m6-concurrency` (reflection of `CProgram`, `lh_conc.elpi`), `m3-proof-layer` (`lh_wp` for atomic bodies), `m5-benchmarks` (`lh_export`, grading driver).

## What Changes

- `LambdaHoare/Conc/Cert.lean`: an RG certificate type (ghost type, contract table, rely, guarantee, entry precondition, thread specs per `par`, loop invariants, cuts, hint lemmas).
- `elpi/lh_conc_rg.elpi` and `lh_rg`: backward application of `LHL.Conc.RG.Triple.*` rules building `LHL.Conc.RG.ProgramProvable spec prog`; intermediate assertions of `Triple.seq` by unification; atomic bodies via `AtomicPost.of_wp` with `lh_wp`.
- Targets: `parallelQuickSort` and `gcCoarse` proved with `lh_rg`, exported and graded in the `conc-rg` arm.

## Capabilities

### Modified Capabilities
- `lh-conc`: adds rely-guarantee certificates, proof terms and the `conc-rg` benchmark proofs.

## Decisions

- [[decisions#Certificates are LHL Annots in Lean files]]
- [[decisions#Two layers in ELPI over the LHL kernel]]
- [[constraints#LHL is the only trusted semantics]]
- [[constraints#Results stay comparable with Meta's]]

Proposed in design.md (moved from `m6-concurrency`): *RG certificates as a λHoare Lean structure*, *Atomic bodies proved by the WP proof layer*.

## Impact

- tg.md sections: [[changes#M6b — Rely-guarantee proofs]], [[glossary#Method]] (conc-rg).
- Requirements added: [[openspec:lh-conc#Rely-guarantee certificate]], [[openspec:lh-conc#Rely-guarantee proof terms]], [[openspec:lh-conc#Concurrent benchmark proofs]].
- Code: `LambdaHoare/Conc/Cert.lean`, `LambdaHoare/Conc/RG.lean`, `elpi/lh_conc_rg.elpi`, `certs/conc/`, `tests/ConcRG.lean`, `bench/tests/test_conc_grade.py`, `tests/Axioms.lean`, `bench/results/M6b.json`.

## Out of scope

- Positive `conc-opsem` proofs; `gcFine` (stretch goal only); progress properties; LLM runs on concurrent tasks.
