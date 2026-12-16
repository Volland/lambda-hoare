## Why

LHL ships a concurrent language, `LHLConc` (`concurrency/`), with an interleaving semantics (`CStep`, `Reach`, `CHolds`) and a rely-guarantee logic whose rules are theorems about `Triple`. Its two benchmark programs, `parallelQuickSort` and `gcCoarse`, have hand-written RG proofs of hundreds of lines, and its documented unsafe variants `gcSW` and `gcNoShade` are not refuted: "this port has no counterexample search" (`concurrency/LHLConc/Programs/OnTheFlyGC.md`). Both gaps are where λProlog fits: backtracking over interleavings finds bugs, and backward rule application with unification builds RG derivations, leaving only rely, guarantee, invariants and thread specs to a certificate.

This change adds no trusted code. Its theorems are stated over `LHL.Conc.*`, so the trust base is LHL's `Core.lean` **plus** LHLConc's two trusted files, `concurrency/LHLConc/Syntax.lean` and `Semantics.lean`, at the same pin; neither is modified or copied.

**Track** A. **Milestone** M6 (last in Track A). **Depends on** `m1-execution-layer` (state encoding, `evalExpr` mirror), `m2-refutations` (search domain, `mkEntry`-style witnesses), `m3-proof-layer` (`lh_wp`, used for atomic bodies), `m5-benchmarks` (`lh_export`, grading driver). **Spikes relied on:** S1 (build, including `lake build LHLConc` from the LHL dependency), S3 (kernel cost of `rfl` evaluation facts; here, of long `Reach` chains).

## What Changes

- `elpi/lh_conc.elpi`: one clause per `CStep` constructor (44, `Semantics.lean:137–293`) over first-order runtime terms (`Rt`: `src`, `seq`, `ret`, `frame`, `par`); `Reach` as search.
- `lh_conc_refute` (`LambdaHoare/Conc/Refute.lean`): preemption-bounded search over interleavings, entry states and `havoc` values; a found execution becomes `¬ LHL.Conc.CHolds spec prog` through `LHL.Conc.not_cholds_of_fault_mkCEntry` or `not_cholds_of_post_mkCEntry` (`LHLConc/Refute.lean`).
- `LambdaHoare/Conc/Cert.lean`: an RG certificate type (ghost type, contract table, rely, guarantee, entry precondition, thread specs per `par`, loop invariants, cuts).
- `elpi/lh_conc_rg.elpi` and `lh_rg`: backward application of `LHL.Conc.RG.Triple.*` rules building `LHL.Conc.RG.ProgramProvable spec prog`; intermediate assertions of `Triple.seq` by unification; atomic bodies via `AtomicPost.of_wp` with `lh_wp`.
- Targets: `parallelQuickSort` and `gcCoarse` proved with `lh_rg`, exported and graded in the `conc-rg` arm; `gcNoShade`, `gcSW` and `RacyCounter` refuted.

## Capabilities

### New Capabilities
- `lh-conc`: concurrent bug finding over `LHLConc` interleavings and rely-guarantee proof terms.

## Decisions

- [[decisions#Two layers in ELPI over the LHL kernel]]
- [[decisions#Two tracks and two papers]]
- [[decisions#Refutation search with harvested constants]]
- [[decisions#Certificates are LHL Annots in Lean files]]
- [[constraints#LHL is the only trusted semantics]]
- [[constraints#Results stay comparable with Meta's]]

Proposed in design.md: *Preemption-bounded interleaving search*, *Concurrency witnesses replayed as Reach derivations*, *RG certificates as a λHoare Lean structure*, *Atomic bodies proved by the WP proof layer*, and an amendment of the constraint above to name LHLConc's trusted files.

## Impact

- tg.md sections: [[changes#M6 — Concurrency]], [[constraints#LHL is the only trusted semantics]] (amend), [[glossary#Method]] (conc-opsem, conc-rg), [[glossary#Refutation]] (extend to `¬ CHolds`).
- Binding edges: both constraints above `constrains` [[decisions#Two layers in ELPI over the LHL kernel]].
- Requirements added: [[openspec:lh-conc#Interleaving step mirror]], [[openspec:lh-conc#Mirror agrees with the sequential reference]], [[openspec:lh-conc#Concurrent refutation]], [[openspec:lh-conc#Bounded interleaving search]], [[openspec:lh-conc#Rely-guarantee certificate]], [[openspec:lh-conc#Rely-guarantee proof terms]], [[openspec:lh-conc#Concurrent benchmark proofs]].
- Code: `elpi/lh_conc.elpi`, `elpi/lh_conc_rg.elpi`, `LambdaHoare/Conc/`, `certs/conc/`, `tests/Conc*.lean`, `tests/Axioms.lean`, `bench/results/M6.json`.
- Trust base: LHL `Core.lean` and LHLConc `Syntax.lean`, `Semantics.lean`, read-only.

## Out of scope

- Positive `conc-opsem` proofs (`CHolds` from the definitions): unbounded inputs make enumeration incomplete; P1 cites Meta.
- `gcFine` (stretch goal only), progress properties (CC1, termination of marking), fairness.
- New concurrent language features (Leanified's `CCom` procedures, `exit`).
- LLM runs on concurrent tasks.
