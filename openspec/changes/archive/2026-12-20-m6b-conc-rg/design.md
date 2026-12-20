## Context

Split from `m6-concurrency` on 2026-12-17 by the human's decision: that change keeps the interleaving mirror, `#lh_conc_run` and `lh_conc_refute`; this one holds the rely-guarantee half. The context of `m6-concurrency`'s design (LHLConc's syntax, semantics, RG rules as theorems, `ProgramProvable`, `AtomicPost.of_wp`, the `conc-rg` arm and its forbidden constants) applies unchanged; see `openspec/changes/archive/*-m6-concurrency/design.md`.

Size: Meta's reference regions are 1,118 lines (`refs/blogpost/conc-rg/parallelQuickSort.lean`) and 2,727 lines (`gcCoarse.lean`), on top of about 5,600 lines of graph and phase lemmas in `Programs/OnTheFlyGC/`. A certificate carries what is not mechanical (rely, guarantee, ghost, thread specs, invariants, cuts) and the hint lemmas residual goals need; the measurement is how much of the reference that leaves.

## Goals / Non-Goals

**Goals:** build `RG.ProgramProvable` terms for `parallelQuickSort` and `gcCoarse` from certificates, graded by `lhl-check` in the `conc-rg` arm; measure the certificate against Meta's reference.

**Non-Goals:** positive conc-opsem proofs; `gcFine` (stretch); liveness.

## Decisions

### D-M6-3 RG certificates as a λHoare Lean structure (new)

`LambdaHoare.Conc.RGCert` holds what `RG.ProgramProvable` existentially quantifies (`Gh`, `table : RGTable Gh`, `rely`, `guar : Act Gh`, `pre : State → GAssn Gh`) and per-node annotations in pre-order: thread specs for each `par` (`R₁ G₁ P₁ Q₁`, `R₂ G₂ P₂ Q₂` of `Triple.par`), loop invariants for `whileDo`, optional branch preconditions for `ite`, optional cuts for `seq`, and a list of hint lemmas (names of declarations in the certificate file) that residual tactics may use. It is written in Lean, elaborated by Lean, read by ELPI through reflection.

- Rejected: reuse `LHL.Vcgen.Annots` — it has no rely, guarantee, ghost or thread specs. Rejected: ELPI fact files — same reasons as for sequential certificates.
- motivated_by [[decisions#Certificates are LHL Annots in Lean files]] (same principle: certificates are data, in Lean); motivated_by [[glossary#Certificate]].

### D-M6-4 Atomic bodies proved by the WP proof layer (new)

`Triple.atomic`/`Triple.await` need `AtomicPost`; `lh_rg` obtains it with `AtomicPost.of_wp` from a `WpD` derivation that M3's `lh_wp` builds for the sequential body (e.g. GC's `reachCode` nests), invariants from the certificate's atomic entries.

- Rejected: unfolding `AtomicPost` to `LHL.Safe` and reasoning on `BigStep` — `LHL.Safe` and `LHL.BigStep` are forbidden in `arms/conc-rg.json`.
- motivated_by [[decisions#Two layers in ELPI over the LHL kernel]]; motivated_by [[constraints#Results stay comparable with Meta's]].

## ELPI side and Lean side

As in `m6-concurrency`'s design (section *RG sequence*): `lh.rg` applies `Triple.*` theorems backwards with assertions as λ-terms; `Triple.seq`'s `M` is a unification variable fixed by the second premise or a certificate cut; stability and guarantee goals are closed with `Stable.*`/`Guar.*` lemmas and the certificate's hint lemmas; `Triple`, `SafeN` and `StepSafe` are never unfolded.

## Risks / Trade-offs

| Risk | Mitigation |
|---|---|
| `Triple.seq`'s `M` not stable when inferred | Certificate cuts per `seq` node; error names the node |
| GC RG obligations need graph lemmas (`GraphLemmas.lean`) | Hint lemmas live in the certificate file and are inlined on export, as Meta's reference does |
| The gcCoarse certificate approaches the reference's size | Report the measured ratio; a certificate as long as the reference is a result, not a failure, and is said so |

## Measurements (bench/results/M6b.json)

Per target: rule nodes by kind, `seq` assertions unified versus cut, residual goals by closing tactic, certificate size (characters, lines) versus Meta's reference region, heartbeats, `lhl-check` verdict in the `conc-rg` arm.
