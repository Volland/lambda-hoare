## Why

M3 showed that ELPI can build `WpD` and `HoareP` derivations from a certificate of invariants and contracts. The two remaining LHL methods test the same claim at both ends of Meta's spectrum. In VCGen, where Meta's agent did best, ELPI computes the verification conditions itself and Lean checks them against LHL's own generator `LHL.Vcgen.vcj` by definitional equality, so ELPI's mirror can never drift from the reference unnoticed. In opsem, where Meta's agent did worst, ELPI proves `LHL.Holds` straight from the big-step semantics, through derived rules over `LHL.Safe` proved by `BigStep` inversion, with no `WpD`. The change adds no trusted code: Track A's trust base stays LHL's `Core.lean` and the Lean kernel.

**Track:** A. **Milestone:** M4. **Depends on:** `m3-proof-layer` (proof-layer driver, certificate reader, `#lh_arm_check`, error format), and through it `m0-spikes`, `m1-execution-layer`, `m2-refutations`. **Spikes relied on:** S2, S4 (reflection and unfolding of `annot`, `vcj`), S3 (kernel cost of `rfl` facts and large definitional unfoldings).

## What Changes

- `elpi/lh_vcgen.elpi`: one clause per equation of `LHL.Vcgen.vcj` and `LHL.Vcgen.rel` (`LHL/Vcgen/Vcgen.lean:516`, `:455`), computing the conditions of `annot body invs cuts` with LHL's markers kept; a splitter that builds the proof skeleton and returns the leaves.
- `lh_vcgen` tactic (`LambdaHoare/Vcgen.lean`) proving `LHL.Vcgen.ProgramProvable S P` as `ProgramProvable.intro A invs cuts procs main`, after `lean.defeq` checks ELPI's conditions against `ProcVC`/`MainVC`.
- `LambdaHoare/Opsem/Rules.lean`: derived rules over `LHL.Safe`, one per command, proved by `cases` on `LHL.BigStep`; a loop rule and a contract rule proved by induction; importing only `LHL.Opsem.Scope`.
- `elpi/lh_opsem.elpi` and `lh_opsem` tactic (`LambdaHoare/Opsem.lean`) proving `LHL.Holds S P`.
- `scripts/check-mirror.py --vcgen --opsem`; `tests/{Vcgen,Opsem,ArmCheck,Axioms}.lean`; `bench/results/M4.json`.

## Capabilities

### New Capabilities
- `lh-vcgen`: the `lh_vcgen` tactic, conditions computed in ELPI and checked against `vcj`.
- `lh-opsem`: the `lh_opsem` tactic and the `Safe` rule library over `BigStep`.

## Decisions

- [[decisions#Two layers in ELPI over the LHL kernel]]: realized for VCGen and opsem.
- [[decisions#Certificates are LHL Annots in Lean files]]: the same certificates as M3.
- [[decisions#P1 evaluates both without and with an LLM]]: supplies the VCGen and opsem columns of the no-LLM result.
- [[constraints#LHL is the only trusted semantics]] binds every theorem.
- [[constraints#Results stay comparable with Meta's]] binds each proof to its arm: `arms/vcgen.json` forbids `LHL.BigStep*`, `LHL.Safe*`, `LHL.ExactContracts*`; `arms/opsem.json` forbids nothing but limits the scope to the closure of `LHL.Opsem.Scope`.

design.md proposes three new decisions for `tg.md/decisions.md`.

## Impact

- tg.md sections touched: `changes#M4 — VCGen and opsem` (status, decisions realized), `glossary#Method`, `glossary#Proof layer`, `decisions` (three new sections), `architecture/vcgen-rules.md` and `architecture/opsem-rules.md` (new).
- Binding edges: both constraints above `constrains` [[decisions#Two layers in ELPI over the LHL kernel]].
- Requirements added: 12 across `lh-vcgen` and `lh-opsem` (see `specs/`), e.g. `openspec:lh-vcgen#ELPI conditions agree with vcj by definitional equality` and `openspec:lh-opsem#Opsem proofs stay inside the opsem scope`.
- Trust base: none touched.
- M5 exports these proofs into LHL task templates; the opsem rule library is written to be inlined there.

## Out of scope

Export into task templates and running `lhl-check` (M5); concurrency (M6); `ProcAnn.arity := false`; total correctness; weakening any specification (the `searchProg` spec of M3 is reused as reviewed).
