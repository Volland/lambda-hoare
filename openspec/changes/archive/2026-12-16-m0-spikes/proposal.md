## Why

Every later milestone rests on six assumptions that nobody has checked yet. Do LHL @1cd8c69 and lean-elpi v0.4.6 build together? Can ELPI read LHL's `Cmd` values? Can the kernel reduce `LHL.Interp.run` fast enough for refutations? Can an ELPI tactic unfold a program to constructors? Does Charon produce LLBC that keeps our attributes? Can an LLBC fragment be an `#lf` signature that exports to Lean and proves a program safe? M0 answers each question with a spike. Each answer is recorded as a decision before any design is fixed.

Track A and Track B (S5, S6). Milestone **M0**. Depends on nothing. Relies on no earlier spike. **Trust base:** none is touched. M0 adds no trusted code. It reads `LHL/Core.lean` and builds LHL as a pinned Lake dependency. The S6 export is a throw-away prototype, not the Track B trusted base: that base comes from R1.

## What Changes

- The Lake project `lambda-hoare` (toolchain `leanprover/lean4:v4.35.0`) requires LHL at commit `1cd8c69c00f9295cbe2bd82861cafbd2684ea480` and lean-elpi `v0.4.6`. It also gets the `rust/` skeleton: the Lake package `lambda-hoare-rust` and an empty Cargo workspace.
- `spikes/S1`–`spikes/S6`: one small Lean file (or Rust crate) per spike. Each runs alone with `lake env lean`.
- `bench/results/S1.json` … `S6.json`, with times, heartbeats and sizes where a spike measures them.
- One `tg.md/decisions.md` entry per spike, either a new decision or an amendment that confirms or switches an existing one: reflection route (S2), refutation route (S3), unfolding route (S4), Charon attributes (S5), Track B route (S6).
- `rust/tests/charon/*.llbc`: the LLBC JSON for three small safe Rust functions.
- `rust/charon-version`: the Charon version and the nightly toolchain it is pinned to.

## Capabilities

### New Capabilities
- `lh-workspace`: the pinned build of both tracks, and the recorded outcome of each spike S1–S6.

## Decisions

- [[decisions#Two layers in ELPI over the LHL kernel]]: S2, S3 and S4 test its premises (reflection, kernel reduction, unfolding).
- [[decisions#Charon front end with an ELPI translator]]: S5 tests it.
- [[decisions#Prusti-style contracts with a Lean escape hatch]]: S5 decides between the attribute route and the `syn` fallback.
- [[decisions#Rust semantics as an LF signature on LLBC]]: S6 is its gate.
- [[decisions#One repository at Volland/lambda-hoare]]: the layout this change creates.
- [[constraints#LHL is the only trusted semantics]]: binds S1–S4.
- [[constraints#Results stay comparable with Meta's]]: binds the refutation route S3 may choose.
- [[constraints#Rust semantics is the exported signature]]: binds S6.

## Impact

- tg.md sections: `changes#M0 — Spikes` (status), `decisions` (one entry per spike outcome), `overview` (frontmatter `openspec: [lh-workspace]`).
- Requirements added: [[openspec:lh-workspace#Pinned workspace build]], [[openspec:lh-workspace#Rust sub-package skeleton]], [[openspec:lh-workspace#Spike outcomes are recorded]], [[openspec:lh-workspace#Reflection route for LHL types]], [[openspec:lh-workspace#Kernel reduction is measured]], [[openspec:lh-workspace#Program unfolding inside an ELPI tactic]], [[openspec:lh-workspace#Charon extraction of safe functions]], [[openspec:lh-workspace#LF export of an LLBC fragment]].
- Files: `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `LambdaHoare.lean`, `spikes/`, `bench/results/`, `rust/lakefile.lean`, `rust/Cargo.toml`, `rust/charon-version`, `rust/tests/charon/`, `tests/Axioms.lean`, `CHANGELOG.md`.
- Follow-up: after the spikes, `m1-execution-layer` and `r1-llbc-semantics` are adjusted to what they showed (HANDOVER §14 step 3).

## Out of scope

- Any part of the execution or proof layer beyond what a spike needs to answer its question. M1 starts only after M0 is archived.
- Translating Charon's LLBC (R2). The full LLBC semantics (R1). CI beyond one job that builds the workspace.
- Choosing proof-term sharing or tactic fallbacks for large proofs: S3 only measures.
