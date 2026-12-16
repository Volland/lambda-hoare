## 1. Workspace (S1)

- [ ] 1.1 `lean-toolchain` (`leanprover/lean4:v4.35.0`), `lakefile.lean` requiring LHL @ `1cd8c69c00f9295cbe2bd82861cafbd2684ea480` and lean-elpi @ `v0.4.6`, `LambdaHoare.lean`; `lake update`; commit `lake-manifest.json`
- [ ] 1.2 `spikes/S1/Imports.lean`: `import LHL`, `import Elpi`, `#check @LHL.Interp.not_holds_of_runRefutes`, one `#elpi` query; `lake build` green; wall time to `bench/results/S1.json`
- [ ] 1.3 `rust/lakefile.lean` (package `lambda-hoare-rust`, requires `../`), `rust/Cargo.toml` workspace with empty `crates/cargo-lh` and `crates/lh-spec` (edition 2024, `#![forbid(unsafe_code)]`); `cargo check --workspace`
- [ ] 1.4 One CI job (leanprover/lean-action, `.lake` cached) that runs `lake build`; a separate job that runs the `rust/` build, so Charon's nightly never blocks Track A
- [ ] 1.5 `scripts/spike-result.py`: writes `bench/results/S<n>.json` with sorted keys (`spike`, `lean_toolchain`, `lhl_rev`, `lean_elpi_rev`, `machine`, `runs`), standard library only

## 2. Reflection (S2, S4)

- [ ] 2.1 `spikes/S2/Derive.lean`: `deriving instance Elpi for` the 15 LHL types listed in the spec; list the derived signatures; check that constructor names stay distinct
- [ ] 2.2 `spikes/S2/RoundTrip.lean`: round-trip all 12 programs of `LHL/Examples/Programs.lean` with `#guard`; on failure write the by-hand `lh.reflect.*`/`lh.reify.*` clauses for `Cmd` (one per constructor, headed `% Cmd.<ctor> — Core.lean:L<n>`)
- [ ] 2.3 `spikes/S4/Unfold.lean`: ELPI query with `{{LHL.Examples.arrayMax}}` and `lean.whnf`; golden `#guard_msgs` of the reflected tree; literal normalisation for `OfNat.ofNat`, `Int.ofNat`, `Int.negSucc`, `Neg.neg`
- [ ] 2.4 Cross-check S4's reflected trees against S2's decoded values for every example program; keep any mismatch as a regression test

## 3. Kernel reduction (S3)

- [ ] 3.1 `spikes/S3/Refute.lean`: `¬ LHL.Holds LHL.Examples.arrayMaxSpec LHL.Examples.arrayMaxBuggy` through `LHL.Interp.not_holds_of_runRefutes` with `decide`, `rfl`, `decide +kernel` at fuel 10/100/1000 and arrays of length 1/4/16; times and heartbeats (`IO.getNumHeartbeats` around elaboration) to `bench/results/S3.json`
- [ ] 3.2 `spikes/S3/WpRfl.lean`: `LHL.WP.WpD.lassign … rfl …` for `"i" ::= V "i" + 1` over a symbolic `σ`, and a ten-step sequence; times to `bench/results/S3.json`
- [ ] 3.3 Add the S3 theorems to `tests/Axioms.lean` (`#print axioms` under `#guard_msgs`)

## 4. Rust (S5, S6)

- [ ] 4.1 `rust/charon-version` (Charon version and nightly); `rust/tests/charon/s5/` crate with `sum`, `area`, `bump`; run Charon; commit `rust/tests/charon/s5.llbc`; times and sizes to `bench/results/S5.json`
- [ ] 4.2 Try the three attribute routes (`register_tool(lh)` under `cfg_attr`, `lh-spec` proc-macro expanding to nothing, doc text); record which reach LLBC item metadata; name the LLBC constructor of `bump`'s overflow check
- [ ] 4.3 `rust/spikes/S6/Llbc.lean`: `#lf` signature of the fragment (`let`, enum `match`, `Box`, `&mut`, evaluation to value or panic); `lf_export`; size to `bench/results/S6.json`
- [ ] 4.4 `lf_certify` the evaluation of `reset (Opt::Some(Box::new(5)))`; prove the all-outcomes theorem by `cases` on the exported family; add both theorems to `tests/Axioms.lean`

## 5. Decisions and tg.md

- [ ] 5.1 Record each spike outcome in `tg.md/decisions.md` as a typed `Decision` section (`<option>` chosen/rejected, `motivated_by::`, `supersedes::` on a switch). Sections: reflection route (S2/S4), refutation route (S3, amending D5), Charon attributes (S5, amending [[decisions#Prusti-style contracts with a Lean escape hatch]] if needed), Track B route (S6, gate of [[decisions#Rust semantics as an LF signature on LLBC]]), workspace pins (S1). Use only edge names `tg ontology` lists.
- [ ] 5.2 Record the constraint "benchmark refutations use only `LHL.Core` and `LHL.Interp.Sound`" (arm scope, from `docs/arms/*.md`) as a `Constraint` section with `constrains::` to the refutation-route decision
- [ ] 5.3 Update `tg.md/changes.md#M0 — Spikes`: status `applied`, the decisions it realized; list `lh-workspace` in the `openspec:` frontmatter of `tg.md/overview.md` and add a short section there explaining the workspace and the spike records
- [ ] 5.4 Adjust `openspec/changes/m1-execution-layer` and `openspec/changes/r1-llbc-semantics` to what the spikes showed (HANDOVER §14 step 3)

## 6. Annotations

- [ ] 6.1 `-- @tg: implements:: [[openspec:lh-workspace#Pinned workspace build]]` above `lakefile.lean`'s `require` block and in `spikes/S1/Imports.lean`
- [ ] 6.2 `-- @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]` in `rust/lakefile.lean` (`//` in `rust/Cargo.toml`'s crates)
- [ ] 6.3 `@tg: implements:: [[openspec:lh-workspace#Spike outcomes are recorded]]` in `scripts/spike-result.py` (`#` comment)
- [ ] 6.4 `-- @tg: implements:: [[openspec:lh-workspace#Reflection route for LHL types]]` in `spikes/S2/Derive.lean` (`%` above by-hand reflection clauses if written)
- [ ] 6.5 `-- @tg: implements:: [[openspec:lh-workspace#Kernel reduction is measured]]` in `spikes/S3/Refute.lean` and `spikes/S3/WpRfl.lean`
- [ ] 6.6 `% @tg: implements:: [[openspec:lh-workspace#Program unfolding inside an ELPI tactic]]` above the S4 unfolding clauses
- [ ] 6.7 `// @tg: implements:: [[openspec:lh-workspace#Charon extraction of safe functions]]` in the S5 crate
- [ ] 6.8 `% @tg: implements:: [[openspec:lh-workspace#LF export of an LLBC fragment]]` above the S6 signature
- [ ] 6.9 `@tg: verifies::` above each test, one per scenario: `Pinned workspace build#Both libraries import in one file`, `#Revisions are pinned`, `#Incompatible toolchains are recorded, not patched` (manual, on the decision)
- [ ] 6.10 `@tg: verifies::` for `Rust sub-package skeleton#Track A builds without Rust`, `#Empty Cargo workspace checks`
- [ ] 6.11 `@tg: verifies::` for `Spike outcomes are recorded#Successful spike is recorded`, `#Failed spike switches the plan`, `#Measurements are machine-readable`
- [ ] 6.12 `@tg: verifies::` for `Reflection route for LHL types#Derived reflection round-trips arrayMaxBody`, `#Constructor names stay distinct`, `#Lean value wins on round-trip disagreement`
- [ ] 6.13 `@tg: verifies::` for `Kernel reduction is measured#arrayMaxBuggy refutation is timed`, `#Evaluation facts inside a WpD term are timed`, `#S3 refutation theorem is axiom-clean`, `#A switch keeps refutations inside every arm`
- [ ] 6.14 `@tg: verifies::` for `Program unfolding inside an ELPI tactic#arrayMax unfolds to constructors`, `#Integer literals are normalised`, `#Reflected tree agrees with the Lean program`
- [ ] 6.15 `@tg: verifies::` for `Charon extraction of safe functions#Three functions are extracted`, `#Overflow checks are explicit`, `#Attribute survival is recorded`, `#Dropped attributes select the syn fallback`
- [ ] 6.16 `@tg: verifies::` for `LF export of an LLBC fragment#Fragment exports to Lean inductive families`, `#One program is proved safe`, `#S6 theorems are axiom-clean`, `#Failure switches Track B to a Lean deep embedding`

## 7. Validation

- [ ] 7.1 `lake build` and `lake test` (runs `tests/Axioms.lean`)
- [ ] 7.2 `cd rust && lake build && cargo fmt --check && cargo clippy -- -D warnings && cargo test`
- [ ] 7.3 `openspec validate m0-spikes --strict`
- [ ] 7.4 `tg check` and `tg ontology check`
- [ ] 7.5 `tg trace lh-workspace --gaps`; close every gap
- [ ] 7.6 `CHANGELOG.md` entry: spikes run, decisions recorded, numbers in `bench/results/`
