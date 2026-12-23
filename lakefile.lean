import Lake

open Lake DSL

package «lambda-hoare» where
  version := v!"0.0.1"
  description := "λHoare: Hoare logic as λProlog clauses in Lean, over Meta's Leanified Hoare Logic."
  license := "Apache-2.0"
  testDriver := "Tests"
  leanOptions := #[⟨`autoImplicit, false⟩]

-- @tg: implements:: [[openspec:lh-workspace#Pinned workspace build]]
-- LHL is the semantics of record; pinned by commit, never vendored.
require LHL from git
  "https://github.com/facebookresearch/leanified-hoare-logic" @ "1cd8c69c00f9295cbe2bd82861cafbd2684ea480"

-- lean-elpi: λProlog inside Lean; pinned by release tag.
require «lean-elpi» from git
  "https://github.com/Volland/lean-elpi" @ "v0.4.6"

/-- The ELPI sources: Lean files accumulate them at elaboration, so a change to one must rebuild
its dependents (Lake hashes only Lean sources by itself). -/
input_dir elpiSources where
  path := "elpi"
  text := true
  filter := .extension "elpi"

@[default_target] lean_lib LambdaHoare where
  needs := #[`@/elpiSources]

lean_lib Tests where
  needs := #[`@/elpiSources]
  srcDir := "tests"
  roots := #[`Axioms, `Expect, `Specs, `Lemmas, `WP, `Hoare, `Vcgen, `Opsem, `ArmCheck, `Errors, `Cert, `Export, `ConcMirror, `ConcDifferential, `ConcRefute, `ConcRG, `Differential, `Differential.Harness, `Differential.Examples, `Differential.Gen,
    `Differential.Random, `Exec.Mirror, `Exec.Run, `Exec.Reflect, `Exec.Havoc, `Exec.Reify, `Exec.Fuel,
    `Refute, `RefuteDomain, `RefuteFailures, `RefuteScope, `RefuteScope.ArrayMaxASplice,
    `RefuteTextbook.Part1, `RefuteTextbook.Part2, `RefuteTextbook.Part3, `RefuteTextbook.Part4]

/-- Certificates: LHL `Annots` values, one file per program (M3). -/
lean_lib Certs where
  srcDir := "certs"
  roots := #[`arrayMax, `factProg, `clampProg, `searchProg]
  -- M5: the positive Textbook benches (`bench/extract_certs.py`, and hand-written)
  globs := #[.one `arrayMax, .one `factProg, .one `clampProg, .one `searchProg, .submodules `textbook, .submodules `conc]

/-- Spike helpers (M0). Not a default target; `spikes/` is removed at M1 archive except the
reflection code M1 moves. -/
lean_lib Spikes where
  srcDir := "spikes"
  roots := #[`Common.Measure, `S1.Imports, `S2.Derive, `S2.RoundTrip, `S3.Refute, `S3.WpRfl, `S4.Unfold]
